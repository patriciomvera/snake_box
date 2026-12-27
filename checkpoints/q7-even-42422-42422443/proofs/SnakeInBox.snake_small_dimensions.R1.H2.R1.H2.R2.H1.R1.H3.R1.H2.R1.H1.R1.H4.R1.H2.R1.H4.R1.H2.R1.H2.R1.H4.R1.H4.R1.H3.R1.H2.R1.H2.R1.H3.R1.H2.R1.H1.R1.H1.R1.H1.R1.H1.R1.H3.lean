import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 1062947375842721842) (lf 57349)) (node (lf 8486285992611741450374) (lf 12215189558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 12818645028) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 6936804511016068513804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2885902347) (lf 14362632278) (lf 1098993765584617552) (lf 2885902347)) (node (lf 4094107685) (lf 16107044960) (lf 4094107685) (lf 4094107685)) (node (lf 8120885273) (lf 1004403883919212594) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719085) (lf 8707709960891962720276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 138546787385428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 909835982755938374) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 990900775847247908) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 1116988373152940056) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 105012756545548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868452) (lf 666607514057605128) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260741) (lf 101162049536048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3383707) (lf 882806689014251576) (lf 1335443)) (node (lf 837765199679471754) (lf 1080969474960392256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 1004410480183771174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8707854071681992327180) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 864793393975787578) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258023) (lf 8855301946572114755638) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 8117513229723985657876) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 8855364976076177129488) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 1004379691844468744) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 122609103142986) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 91264834207782) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 117653516222488) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 860290892853379092) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 846751500763267080) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 107759119401008) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 89620666875928) (lf 9002893916859104002108) (lf 13221601413)) (node (lf 855780147877691534) (lf 105565330604086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 882798991828877354) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 846758097833033748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892722831) (lf 6443139107) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 1116998268757901376) (lf 3825655833) (lf 3825655833)) (node (lf 12839492374438441861204) (lf 882808887433527356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 111055640854564) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 9298239956233342550032) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222010417) (lf 1004418174752014344) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781927) (lf 6980100176) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 945847186716491814) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 95667980976156) (lf 2214830105) (lf 2214830105)) (node (lf 15906463941) (lf 1062954525352886292) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991730552880) (lf 7748515291257270468616) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3359067) (lf 1098993765584617520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 981874339434151964) (lf 9003074060844199149628) (lf 13745036271621)) (node (lf 133603213598867) (lf 119860592590926) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839151175) (lf 122609103093808) (lf 5839151175) (lf 5839151175)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 927820693310210064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 9298140911126400680014) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 945857082320945188) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 11677319192) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1004393985764278284) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1062970465587028060) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 7453367404769078444074) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 927827291588378652) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 105015977410596) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 9002677717688710758412) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 846774593460338738) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548869) (lf 3195253) (lf 1062947375842918450) (lf 548869)) (node (lf 101166412513416) (lf 14362673238) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716473473078771728) (lf 129757338239012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138555110105316) (lf 7231970430594467725324) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11476770955) (lf 1597536) (lf 1099008059235991632) (lf 11476770955)) (node (lf 7852204069) (lf 138554572243056) (lf 7852204069) (lf 7852204069)) (node (lf 8120967193) (lf 882803389875388466) (lf 8120967193) (lf 8120967193)) (node (lf 141304224653501) (lf 8117450179329202356244) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 136349106503696) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 9150566962934502342742) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 1004418178912763974) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 115454224498724) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 864793387331960856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 1098955282677751820) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091621) (lf 7231790284410349322248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211591) (lf 891816085010481200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 89619861536784) (lf 8707773031077955321912) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 131952670539860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 122606687223846) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 846758097832935444) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940485) (lf 1116994973108994106) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 963870382258569270) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1062972119552196658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 1098959680724336660) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 981863889644453904) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730652) (lf 1004393985495842824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 111063493050442) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 1098969576328527910) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 136347495596056) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 1004410478975811604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 7231925392399170682888) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 1062958370958917680) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 1597464) (lf 7748542341442337062972) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 12482936890) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 105014769811498) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 945837291111579668) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 117658683703382) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 1116998268757999680) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 103360469008444) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067577) (lf 6979715108) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 837755296490422296) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268019740704) (lf 74773770788872) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044900) (lf 134148203995216) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 1098969576328790054) (lf 3326251) (lf 3326251))) (node (node (lf 2214797329) (lf 10469769244) (lf 2214797329) (lf 2214797329)) (node (lf 15906463885) (lf 1098959680724262932) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 1062924286098538504) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277149) (lf 134148204068912) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188963496839159812) (lf 1376419) (lf 8117513256112264724548) (lf 1188963496839159812)) (node (lf 1089973376418857106) (lf 14630469716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 115461539381296) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 7453313349478921994260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170760) (lf 1134986279256260624) (lf 87970662170760) (lf 87970662170760)) (node (lf 67623924883483) (lf 9150666037728258162766) (lf 67623924883483) (lf 67623924883483)) (node (lf 106390194929471084095471648) (lf 945863680263340100) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 1098979471933243428) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569877) (lf 13825064984) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 860285394758287372) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 129755190755432) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 97861903990832) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 85768350105628) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 122608700391460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 747674509326467084) (lf 16846315699) (lf 16846315699)) (node (lf 3228009) (lf 8117450195821876772914) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7305757431078695960632) (lf 1106053)) (node (lf 101166412513416) (lf 16912810108) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757764691) (lf 860280998456541222) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 846753702739410956) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 16912769148) (lf 1099008059235991656) (lf 13624369291)) (node (lf 7852236821) (lf 9150449847353957941294) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278219) (lf 909832140035276850) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 9002902902068126203924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5704491029) (lf 9150368766067990708240) (lf 5704491029) (lf 5704491029)) (node (lf 8389107771) (lf 1080983764853325914) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 108858631249990) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 134148203872292) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615890572) (lf 105559559241752) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277897) (lf 860278798225293332) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063399416036) (lf 74770012209160) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 990895278289027120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 1062950674377605176) (lf 4630618117)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 91266445205542) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 1062930883167944724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 981897979403911246) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 963872581281824826) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1004406083345154104) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 91264834125860) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 963849491537641488) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 1004406080123928584) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1062972121162809418) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 801731998506172454) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 1117010363385823256) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 122605479264276) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 9002812823478508863496) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 115454224498736) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 105564055535640) (lf 103361072988220) (lf 11208302727)) (node (lf 62126769446929) (lf 12885590080) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433477) (lf 105015708942384) (lf 7852433477) (lf 7852433477)) (node (lf 8255135803) (lf 1098959680723877908) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 1080983768276009050) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719529) (lf 113256140800078) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 990896933999181884) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 846774590507466788) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 85768349646872) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151800) (lf 1062972116733624328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621361844068098148) (lf 122609640210514) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522863) (lf 846770192460939306) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 7084387479601361141788) (lf 6509830161) (lf 6509830161)) (node (lf 15906611341) (lf 105014769303588) (lf 15906611341) (lf 15906611341)) (node (lf 7852679251) (lf 666609713080860684) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 8117396152626348228658) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92918464454789) (lf 117659019796566) (lf 1098986069003403332) (lf 92918464454789)) (node (lf 3825623061) (lf 16912449620) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553951382) (lf 12818645040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 8707691946493453205524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 702640713149677584) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 1080981565829988436) (lf 103916399648923) (lf 103916399648923)) (node (lf 843843) (lf 107764958167108) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 103361072824356) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 786456) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 1004410478438940684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 134148204068959) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 1062947375842476080) (lf 3440961) (lf 3440961))) (node (node (lf 10847144912192639614982) (lf 963856088607408156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532684431) (lf 122609103093796) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 882782497342357516) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 891810588123512882) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 846777891995222072) (lf 1138823)) (node (lf 10994736874783047434250) (lf 100066833203254) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 1004400584578973734) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 9002893890470824935436) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 963870386754863158) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950965997588) (lf 8855401021365870575662) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 50033349713947) (lf 122607492530226) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 990873288056635412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10470203538) (lf 864770299735310352) (lf 10470203538) (lf 10470203538)) (node (lf 8389107741) (lf 1135039055815114848) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 1098987173548294214) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 134148204068900) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 963883575726948376) (lf 221207) (lf 221207)) (node (lf 1622152) (lf 122605479002132) (lf 1622152) (lf 1622152)) (node (lf 7449960527) (lf 882780298319003656) (lf 7449960527) (lf 7449960527)) (node (lf 3260747) (lf 909834881834975280) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 89619862126608) (lf 9003074058645175894072) (lf 9463472261)) (node (lf 96218744414351) (lf 11677728814) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 1099000915765919782) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554745) (lf 765693303735009300) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 1135020366734786638) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 963875879145603136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 101162049855544) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 101158828245028) (lf 2056383) (lf 2056383))) (node (node (lf 2214797333) (lf 9298140877041540218896) (lf 2214797333) (lf 2214797333)) (node (lf 1564859) (lf 909801897895477256) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 122609640030288) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 9002857875967457067046) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 136347495694360) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 990873288258060308) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695729) (lf 8707691939896383438856) (lf 62129722695729) (lf 62129722695729)) (node (lf 3178841) (lf 134148203872304) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 136350381572120) (lf 8707809062073997606972) (lf 11208417415)) (node (lf 3959873587) (lf 131954281152576) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 122608700391472) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 7453286327881157722132) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907429036952849072140) (lf 702640708586242064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105565532897448) (lf 8043744299713359953998) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 1099000917242314812) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 1062947375842476068) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 113260972589080) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1004384090159480844) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 1098993765584724050) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 7231925411090868355114) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 864776896805077020) (lf 12953329809) (lf 12953329809)) (node (lf 129757137682572) (lf 105015306240036) (lf 129757137682572) (lf 129757137682572)) (node (lf 7718199347) (lf 6936642381429482881036) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 7231970451485188653106) (lf 3539297) (lf 3539297)))) (node (node (node (lf 756683911430455428) (lf 12215148598) (lf 9003002008747719229510) (lf 756683911430455428)) (node (lf 7852236851) (lf 136353804124246) (lf 7852236851) (lf 7852236851)) (node (lf 8120885333) (lf 129749620613168) (lf 8120885333) (lf 8120885333)) (node (lf 139105067245789) (lf 7453331363877431509012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 864783497096069136) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 1117012562409111636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 107759119400996) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 864786790262095896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 122604942393356) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 5460866824533992112136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 891813885987192880) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 9298140883638609985564) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998018190) (lf 115461539381284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187077582389332) (lf 1098955282677366796) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3309933) (lf 909824988243640370) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 1098976173398556722) (lf 90117)) (node (lf 8486322021408760414342) (lf 12886278208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 6980100132) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110105330) (lf 828739302619283468) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5033517067) (lf 14362894422) (lf 1098999263142838352) (lf 5033517067)) (node (lf 4094107669) (lf 16643981408) (lf 4094107669) (lf 4094107669)) (node (lf 8120967253) (lf 860290894866645042) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719069) (lf 9002857866071852417044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161240211) (lf 9664364560) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1135039055815114836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 111056043720740) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 864791188308672536) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430101703) (lf 76972794044428) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091627) (lf 6567707497755597504520) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 1062950674377408560) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 8707746009480191049784) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 113260972638286) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 1004411579695415334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 81367081975828) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940491) (lf 927843788759089210) (lf 9731940491) (lf 9731940491)) (node (lf 65424633159703) (lf 9150449851752004452406) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 105015306682418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8707854076080038838292) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 9150512881256066826256) (lf 3691192343) (lf 3691192343)) (node (lf 105565801365660) (lf 1004384089891045384) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564517) (lf 1004418179181199434) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 945847186716229670) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 119852807913496) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 1004406080929234964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 990866690986606600) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 1062957271447273520) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 85766403489816) (lf 891816085681651772) (lf 13221666949)) (node (lf 1071961176664260774) (lf 12214501430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 1004411579963850794) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905708437688) (lf 882786895388868628) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11745222795) (lf 10939531348) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 963875879816708160) (lf 8120639543) (lf 8120639543)) (node (lf 12839366271999406669852) (lf 1004410481660166204) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958079) (lf 5369102372) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 92369445945368) (lf 1269787) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 990866691188293640) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 14966128720) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 990883183661285414) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 1062930883168428052) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541484) (lf 9002893888271801679880) (lf 140753663541484) (lf 140753663541484)) (node (lf 3391835) (lf 1062970465587003440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 89620667432988) (lf 891820483728162884) (lf 1188959098322862084)) (node (lf 837769598262853778) (lf 13825212494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7986667603) (lf 12818448432) (lf 7986667603) (lf 7986667603)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 963849490866044944) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 1080977167783559246) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 107758515519556) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 990893079265738788) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237069837) (lf 12214255640) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630403) (lf 1004396184787566604) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1062972122370768988) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 828760191729549360) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 8855364982673246896156) (lf 352291) (lf 352291)) (node (lf 61028331806795) (lf 122608163455012) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 76969035464716) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 8707709977384637136946) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 1098976173398753330) (lf 90119)) (node (lf 12349415590) (lf 1376352) (lf 12349415590) (lf 12349415590)) (node (lf 1513271053890756624) (lf 134153237332004) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023543) (lf 7305757406889440149516) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 16107462768) (lf 9003002015344788996178) (lf 13624254603)) (node (lf 7852204053) (lf 138555109113976) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248956272724) (lf 1004410480989077554) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104664527069) (lf 882786897804951572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946361877) (lf 138548129792016) (lf 1946361877) (lf 1946361877)) (node (lf 35738222026781) (lf 1080981565830070358) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 990900776048754758) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 120952453726244) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939732) (lf 102260219002904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 1099000914021089292) (lf 14430036103) (lf 14430036103)) (node (lf 16175177957) (lf 666607517010395144) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 909830483788398640) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 734172510832263184) (lf 945857082321141816) (lf 4630585349)) (node (lf 1433647) (lf 136350717116500) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 1004418176765280294) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 882786895388770324) (lf 2039929) (lf 2039929))) (node (node (lf 10537279629) (lf 105564055699520) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957911) (lf 864793388674187322) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1098983324385181746) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9003074038853966594068) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 79171280338960) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198940) (lf 122604673695752) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 111057654505546) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 6936777503711955402790) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 138546787287064) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 1004411578487455764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 801715505831755784) (lf 16040911055) (lf 16040911055)) (node (lf 3244369) (lf 111056043720752) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 100066497314840) (lf 8707773033276978577468) (lf 4765048839)) (node (lf 35737416622097) (lf 119859250413626) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820741) (lf 122606955855914) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 990873288056373268) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 117660831187030) (lf 13892968591) (lf 13892968591)) (node (lf 8120705081) (lf 9150666030031676768320) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 122608163618876) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 129749620228132) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 864776894657298456) (lf 6107127827) (lf 6107127827)) (node (lf 106115557171361) (lf 122604674154504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621357445551800420) (lf 134155384815696) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359023) (lf 9003074048749571244070) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 15906611397) (lf 1099000914557960212) (lf 15906611397) (lf 15906611397)) (node (lf 17181843694) (lf 9002956938666584981512) (lf 17181843694) (lf 17181843694)) (node (lf 3342685) (lf 1099008059235991600) (lf 3342685) (lf 3342685)))) (node (node (node (lf 92918464454791) (lf 100066833752118) (lf 9002956971651933814852) (lf 92918464454791)) (node (lf 8929061901273685835922) (lf 786516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 122609640030256) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 828743700665794580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970662154376) (lf 7600761199080276983824) (lf 87970662154376) (lf 87970662154376)) (node (lf 94905178124558541550665754) (lf 9298239990318203011150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1004418178778546244) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 882808885621522468) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569869) (lf 688152) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221260487139394) (lf 1004400582834143244) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250155) (lf 129749620686943) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 945853783786012720) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069256880132) (lf 1080949679992766492) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 108864469516324) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 801717702841729036) (lf 16309182643) (lf 16309182643)) (node (lf 3260777) (lf 882803390479368242) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7453331383668640809016) (lf 1138821)) (node (lf 12349415560) (lf 864786797241565230) (lf 12349415560) (lf 12349415560)) (node (lf 63228026200147) (lf 1004396186532397094) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896983) (lf 8707709956493916209164) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 13624500363) (lf 13624500363)) (node (lf 7852040213) (lf 95663954755630) (lf 7852040213) (lf 7852040213)) (node (lf 51133398278171) (lf 1004413779524010034) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 909808495569223700) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83418980732527781374738436) (lf 7600923328666862616592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575901) (lf 1117012562409160794) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 122608834904134) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 120953259130916) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 1080969471201902616) (lf 270363) (lf 270363)) (node (lf 1622212) (lf 1004393986301149204) (lf 1622212) (lf 1622212)) (node (lf 1957999) (lf 801715503818375176) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 103361072824368) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 1098979471933440056) (lf 2483200005)) (node (lf 61026049810471) (lf 102266258800686) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 122606687420454) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131065) (lf 1098959680723779604) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301739535) (lf 113260637192270) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 927847081992372288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 1004410481391730744) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 846770192460890148) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 8855401004873196158992) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 882780300131205128) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1098989367538212938) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9002812839971183280166) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 119853210615832) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 945860935041040404) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 7231952413996934955016) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 120952453726256) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 105557613084696) (lf 1062952873400860732) (lf 13355786375)) (node (lf 1369155862660497424) (lf 117660629778496) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5704818709) (lf 103360468844592) (lf 5704818709) (lf 5704818709)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 131952334995552) (lf 44531361882121) (lf 44531361882121)) (node (lf 136902151184567) (lf 1080977167783460942) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944732) (lf 122608163815484) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969249) (lf 97861903990820) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 1080949679992307736) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595545760) (lf 1098983321566609416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1062964968028889170) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 93463857463338) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 9297996768450533867548) (lf 6510092321) (lf 6510092321)) (node (lf 129757137682628) (lf 122606955348004) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679219) (lf 666609713886167052) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 828760194950823986) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9731907717) (lf 11275624544) (lf 9003074065242245660740) (lf 9731907717)) (node (lf 7852204083) (lf 119861129461846) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553853078) (lf 6980100144) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 9002839851673342902292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5570453523) (lf 8855139796094808195088) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393267) (lf 1117010363385823316) (lf 138001394393267) (lf 138001394393267)) (node (lf 843811) (lf 107759119622212) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 1062952873400696868) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 16107044888) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 1004411577950584844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 134155384815720) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 1098976173398310960) (lf 3473729) (lf 3473729))) (node (node (lf 100617059377319) (lf 8855401011470265925660) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 12818448420) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389599349) (lf 76971183046668) (lf 8389599349) (lf 8389599349)) (node (lf 3195245) (lf 8117459203021131530290) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 8707709980683172020280) (lf 1204359)) (node (lf 10994736881380117200906) (lf 102265856458810) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026183699) (lf 1004403883113906214) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 990868890010124300) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206973497100812292) (lf 100066497658934) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 1116988373153349678) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 945860937054306354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 81370840432660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10000416900) (lf 8855301925681393827856) (lf 10000416900) (lf 10000416900)) (node (lf 106115557187741) (lf 122605479125012) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 1098987168514957382) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 1099008059235991588) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 113256140750872) (lf 778267) (lf 778267)) (node (lf 1605768) (lf 860285395295158292) (lf 1605768) (lf 1605768)) (node (lf 7449960495) (lf 990866690986508296) (lf 7449960495) (lf 7449960495)) (node (lf 3293515) (lf 107757508788272) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 1080953530431176720) (lf 882808886426894396) (lf 10000343173)) (node (lf 131403384971431) (lf 131953073193006) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 122606955397162) (lf 7852433491) (lf 7852433491)) (node (lf 141303956283577) (lf 6936741465019331723284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 117653516222499) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 981890277923520576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 1098983324787834936) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 103358119936036) (lf 2023663) (lf 2023663))) (node (node (lf 1677893641) (lf 1116971880478933008) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 1004413776705437704) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 120952655151184) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 882796793409601574) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 138546787385368) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 1004423673115541524) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722499121) (lf 7231970428395444469768) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211609) (lf 990907372917112880) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 8707854098070271393852) (lf 13355901063)) (node (lf 102816619585683) (lf 136352327729216) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 108864469516336) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 801722102901522452) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429036952849072136) (lf 9663873040) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1116998273120780456) (lf 963883576398102606) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 1098976173398310948) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 117659019165720) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 105012755988492) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 1099000918718709842) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 801734197529428010) (lf 3408183) (lf 3408183))) (node (node (lf 105563922071696) (lf 9298023790048298139676) (lf 105563922071696) (lf 105563922071696)) (node (lf 1062970471896088716) (lf 122607492284452) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 666609716033650700) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 846774591849726002) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1138699) (lf 12483584058) (lf 9003074066341757288518) (lf 1138699)) (node (lf 3422855189) (lf 14630518874) (lf 3422855189) (lf 3422855189)) (node (lf 5839167513) (lf 129757338239024) (lf 5839167513) (lf 5839167513)) (node (lf 139105067245757) (lf 846758099175309332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161191059) (lf 1080956279210246160) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1135026961187029076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1062957271447273508) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 95663149137944) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504854511682) (lf 1004418175020449804) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639371844329750628) (lf 630578717038575624) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178821) (lf 101160438923312) (lf 3178821) (lf 3178821))) (node (node (lf 127005875314855) (lf 1080949679992864796) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 122609640030244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 7231925394598193938444) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342701) (lf 9002920932959310135346) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 990889781536456754) (lf 155653)) (node (lf 8486322024707295297670) (lf 13825802318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756686) (lf 14966128676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136355885498596) (lf 8117396131735627300876) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9597722763) (lf 14631067738) (lf 129749620686928) (lf 9597722763)) (node (lf 7852236857) (lf 16912449632) (lf 7852236857) (lf 7852236857)) (node (lf 6510256153) (lf 1004406082942500914) (lf 6510256153) (lf 6510256153)) (node (lf 141304224719037) (lf 882786896194338836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161436819) (lf 9664462864) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 981902372954128470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 108858027147334) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 990902974870536228) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730829) (lf 1080963973643681816) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503843527) (lf 122604942589964) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 6789068426640514777096) (lf 16175177963) (lf 16175177963)) (node (lf 3342661) (lf 1098979471933243440) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3539327) (lf 891813886658396216) (lf 872488965)) (node (lf 1053937981793255562) (lf 117659019165780) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 909832139229970470) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 801722100888141844) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246859) (lf 102265520914490) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855654) (lf 963870381587464246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 122607492726834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 9003001981259928535060) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 9298086833846011674640) (lf 5838675991) (lf 5838675991)) (node (lf 138551351550138) (lf 105012487553032) (lf 138551351550138) (lf 138551351550138)) (node (lf 6778560549) (lf 990902975072010314) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 990883183661023270) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 6443139096) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 882810540257738772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 1062924286098276360) (lf 16175194287) (lf 16175194287)) (node (lf 3539279) (lf 1098986069003108400) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1105927) (lf 11275624472) (lf 7748524327043827548220) (lf 1105927)) (node (lf 1071961176664260750) (lf 136351656640566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 93464864358442) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477880) (lf 891794094777827348) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892706443) (lf 131952334995540) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 8855401031261475225664) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 1004411581171810364) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1827007) (lf 115454224236580) (lf 1827007) (lf 1827007))) (node (node (lf 3959660571) (lf 10469212184) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1004423672310235144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 129749620613200) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244331) (lf 91266445082662) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 105563585773596) (lf 4362346525) (lf 4362346525)) (node (lf 15906611403) (lf 1062972117538930708) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541484) (lf 990866690986868744) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178845) (lf 1098999263142838320) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1188963496369373188) (lf 1080953531236483100) (lf 107759119499332) (lf 1188963496369373188)) (node (lf 1089973376620322978) (lf 131955220676686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7986667591) (lf 6375997488) (lf 7986667591) (lf 7986667591)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701))) (node (node (lf 79724123619464) (lf 79171279847440) (lf 79724123619464) (lf 79724123619464)) (node (lf 32439015923739) (lf 1117005965339394126) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321745) (lf 122608700489796) (lf 6510321745) (lf 6510321745)) (node (lf 1157563659344281792) (lf 101162049536036) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 33537050976269) (lf 12482723864) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 105012756086796) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1098999263142862940) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 846774590507466800) (lf 3440955) (lf 3440955))) (node (node (lf 1368227) (lf 963856087936303132) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 107764957872164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 846753699786424332) (lf 16577880243) (lf 16577880243)) (node (lf 3178857) (lf 9002857882564526833714) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 9003074055346641010738) (lf 155659)) (node (lf 11342758024) (lf 16107503728) (lf 11342758024) (lf 11342758024)) (node (lf 1728595) (lf 134148203995172) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 846753701128798220) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 16644333688) (lf 9003074072938827055186) (lf 11476787339)) (node (lf 4093943829) (lf 864786791604420654) (lf 4093943829) (lf 4093943829)) (node (lf 1549291054145634328) (lf 891817741525762098) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139104664527037) (lf 8707745989688981749780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 46731190542357) (lf 783705505637187600) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 1117010363385905238) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1004423676470984774) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 6979977252) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 105558753935384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 105013292859412) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 666607518621007880) (lf 16980517101) (lf 16980517101)) (node (lf 3260743) (lf 103359462211632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 92369916657680) (lf 990893079265935416) (lf 1409392645)) (node (lf 26941189349415) (lf 119858042503258) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089990970954113218) (lf 1004423674323501094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 81369229459476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 702640716170477700) (lf 105564055797824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669491) (lf 9298023806540972556346) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 1099000916571226162) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 91262686642212) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 1080943082922999824) (lf 14429642899) (lf 14429642899)) (node (lf 138551351550108) (lf 1004400582565707784) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892455) (lf 122609103339594) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 7231925408891845099558) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 117654187327512) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 1004413777510744084) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 8117369107938839773192) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 990902974870536240) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 945859281344397372) (lf 9597689991)) (node (lf 62126769446959) (lf 12483035194) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499029) (lf 1062972119015325738) (lf 7852499029) (lf 7852499029)) (node (lf 8389615675) (lf 81370840170516) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 1117010366271782998) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 963883575726997582) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 945860937725395004) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 134148203610148) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 927827290380009496) (lf 6107389979) (lf 6107389979)) (node (lf 141300197728441) (lf 1062954524547579912) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598311524) (lf 1004423677276291154) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457327) (lf 801734195516145706) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 138548935098396) (lf 6509830169) (lf 6509830169)) (node (lf 14832672909) (lf 105014500835364) (lf 14832672909) (lf 14832672909)) (node (lf 17181843692) (lf 9003001974662858768392) (lf 17181843692) (lf 17181843692)) (node (lf 3318163) (lf 6936804531906789441586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 102265857007674) (lf 9003002007648207601732) (lf 9731907719)) (node (lf 4094107699) (lf 16107044948) (lf 4094107699) (lf 4094107699)) (node (lf 1108007568553951430) (lf 120959097602096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 8117396136133673811988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1204243) (lf 702640712344371216) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 981902372551442516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 990899676537126980) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 103359462211620) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 14362001432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463387459588) (lf 1004406080392364044) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15772246187) (lf 129757338239080) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 990889780730806320) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 1116978477548601372) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 122608834625572) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 828739301008605196) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309929) (lf 8707746006181656166450) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 846777890384609336) (lf 1204357)) (node (lf 1400875) (lf 1080959579355742254) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 122606686961702) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 9002857861673805905932) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 927841589735833654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950966112292) (lf 1080959575597416494) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 67626206978123) (lf 105015306485810) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131196) (lf 9002920916466635718676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85771907383428) (lf 864770298930003984) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389140541) (lf 1135026961187078234) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1062958370959122502) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 1098999263142838308) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 1116998268757737496) (lf 270359) (lf 270359)) (node (lf 13289160840) (lf 1004396185324437524) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 828737101985251336) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 1062952873400696880) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 927831143100301328) (lf 9003002001051137835064) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 105564793733166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1062972118746890278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121032761) (lf 747678905225494548) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301723147) (lf 113262784675918) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 927847082797678656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 1004411580903374904) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 990885382684229668) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 981863890047156240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 1004410478170505224) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 1099000918181838922) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 828753596270444582) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 1135026961187029016) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 1004418175557320724) (lf 14698504331) (lf 14698504331)) (node (lf 62129856946281) (lf 828737103596027912) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227987) (lf 6979977264) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 10939531288) (lf 1098981670956695612) (lf 11208351879)) (node (lf 1369155863667154960) (lf 119859653066816) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 7852433429) (lf 107764957872176) (lf 7852433429) (lf 7852433429)) (node (lf 16980599019) (lf 6936777493816350752788) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398541) (lf 136350381572192) (lf 44533509398541) (lf 44533509398541)) (node (lf 136901614297257) (lf 1117005965339295822) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 1062952873400983612) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 990889780730806308) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1376280) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 1098953083654496264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 1062972121699680338) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 990885382684278826) (lf 3375413) (lf 3375413))) (node (node (lf 10805813393) (lf 864776895999770652) (lf 10805813393) (lf 10805813393)) (node (lf 120959836651660) (lf 12818186276) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986896979) (lf 6567707499954620760076) (lf 7986896979) (lf 7986896979)) (node (lf 3490145) (lf 8707691962986127622194) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11342520453) (lf 131952670957680) (lf 108858631127110) (lf 11342520453)) (node (lf 4094058533) (lf 14362083414) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 14966128688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 7231970434992514236436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10134659219) (lf 11275468816) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1135024762163740756) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 122608700686404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 1098981670956531748) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 16643981336) (lf 121506572230805) (lf 121506572230805)) (node (lf 1876165) (lf 1004413776973873164) (lf 1876165) (lf 1876165)) (node (lf 68727060930661) (lf 1099008059235991647) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 846777889042399280) (lf 3506497) (lf 3506497))) (node (node (lf 96218610196615) (lf 981870487116922908) (lf 96218610196615) (lf 96218610196615)) (node (lf 999912930287337614) (lf 6375997476) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131093) (lf 990868890009862156) (lf 8121131093) (lf 8121131093)) (node (lf 3244397) (lf 8707755013380910923826) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 9002857885863061717048) (lf 1335431)) (node (lf 102816082649227) (lf 927847087629516864) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 860290894061338662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 1062926485121794060) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094170578948) (lf 1080963977066709046) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 9150666020136072118318) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1004418177570586674) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 1062930883168305172) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85771907383428) (lf 9150449830861283524624) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472891) (lf 105013293342740) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1099000917913403462) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 846767993437683750) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 1080977167783411736) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1098953083654012936) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 945863679390810160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 1116982327450206224) (lf 882808888037507132) (lf 13221568645)) (node (lf 131403384971407) (lf 136351119769646) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 860285396771553322) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477940) (lf 801722100888240148) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731956871) (lf 117658683621460) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 105559559405632) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1099000916973879352) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 107756703318052) (lf 2023647) (lf 2023647))) (node (node (lf 3825410069) (lf 1134986279256850448) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 74773166686216) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 122610311200848) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 9002893904764476096550) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 1135039055815114776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 81370840555540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454063665) (lf 846751502105542664) (lf 62129454063665) (lf 62129454063665)) (node (lf 3227993) (lf 115455700910128) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13356032135) (lf 927831143905607708) (lf 9003002003250161090620) (lf 13356032135)) (node (lf 133603213631667) (lf 138551351017536) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 122608834625584) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 801722104512135188) (lf 16846315707) (lf 16846315707))) (node (node (lf 79724190736521) (lf 783705503086870544) (lf 79724190736521) (lf 79724190736521)) (node (lf 136352328261814) (lf 8855401038958056620110) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 846777889042399268) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 119858042454040) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 122604942032908) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 120953259155548) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 7453331375972059414570) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 7896134290838605381660) (lf 1335331) (lf 1335331)) (node (lf 129757137633420) (lf 105015708942372) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846332147) (lf 666609717644263436) (lf 16846332147) (lf 16846332147)) (node (lf 3195235) (lf 7748479285549995622450) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885787659) (lf 12886237248) (lf 1098989367538090058) (lf 2885787659)) (node (lf 7852154917) (lf 131956025983066) (lf 7852154917) (lf 7852154917)) (node (lf 8120967255) (lf 134153237332016) (lf 8120967255) (lf 8120967255)) (node (lf 139105067180253) (lf 8117414150532183326740) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 131948912312404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 1098986069003108388) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 95663954444312) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027664488512300269574) (lf 990868890211549196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868458) (lf 7231754255613330292744) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195205) (lf 945857082320945200) (lf 3195205) (lf 3195205))) (node (node (lf 100617059360903) (lf 1134992876326617116) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 120959097602084) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028069) (lf 801717706465624076) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 945853783786258482) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 9003001997752602951730) (lf 286725)) (node (lf 101716168335497) (lf 1376340) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513262256791076880) (lf 129755190755364) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138554908754148) (lf 8707691942095406694412) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403029131) (lf 1335392) (lf 134148204068944) (lf 10403029131)) (node (lf 3825508373) (lf 136355548954736) (lf 3825508373) (lf 3825508373)) (node (lf 8120868889) (lf 882810542271004722) (lf 8120868889) (lf 8120868889)) (node (lf 141304224653533) (lf 7748515297854340235284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 8855419057754612645974) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 122608834707526) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 111057654333476) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 1116992771199516696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893165191) (lf 1062926485121916940) (lf 13893165191) (lf 13893165191)) (node (lf 16980484331) (lf 6936642379230459625480) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 882808885621522480) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 11275624515) (lf 8707755016679445807160) (lf 1409359877)) (node (lf 1053944578863022218) (lf 11275075668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 1004413778718703654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 828743699055018004) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720901) (lf 1080966176089964602) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 100062001266742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1062954527366152242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 1062930883168501780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 963849490866536464) (lf 3691175955) (lf 3691175955)) (node (lf 1135012671898730652) (lf 122604673597448) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 1004423676739420234) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1062940778772693030) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 131948912214040) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 882786897200971796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 1098953083654111240) (lf 16040943823) (lf 16040943823)) (node (lf 3178833) (lf 990900775847247920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 1335320) (lf 8707755018878469062716) (lf 2617319431)) (node (lf 1071961176664227982) (lf 105565599039546) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1004423674591936554) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200461496) (lf 81369229557780) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11745222791) (lf 136350381572180) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 1080969471202164800) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 1004413780195098684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445859000902036996286) (lf 120952453464100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 783712100156669976) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 105012488110088) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860044900) (lf 129757338239056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 1062940778772955174) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 10469670940) (lf 6509830173) (lf 6509830173)) (node (lf 14832722061) (lf 1098983322371915796) (lf 14832722061) (lf 14832722061)) (node (lf 16175186156) (lf 74773770665992) (lf 16175186156) (lf 16175186156)) (node (lf 3244381) (lf 129749620686896) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188963496839159814) (lf 1116982328255512604) (lf 1062957271447371844) (lf 1188963496839159814)) (node (lf 1089971177395601554) (lf 14362001492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839052823) (lf 14965932080) (lf 5839052823) (lf 5839052823)) (node (lf 68727732019293) (lf 7305739396888977145876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 87970662170764) (lf 1080943082922508304) (lf 87970662170764) (lf 87970662170764)) (node (lf 67623924949035) (lf 1135020364117311566) (lf 67623924949035) (lf 67623924949035)) (node (lf 8657838173) (lf 945863686705791044) (lf 8657838173) (lf 8657838173)) (node (lf 3162371) (lf 1062950674377408548) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 12885426200) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 76972189679628) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1099000919389798492) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 882803388063301680) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 981870486714220572) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 107758515421220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 76971182948364) (lf 16846315731) (lf 16846315731)) (node (lf 3211625) (lf 882803388868755506) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7231970454783723536440) (lf 77978150488493595035746308)) (node (lf 101166412513416) (lf 16644374648) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618231379) (lf 134155384815652) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 7748479264659274694668) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 16644595832) (lf 1098999263142936668) (lf 11476885643)) (node (lf 7852236837) (lf 7896071250339426730030) (lf 7852236837) (lf 7852236837)) (node (lf 1794139) (lf 1004411580500721714) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5704458261) (lf 7895990169053459496976) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 1135024762163822678) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 108864469794886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 129749620490276) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 963875879145439256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 122605478903828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 9002677715489687502856) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 945859281344233520) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 101162049732664) (lf 2483134469)) (node (lf 26941189349391) (lf 1080983768611553370) (lf 26941189349391) (lf 26941189349391)) (node (lf 981902380672499858) (lf 105014501376038) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131113) (lf 81370840072212) (lf 8121131113) (lf 8121131113))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 102261024522298) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 860290895269298232) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 846767993437601828) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 1134986279256752144) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 860290892048072712) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1062960569982378058) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 7305712385186817523750) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1080981565829988376) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 81370236452884) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 801715507442368520) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 1062960569982206000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10134560903) (lf 105557411520536) (lf 990895278289190972) (lf 10134560903)) (node (lf 62125695688721) (lf 138550948364346) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820693) (lf 105015306240048) (lf 6241820693) (lf 6241820693)) (node (lf 8255332443) (lf 1062930883168043028) (lf 8255332443) (lf 8255332443))) (node (node (lf 1187857) (lf 119857706958938) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 981897974504915022) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 1004418178241675324) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 828760191729549348) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 85767544340504) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118368) (lf 1062924286098661384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621361844068098150) (lf 115455701016658) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506479) (lf 828755793683021866) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 783712103512260636) (lf 4362346513) (lf 4362346513)) (node (lf 15906414733) (lf 122606686879780) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 1062924286098735112) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 828760193340211250) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520455) (lf 107215269986368) (lf 1062957271447568452) (lf 11342520455)) (node (lf 3825623077) (lf 16643981396) (lf 3825623077) (lf 3825623077)) (node (lf 999917328870719638) (lf 122610311200816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 828743702276407316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 8043483056850111528976) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 117654187327572) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1004423676336767044) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 990895278289027108) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 14630469656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 882782499154460684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 134153237332072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 97863514603568) (lf 3408193) (lf 3408193))) (node (node (lf 10847144907794593103878) (lf 1134992876326518812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 111063492804644) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 846753699786522636) (lf 2007157) (lf 2007157)) (node (lf 3342697) (lf 9002893911361545863218) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 8117414170323392626744) (lf 1335429)) (node (lf 58827831894059) (lf 927841590071377974) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 860285396503117862) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 882782498147827724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 100066497560630) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966112276) (lf 1116988373153251374) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398212635) (lf 97862910869554) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 945837291111841812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85771907383428) (lf 7896071233846752313360) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 1117024657037197408) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1062972120894373958) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 129749620686884) (lf 3522833) (lf 3522833))) (node (node (lf 778273) (lf 113255335444504) (lf 778273) (lf 778273)) (node (lf 13289160840) (lf 105013292957716) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 846751500763168776) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 1098981670956531760) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 89619862028304) (lf 1062950674377801784) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 11677630510) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 1098983323579875366) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 6936723450620822208532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723143) (lf 1080977171206242382) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 8855365002464456196160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 105015709335608) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 97859890708516) (lf 2056415) (lf 2056415))) (node (node (lf 1677910037) (lf 8855419019271705673744) (lf 1677910037) (lf 1677910037)) (node (lf 1581247) (lf 1004411577682149384) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 115455096930384) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 7231970444888118886438) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 131948912312344) (lf 1826967) (lf 1826967)) (node (lf 15772246155) (lf 990896931314827284) (lf 15772246155) (lf 15772246155)) (node (lf 62129722695761) (lf 828737105206640648) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277139) (lf 129749620490288) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 131952334995480) (lf 945859282820808764) (lf 13355835527)) (node (lf 1466419) (lf 12885688384) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 107758515421232) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398537) (lf 1117024659922944112) (lf 44533509398537) (lf 44533509398537)) (node (lf 136902151184553) (lf 1135020364117213262) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 1062972120223285308) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 97863514603556) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 102265856147480) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 860268902083624972) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 1098993770618060882) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 6936777505910978658346) (lf 3424565) (lf 3424565))) (node (node (lf 12953329821) (lf 8043645193033766928412) (lf 12953329821) (lf 12953329821)) (node (lf 129755929673868) (lf 14965669924) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986896947) (lf 6789068428839538032652) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 9002839868166017318962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342585993) (lf 11678277678) (lf 1062958370958999622) (lf 11342585993)) (node (lf 4094058517) (lf 131955757547606) (lf 4094058517) (lf 4094058517)) (node (lf 6510272597) (lf 129755190755376) (lf 6510272597) (lf 6510272597)) (node (lf 139105067245805) (lf 7305757411287486660628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 783718703803252752) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 119853210615892) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 107757508788260) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 16912449560) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613957) (lf 76972189941772) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 882806686598234160) (lf 3522881) (lf 3522881))) (node (node (lf 127005338443943) (lf 8855419025868775440412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 14965932068) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566549) (lf 1062926485121531916) (lf 8389566549) (lf 8389566549)) (node (lf 3260781) (lf 9002902918560800620594) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 882806687403638840) (lf 1204363)) (node (lf 129205167055019) (lf 105564391342144) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 1004406082137194534) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 1098955282677628940) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094371930116) (lf 1116992774085738550) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 864791189650931766) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 990896933328093234) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 1098959680724140052) (lf 1056891) (lf 1056891))) (node (node (lf 10470203524) (lf 927820693713305616) (lf 10470203524) (lf 10470203524)) (node (lf 139100906021021) (lf 14966128703) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 111057050402890) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 882796790993518630) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 1135020364117164056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 828743701672427540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 801715503818473480) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 990899676335603760) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 85764256006168) (lf 8707746011679214305340) (lf 10000375941)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 882810541734133802) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 828743699055116308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745239183) (lf 119857706909780) (lf 11745239183) (lf 11745239183)) (node (lf 4362543159) (lf 1080969471202066496) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 882810542942093372) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 108856349163556) (lf 2023615) (lf 2023615))) (node (node (lf 3825410057) (lf 9150666003643397701648) (lf 3825410057) (lf 3825410057)) (node (lf 1581121) (lf 122604673957896) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 12818645072) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 891803991053746214) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 92369446502428) (lf 1318945) (lf 1318945)) (node (lf 14832722117) (lf 122605479460884) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991998988336) (lf 8707709954294892953608) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3277145) (lf 1062964968028782640) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 89620667334684) (lf 1062952873401057340) (lf 1122313)) (node (lf 133602945163411) (lf 13825114190) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 111063492804656) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 8707664924895688933396) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520417976457) (lf 864770297587499024) (lf 88520417976457) (lf 88520417976457)) (node (lf 136352328261800) (lf 981897974907617358) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827035) (lf 909834883244310596) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 101160438923300) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 11275075608) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 122610311299164) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 9002857878166480322602) (lf 3522871) (lf 3522871))) (node (node (lf 303139) (lf 8043708243428550230044) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 122607894986788) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 8707529812508821061644) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 8117414167024857743410) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5033271307) (lf 13825761358) (lf 990907372917112912) (lf 5033271307)) (node (lf 7852154901) (lf 138553095848026) (lf 7852154901) (lf 7852154901)) (node (lf 6510272537) (lf 134148203995184) (lf 6510272537) (lf 6510272537)) (node (lf 139105067180221) (lf 846758100785922068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 136347495694420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 108857020432420) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 1080959575597105176) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 1004423672578670604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 8117197971152999383048) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227973) (lf 990893079265738800) (lf 3227973) (lf 3227973))) (node (node (lf 6715398561535624495238) (lf 11678318638) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 122610311200804) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375473) (lf 97863514849330) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p26525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa132c1e904c909a60f482688453079c114438f86c60e3a219c367086511b6270846c88df13842374351866e0d421a9c33706a50d3e19b834e8953137c25444a589be1292251c4df0945129e26f84a6a3070d8c8c1516586ce45928adc1e722b545060eb9140a1c71384871511583d244528c6c5a50b951c76408871c848b07fc101853d04891c9e393819ea317140c3005189808604523aec8110eb9461e02a81bca30b054c0c3458983ae0d522c1c5830b12143a8c1c05d0a860e3a063c0c70186008a1b8c35906e146067258f9102ca37d28bfc59f0b8510c61b384308e471de4391517d8cb20bfa8bdc487090611e44d6459f8b42167c287517980a200ec03c51778d561acc34944318bd610c28bac4e10c4a0e2423951739796356c2238cfe88630414218430186720c023a4c76b0e9142564d89095081e2c328b8c0fb086545be2a09166a2db00ec08b916b803601e28b4cbff086e2fea8b3c0510405459626f84e1085915062a0853d0d8d2a461278a90a2c70d9c07d8430a2c31964180515f86ce10c286ac7ed0e031f34380474b8b821bde86a874a8baf02c411b45378a6e175c15084f503e21bdc3f1430386720c0a8aec3390cb20c0a8adc56d0126089a123c33d048d456619b81d7069d455e28b854ca2ab090c8a9c5ad0b52143a1b6c35906d945460f1807d0435453e28b8370a29b1acc3548644a2970ce42ee85e10609452619c85dd0bc20bfa8a3c1e30106086a1b9c51d06e51d0e28e855706b2078c03e803104361d0c1b947838f9a1e0a858c5270d1a18023a2c68f0c051c6e3b5871a8e7b150c85847138dba1a62324c40303a21b4c26b8597066a02c417087cf0fa6208440187250e96207c3898801228a08dc06c80db0b7e170410a8533008e01f401285570a26086c3a387450f9a203437887df0e7a003c27a81f1024e18540cf86a70286192418151458b2e0cd412780b10469450e05f80e6a2830c8489fc6dd06a944f63678344a277135c369840309d144e61ac851d06dd44de8668730a26b195436c86c6a2670d8c27184e1071d03ae041821881cb03ac0d280e49dfb3bf4291851f20e53bf677d851b1df910d60828434854f0ccc153513180560dba897c36300ae032c1c7512d804604bc12f82b6a25720843a551298fa21c8640d87208cab1954329850ea24f0764892c0bf01d1448e2b285b08403079410050b183ca42c21abc3370dc20b4c1ab5121866e0d5a88fc657099e1a621fbc4e301960fda88cc4d703a64464274911d8eea1f563eb87d4a2370764074511983a60d22328c651029a0baa330c3390cc2167c363511789be0ce433186c6a22b17ac0828266a227176c28781918c3618120c7c18f0342064287bc4f521ee15fa888c53900960e02887c1eb221b018c885c7330df7205437d51098b4a1722883c0f9220b00fc881c17f0229191e3bd87e506e217d42a646438c8e1aac32151018fea1cd287fc6690afd43f601280d3013543ee374877aa1f313d487bc7f110261f6a87ac5b90af543ce2db90f18aaa15ea877c5b90a9543b6056817102f206f2875c36f0afe43a63bf87f5901a1fd23a1d0e90e851e4e3c990e990261dea873c79310261cc2872c181022d438e314813308e11c663fe8718a1c3027486fc79310261c1286ec167013d436e2d185c8a1b31694123411f8cae129208cc11f002a04622c0c089015915f62c084ed0af9173607a81148b8f171c35685cca1a715542bf50d189de152a07ac0f701ea06f239dc53321a61534868873a87ef16bc1fb469d867a09121fdc4e30b5e0fea34dc69b0d521a72856c1e921594326004800321911d0627183f68def1bdc3a0478f8f9a1e3a86bc6a70b82207c86ac8210ffd1e1e40987928dd31ba43c350d3800e000429981eea1a3204c3f250cf879e3c3a866c8130e8543163c487949ec3155c86247b78aae15547b046ef8dde1eda865c009000214c41bf47e78a9a1bb637687e68f131bb43c450c98aaa0e9a863c797101a1ed2862c7f10afd430e2bf879b8f26204c3f84241867a0902379c6f30f354306409873aa17f14cc2a650bd81f6047285dc7d32173200c38950b7825a04c4011412f825e04ac0114355866e0d5285ac65702aa1292859c0b10496036a858c05d04052a8e26f83ad07ed261e18d81d706a90d1e19783468c1303e4133406b80d601c401146038c1213ec3014983930e2a8c16682c313052a8e4c38aa3058226524c3c2cb057e0b244c349b1890a120c23b89b0949742c41848a4b149a12b452450b194a229542568a56a15f16f42dd9036a15b03e42f08266a157068c0d5818ca15306940d6818ca14f0aa416e41eb83be07aa84fd0a3214e427a84cd099215209b41408ed2a1533f6c1378eeca14f429c77a826f1fc9428e851828504da0a0476d50a1a1420a141408ecca14f09cc1448ed0a14b3aec13e8f64a13f427c851d0a304f20a3c76750a39dd209d47eb50a19d720a3c7c2509f9dba3f3413e901ca13b42742dd85b71f2542767ca85bd20bd426e84d8f710b7a402284dc5bb0b6e3dba84ccfcf1dbe09d480a509780aa01640de4911849a09444885095a12a120c23c8b04a12b2c4c23b8b089ba300fc08e4d7b8872112c7504d799af635e401280291ba135e66bd8d81005e35e26bdc027005a00cc6bd50938a1a142c03780750045) (q (ReplayFast.packedGroup 6 0x248a927d1cb2336493a92cc5af01960fe2927d24f150d46be0a880c5235d495e1c8820ca45704a491552558722084a929c17b01e94946044924aa49f2a0c2018908a417482c1b7524d80ee03a2925c563044947c618f91f0a32b074c8ca524982a64582923c5e123dd49162f08604a487073c8a286d522561db41a451f38fbe47ca85dd0bb01b147d68fa80d8a48300e4056523f808e07c2916c5af245948f612081b3057548ee2b58226a473042c0e0816c9b4f093c2df47d384fa369a3d0c7a10fa548de07c8262a46b04cc2395233854e1d7c35346718d9a19c2918c0c7048d48be12c8f64a45b032c123522b8c2e0a9a914c3f722b6453a913c3b502ba129a912c3ad24493a962fb81111d49489635486ad094e488e0d68740a443145c1b7521f849e28f290ec03f0b01486e391866ea43300fc0565217828e126a90ac1ad094d484637687dc8de707cc12182410d7648421f2c3e707ca14c437983a8a42707cc123921183660ae28a7c0cb229d483e04d870d0f0948363c2836ea4171534904c6ed0ef9481e1c183f8a40b0e0c1f95203835a03a2900c38707e944760e9911ca3ff13e42838604a3fb0e0c1c951fb816603628fcd1c906e107f60fe825b0045053e0a78151004508460f68210a3ef055c0de513f83b244fa8fad0b90e5547ce3ff85bea3e3054c8ae51ef8a5618128f6c6ab0d661a628f5c70d0ff547a631086c6a3cf16741f245e58bca1b1a8f2c1d70dc60d528f1c59d046947862a691df8dda1cca379c6f30e5947762b58228a1db02c42cb90eca3b712f436684e88c93093c32451d98d6a0c0a8ebc56304451ff637185ca8edf1ff43b750db8db6436a8eac76b0fc1474e05591bca36705548d951d18dda1fca8e7c39d07c9473612082470b52089a8e5c58d0b8d472639c8784a38f44ac38751c581720f9a8e1c6630951470620182512239464e2ca9192a37f092c058881d868e466406c42618cba055c13083048e431c8439347238e4620728dec07701c946ee06080e8a373014410051b781ce0f243a046718ce213a28dac155094d46ce1d684a6a36344042bf519b815607548cd51af876202528d6c0ab01cd46ae40285c0a353057c33184a6a34f0e0c1fa51a5821a05b28d1c38307f21aec23951a1838e13a28cfc1c5233b1b541a3519b8182039a8ccc7150ee9465e05f869ca32b1b5c1a350db8b1a436a88ec6d7068e4474274519381660f928c8c8010b81463e32b84a6900f1ddc403471f8e3e1dd28b7c4e922ab1f54402514f8b5e1a7289ec59d046d44c637787808ce319c43e8c7fd0fa144b689d90bb01b544663a4872ea21f013402781bca1ff067c3f050ed81b216fc38b8806a1d7006403c50dd870611ca859c0b301b542562d185ca904b16941214823820a17ac13448218022006c08e464986721922323c5210c8d207e01f90ec90370cec896435986b243aa122c1e5048920668bd90948a6f078429b4815867a4552409c1e522dd2046014910e805b00b486e480d8a3643fa405c32f2231200e015914e8baf0cd42eb47d7865e44f21b9c35906e51f361ac913081d7156c07547a38a3207aa1a4c32f069108d619a82348437078c10d421983c608621d5c35d07551de60e790b289d3135c274437b86b60dea1c0c35b070107c60f081f083df07840f74237866a08da1d3c35d074d0a9619982a4868b0cbc1a24343865e0d0a1b7c35906dd0dae1ac836a88430d7c210437d86b60df21bfc35b06fd10761af841c884b0d7c212441f86be107a1f2c4dd07c91ca63bc87288eef1de43bb47698ef21da23afc7790ebd1d463bc87508e2f1de438b419f8fae067a3b5c7d70f451c563eb87148e3f1f5c38f400f8ed6003a39cc76b0e711c363b5870c8e071dac38146f18f9a1bc23d6c7cd0f591c2e3e6870a9003200c40047a190061e823a6c8030e991d5e40887568ffb206c40c47c390361f0a3b1c81b0ec51f7e41087de8deb208437a47c190421f023cfc8210f3d1d8641087608eb320843ac47e38ffa202a3e4c7fd0f911efe3fe87be8f8f20343e347ab901a1eaa3cbc80d0f2d1d4e40687528e13203438447bb902a1eea3d4c8150f511f6e40987da8dcf204c37347b190261ec2353c8250d4d1f8641186a68fbf207c35344f58fbe13d23eec7dd09e91f6e3ed84f48e5f1f8c27a472d8fc213d20cfc72d033d1cae395819e8e531cbc0cf47258e52067a37ac725033d003e37a800e8de31bc400746eb8dd6003a373c6e7001d0bae19882ea85db0cc4176449b89b2126a1f4c4dd07d10f9e26e83e6874b0d741d243a986ba0ea21d1c35d0745108e1af84229af7114c6bd517d867245f208fc4df023d459e0f29166a2c30ce48b0517186ce45c289dc1d12275451e2ad9146a28707648a144358bd610d2328c3310ca144461ad9110a1b30cf486c50b5899e42d2121c33d0485092619e82488443079c110422583ce0892111c1e70445128626f84a0877b0d941de460983d218221fac4e307e90fce27183f287f3138c1fc42b586760ad215cc33b05710aee19d82ba885b0d9c216430586720c1217fc33905fd0bf619c82fc84070794101420583ca0812113c1e7044d098e0f4826284cf07a4133442f86ce10ba0ffc1e503fd11d6270847488e71384239447189c211c2159c33b05650ade19d82b6930f0ce44c3426b83d2) (ReplayFast.packedGroup 6 0x1914302421996be086468c8cb717ba09bc651421996be4aa410c82291ad20f3c1cb4229968e08641148beb19e22fcc3c287390e962f725f5cbeb043208a45af92a91a1e2d1c5ee8029078634fc69483e125be312404183a717ba1e745c0c73903d508a65ee8ccd0a3e0f3c6b44219968e2e0410c8d69045213b495e4229970208646b48b4716be30042a982291892156c69483c1164908a65ee802906720cf4114807b18e2034461b81eaa57b2d7c9548d0f009213ac66683c11a7e34a41f0807f25aa0dfa600c2191ad22e045ee8b47005207ac5af92a91a1e1cc439b87870f062fcc67883c11a7e34a41f0807f074d2fce5ee802906dd08665c08b47043234a403f8bf30e6e1c2c87e8d3e97e72f7428f874b805207aa10ccbeb17ba2e0428f8b4700524b0462481eb00fa1cc439b8735219a1c2c3fa8219013643f42bd857f0b2e0344365874b0bad2fae2ab855518924b046944bdd98022f745f585570aaa4af25f5cb5f17ba4aa45f592dd17e543261f090c9218a432a5eecbdd16be4aa46008beb180e14c496b92eb0792145c5f78bf307c22f5486585bd0dd21f942a552d797ba301c5af92a917d6300436181b90d62069c5ad803125ae2f925eecbdd25b24b9c975cbe5079e301a974cc55079e31da973d2d917ba2d7c9548c0117d62f941e18bf317de4b962aa92dca5c71c1c37d8062a5b714c42a552d9a5b21b0c358833d066e30045ad8c070a264b7c5e885570b8a2f542dc8a3b14b215ec12592db0ff14b8604e91eb21a54b7e8e48b5ea5bb144c29885b70a9647442bd52db8e164b0a96ccbdd16be4aa436181b90d62069c6008beb17ca2d6c96bc3c107f22fcc5f783e117aa24862e580e70b7a035449052d5a18a0e9a3a3c7470e162e425eec36916be3334600836f0efa1bb45ee52d3849e09444bc52d18bbe457a1acc66906b14b3e008811aa57b2f449608beea54b177c2875291a52207aa88cc55b2232451a93bc02b0f0a1df438186ed00ca0b1c8ab4ca3a596328a8e4c33906760cf411192a50441333666685190a2e2f92666ccf10a4a3002392c75d0e49326e4ff824b14051526376854884d70ce419d80f904d51bde1278da70dee175a546c251049e2a325eed2a917d614c45ea854b0b7a2fca5a9c04900c92cbe2838600964b4b2c5928be5190e4b3c13a827b19f632fc5d285270d1a3332592d2cb06760cdc5978bd919362f7468c8b2500562d4c60585d304f22f848e486650d222ff422b83710f021f8c94385f8a3930ce419b832496a72cbc9658bd919362f7419c833723922e3413b8b52a393149c9548beb1a322c94024802b180214c40da86bf08e633343458bfd08960dc43bd86e9070211845fc8cd18bbe458a64dc339066e09cc1368c0b16a749ec5f04b2f86720cdc9688c9b04ea09bc5a9852719a20c945974ccd86760cf43038503040a32be008801b02352cbe01b8caf1a322cbc8e483710872181c2ef8ccc99a300dc346868b195e3344225837123922cbc68cc20724e92d4e01b92a91a3235bc65d853124ee081c5a98049257a0dba962c68d0c0d326e96592a919564b14651803703d6149c39b87330f061bb41b892830c56181430185df0d16326c21f8c9ea5a300dc96592a904fa323465187a30e6e1ccc3c186ed06e217d4941527786760cdc93b52cf97ca4b3613e8c86a5970ce419d833d25930994131850300360812963c339067633ec6088c86a58b0ce419d8c8d18223462961c07d0135472601491c8a5830ce419e92bf8ada024c11452bd86760cdc3c2877d0e061bb4032854d059a18ac16e8cbaa57748442a652b9a3be152a95bc48916094ad6377878ca56711fc58952b1a21607aa957c33b066e0b62956c4dd0172067a955c7890dd54aa619d833d254f150c02e8204a54b140400c8204a54705fc34b529980fe4a62950c53106f54a7e2db857aa53b020c2ad83a8a53701fc04e52998e6e1c2c04e5297830e0f340c5529586720cec944c1050bd609aa2bcc7f50af130de612809a985f1d443534c1d86720cf49444bcd86720cf48eb4b5f96be2f3260bc51321e930462f08264972301f404e4b5f986e305c13d8275172230746178519023205fc5af802f03d63044612c7090e69304619c833d02c205fc5af809d00f601f403f8c11184a15b4114529386760cdc16e52918e6e1e0c1b7528f83023742946c68b0c054a2e2ef868b0c0d4a260448220a50f18ac16e52858a6201241c052838a62455a940c5d901e6108293fc03b24fb03ec08d4c3786720cec13292370bc22e441498c36a4ef49dc16d527b8d1a0c9293cc5df22e149de358833b0d7e0cdc16c863ea4eb0cec19e927380a207fa6d3c5971b4d49c618a87d6a4df0cc432687de903b1b540e78251103949b601b836b239347240f5526b83ce07941215269885611d2933c6df0b8917962f485e4a3cf02e48f35265815607540c640bd817602f40115199a3320d22931c6270575498636684af09d147ee0e883ff23f5497e0ec924f85ae493a323c7db0c8d49761fe8968a4b714941b847d18fa219d2927c6e12241474e240848715dd19c63258670a397040c07f81bc8d9f072c18a86cf05920d1258bc33902a606f2574c1550766129a49dd24f12752b9605580e49277472c8e9892392462c5c49f83ff15d1248e491840308022b92491c93b07fa))) (q (q (ReplayFast.packedGroup 6 0x137c4b7866509a612ac58f86c1037613840d481b109aa138c23084631a26460c20789a5132e1b3440c898b030e0c1c33788170fbe1674123897a931725bc36086af07a2350c2e1899e90331af435788190c8a4a544d1894d09be25bc05b866509a6060c4c58cd29347137c4d984771345262e15e85ef0d6e06c420789a523f20c444c6898b05a642b4180494d8d5e1af4975863d177e2064474d0f91aa102de474896f0d821abc27189ab177e02dc2688d430b86267c9368cf5079a0efc69689a7022225324d3c1bb03520f8468989a7136e1004472839101c5269e23b9294933f138c4d2899707fa269a05bc8e91a8626ec271899f0d821abc1fe85c3137902d605a80b70dcd26ae94a84df21f2354496f89b5081e26aa96fd2ed12dd206694a84e109be206497348e992de4b7c47492ed89a2046296fd2df177d4bae6b992950d5e1af431e845525cf26a423e89a4a5bf25bc1e583d119ea2e1447484d10d2249b46698165129d23a64b78d4307a206ec0d484e3133e26ec1ff80e711d14b761168c74a5b3138426f90e4a5af010c08d52c781f2046a960c35505b94af62f0860692df357c26f897112de12b44b552b188c2344a8f1c0b923c54a5691989af1a854a2e2928c04935f13842718999135a0ff44d752838f761df2493c4e109c62b341ff8926a4f71b0435785c4a4db11742238d7324b744046a8523f8e121bf28aac6d3080644ec8aa85c0960f138426f84e3160a2c1c1fe8ad8a4671b0435785caa32346443b951f983a61b5c32584af062a49c43b7866ea18f009406890c3a56201a25b9cb850a2e2dcc86190c706e21e1439c81eb16b9430e21c90f916f52dce5ac8b7316b22e1422991f90c5600d428b83710efa1bb486151f996b247e45b690b10bc22dac13d8b5ca3f32d6429386050bc209dc5b550f989c2137c87c51018bbe459287cc0fb085d43961b3843496e72e2c1498b5c96c32dcc8c18b60a18f00dc5ae50c38a2e1384271928316e6460c85f8b609afb145c93649e7895e279a6b7c66302be0c0a5d9c5550a3a2eca6b4c1e50415355e36f86449a7f0dac694d2090a95346631a854c9a1f035404d459b83de07c42cd861124651d8e3b182ea99e343e494f4ccd8c5e122a65dc513189232de8ef81ea813f034c04f4ca780fe026a651c2ef04d1327e03f8555074d32462ab9150991b0aa41014c838cb21a5261ec533247d301e298854c97fb0aa41334bf98122024c1814bc7871e014c1cd4bb780fe155486183a6973700bc0148d7c971b123c1d44b69806e496a5abc339066e49ea193cb5b101a0c9c643827b17490c9e5c68b5b101a0c9c5b4827b16ad116637a876c864f2e845db8b9b08b2117464f832719552ede5d0827b08962edc13e8327178d108e079842297df149401b81ea97431494936432786720cdc0c2868f064d108e2ec8422971b2d6c4068b8d190609ec5d04be18d162f762938606971b2d6c4068b8c97b304ec0324bd18a4a00dc1b74b8d84ea0a345cd4b818a4e4a2a5adc80d17b22e045ad8b8d04ee2f825adc80d17ca2d6c5c08be117b20cec19b8bd117ba09641848a9e97bb2f945e8833914912f4601f843908962f725c0c80d17b22f945f78bf901e617645ad8bfd06720cdc60e832506462f440bf8185171a30f45c08c06987b00d45fe86b90d6215c428e869306e21e0c6464c0b82fe04625f7cb5b17de2d6c5fe8c3d191a09fc6054c8d8ff20ce419b8c1d064a2f44332868d180e147463bc5570afd30f601a8339066e1e0c13f8c0b064a1a341b98c0697fb10e45fc8339066e30f45fe8185064e1a3c605845d171a317e07d8dd0987b11645f7cb8d164b00fc5924bdd97f22ff407d90e4978313e45974b2582fe42f2406c80d164a2d6a5c0c3d107922ff45f780830ab6124421190c707512c9694a833906760cdc91b82650bc22c941928bf917ca2e3422386b906721b1435883370646061485a8bfd0d260f245f7849114d12c966058b8d05222f82406c257101a149429192c6901b20345a38b2517020a4c5af8d6e97670dc4874857a97034a545d98b5f178e11149364b5f86720cec6084b4786720cec91b4b2586720cec91b880d252a0ce419d8b4717662c942228c11178d2c9601b8b24969b1ce43d14b47901a00dc94a833906760a4c13285e11aae111c592d1f90f45203612b8339067648dc963826b85262e92114c557101908661148b5f17022f7410c8519191a09ac01481eb0e621cdc39986e90e021bb4648426b98be08a45ee82190a322d7c5a38033005e09ac59292cb079e2da2135c22916be0cec19e8ca7169a2f04028826b0a0608125a3c21918be30f46468bdd0a3207ac39887370e661e1c38587830dda0dbc5f98c5518ee0f3c1e08b65168e4b0a646c22916be4aa46464c918a6201242a5806308020dfa61ecb5f045232448e48c3c99234b2c5af4c5f84522d7c64892c118be32dc2ab8ca2996f08641148b5f25524b746464ca3a59630f2648c22916be4aa46488c8da596323264ad1010af53246114821916be317c96e85552596324262fcb5f04522e069658c948ff715ec5c087fa989314c4600c5b70a952fce2988bea968f01f45af92a901aa316c5a38c5e97d716f42a54b478ab60f841d3422997ba2d7c954826f04fa0e645af86b106761afc19e80511a32081465d84f70a06) (ReplayFast.packedGroup 6 0x309c8c18d028e87138427185330a6230848c18cdc8e13137c57c46fd89222bdc23e8aec8bab13842718c39230634721bfc1391ace43e46a68d270baa33bc21d837e8bab025c1b483d48b33138427185330a62139e61691831a1904e609c8416899300c404e84938e1a483222cc5630b21105e04b83d48273440404b84e109c60f641f181391a9a34f41bf841708b20e44686846107c22b6a22ccd3d012e06ec27081a909be038c5a280d3126a103c49844179a7a025c0dd84e10352121423b84171a1a0e440718b4501a6238a20bc4e109c60f844cc437f9a7a01fc1ae84e109c6116420b837f1a19105e69e8097037613840d484df09c6460c1c88c2d01c62d140f08047124e0094069806312521be420b86e688b334f404b81bb09c206a457784611a1a0e440718493168904e68808097037606a427184231a72139409c8ad107c234241c880e309262d0209ccd3900fe025c0dd84e10352138c22c83e11a12460c1c88c2b01c62d04023802501a6018c09c86fd096a1c2404c4459835206c426f84e315be12d425989e115ce1a340c64423886e108a09cc4df027212ec49a44238922137c57b84e115da11fc4d143e3812e06ec27081a91a46349c690843709ca2bbc2308d030722038c2498b3a827306a40d884df11de24d40c684b90d1a24e205bc491084502d615490ac813f350c1f180b519ea13248808d51035206c426f809f1abe116421b84e5177e2bdc2488d2d02320f0c0c6409f816e132405a8cf52202354427084e3079a2e141df8d2d027204640b083e91a26460c1c88c331696011c01280d325c6027a1f4c46107c20fa224cc49909c22b54579449989c2108624491d282732e141f18cd3099244046a880b709c206a40d88bbf030e059421e813887d313842718adb090a2b321f1c3e31abe0fa45a58459177e02dc264811902fe2e148808d51037606a421b842108fe350c071849381a624aa210c4c92202354421b84e108410fa605a8cf5099244046a884e10722344c6a1843708c20fa222cc4c9016a33d48808d51016e1384221813b16960e4468984610843350c1f4c4e515dd0f8e05a8cf5099244046a880b709c2137c271868f09a6060c1df8bbf1a8634b421e813b16960e44689837f88c20f8456640b5899244046a8843925161d0c05a413993ca11fc4f44137809614e41bf40b586e21e14386877b06d213248808d5106be02dc58f84e109aa137c271813715ee2bbc56888c1024a105c20a8461016a0f8c5df81391376140429687db073e166469683e9077a1e9403d808b0e522e140a3809c87c704dc27084c92202354457784610f0a1c34264811909c6138468991831866137c57b91011aa21b040dd83e31abe124469689ab1896092496e8a9287c705840c089bd131504de3c2870d0ef61ec426491011aa202dc58f86af09c2135435e84df09c611fc2448acd11762bb4579864508b22bd42578d5f09a612640b089bd1a5a04dc5df88e9129a32942ec8420826f192c366847f039a1ec41af80f1026e108405a85d50e521f6435383e324c1116615e80b708fe13842448af309be2bb445d84e3159a07343d884c9220235441af8b1f09aa253421080b50bb232944748bbf026e042c4f28afb060e1a3c1908d5f1572124c273845906892bee0d481b109a2062a474c4c909c223a24a6c4c92202354427080f101e62efc65288e9a15a0b5451244c9899233d44a683cd1abe23a46b986c10d6e1abc2718d43079e35b434985c30cd22c0456b83fd1605253647480b70d5e1af431e894d09022b5623f8afe929b35cc2648cf511d2253435e86af0c7a2b5469686b709c20efc1e08d5f1a8635b434984e50cd22c3a56ac3911a2602dc27084e31a860f8456a8481159925365c284c919ea23a46b986b703761abc0d48b4b129a34b46a180e3077e0f040698d5f1ada1a4c334892e929b25345a58b85099233d447481bb0352350c07180d316122bec6af86c10d5e24ac1fe83cb0b8624b2602c4e109be10bc8b2801b0a0644ca57dc4ab092235446af8b85035206c487c8bbf0312059c476494d91d22d2c5c281bb0352138c6a180e301a6247a474cd7311d211545df48e99ae643e421d8d50899335cc47484c90e8700dc60244c99ae6253426444998932053469689ab078a0f1c6258d6d0e862e124dec9ab078e312c5c88b84899326f45df8d730a420dc43c087c90be62bec6af90e124b61322870c489016d2bee6b981190306334c1478c04937b2efc6b98afb0ba226f429083710f021f8c3c2870d0bf243846af91f91ada19ac669926d830604628fccbbf1abe47e492dc161023147e61e883c513172e146a18d2d00fe262c04c50e189be138c24884b70cd234b46b683c90ac20ef45c2807b01392bee6b984e109be2bea4decd7309c2137c4de8afb95f63542584c0b70d5e138435e84df0c7a43849598b08a1c3138426f8481256d2bee1b38435194a43e457d49bd9ae614841b8877b0f6217444de841c98eb014c8994afb84fe2efa4f7d0e1075123a622e844511d22efa4dec4df15ee1abc35e863d08fa2be24ddc4e109c62f1c95849b589be27bc57d84b1160126ae26f84e3134f024c2b683bc933f03e44cbc5e104d1262e06a8c7492df1a3c269494d8526301240cc66509a5118e00c80ac816f253492d80b7252a268c325894d0bde)) (q (ReplayFast.packedGroup 6 0x15dc2f8836a9347138426f85d10ba62ed48728b9c93332f1c1c9498b8f9a4824600496f96e60f2c5b844139a6212446aa40078b961642001c0031356001c20983c1131625bc5e9498b80622fa24b7cbf70782027c5f492210f0a1c3496180d517ad249e8808bb48827001c5c78413000e000c04f86c10d5e249c5ff90f922d2170c5fb85b709ca2bf24a6c4b7097a2bda493c9ab17a6155c28983bf17d200c41b7877f0fea4a7c5fb4709a412455a2fcc6690bf1104e0038c088273007c08e40078006027c09c8413000e2f14493870921f23552493c4e109c614cc29884788e13137c27181df0a32249c3848553077a24c600f80130235249e01785190e6207aa384c35f219a1f6c8a885d90ba20b84654899f1aed001e00387091731206602388108e13104c09c8007013e1b0435785c50e1243e4635470983be14642ab84e109c6206462e9183182a14cc38448198aae14c4384cc6706be138426f85b719e229dc20a8a7c8b37063408a4413800626ac0038c3a827300bc04f851908261e141b781388827137c00184e30ac20ef400f807b0026001c017870d013a058408a8b988273000c1e0800718b1018e95c81ea800f00bc04f85190006137c27180990e6e1c2c3c180070ac20f041de836f00f6343c6724007813e026439a87f50a32000c4d58007172a018c5e2400793561b0435785c5013e026439a87f50e6e1c2c0178519000e04e46268819258504e626f85b921ea15f45408a7d0aae12bc62340638aae43d2003c6c10d5e171404f90f9077e026439b8783005e14640034003813e04e40318003005e104c2cd80990e6e1c2c3848d3100fe026c40cc0d51a8d1c2604f8519005e026439986ed0b72156445d854a8b3704e40318003082600bc04f851918c231ec04c85598aaa01fc40c4413879600bc04f851921f2026439b87832466001e1b7800719d50dfe07c8114813300bc3d14009a3c207aa001c13900c60dfc0188003246643e41e58ceb013e001e62c8097037606a467280e70b7a03542cd4003813e1b0435785c5004a00c487c85590006348c6758b41072234248648d388007026428980310012000c00384e119c231643a185550b7243d43f887870fb60ea420a841315e1026604c8c610b72249a04cc1a90376025c0738513004a000427085550e12319c59f85b9072243d4683853108c202645854709804a43242db859b01aa2cac1c88c5c8b37138426f87088ab334c467c8b510ab2351a1bfc59b181204e403183cb06fe2fa45eb809f0a2a43e45fd8bf1088a01fc1b8893117ed24de1f0813686ff2f5c09c859b1812027c4a6893706fe34d249bc937129b0f2c5f4493780fe027c28b837f1a960dbc498c0d5241d0dfe28b849306fd166e031859b17e1249e6308097037613840d484df1a42039c06a87088b3715c487c859a924315243be48ef8a26352c2ea88e9a1e618b61f087f10f0e327a2cdc09f0a261b043578bf70b8643cc316859b0fe21fe43c38783193e0dbc1f08be911c70e445f6481989be1cdc39a870b0fea02742bf81611031230601d916b02351c264968937081e24ca316c07f0a2643cc8f590fc8b37144c2708b3b16822cfc03f85550b6e43cc3f887f90f0e1c2c64f83a9194e0ffc57e840f1615156687c8d5509c2138c1c88d1707d20f84230899888f3345c8c18c348837060c26f896e87c7158c113437f89be1a2c2698161013a01fc5f841ef8a6614c4071cbcf23062fb2031cbad00c62ec41f08bb1012e027c36081bb0d5e06a42718921173102663f887f30dd21bb41c0847d0a8d018e5d68139013e2eac03180991752038c1e58bc481c7138c270918317260e445918047004a30145da81e100fe0d7437e85130aaa038c3f28c011761038e373841b0fb5026609c8bad00c6138c2708bab23062e4c0f0807f06ba027c37e851700620dbc3c18099178a155439685cf22ca2ed420980e2813300c428b836f0efa1bb43c2870d09c6138437e84df0a9a152c0f784d302c202645d8840308022b6c23c8ad083df145c018836f0efa1bb437e854d0d1618bc5e540e3975a027c0188bb30b722e62031cbab035206c404b81ef030e038c5d4809f00c62c8c029837f22662f2c27b85030d1e181a031c0310a2e138c2708bab23062e4c0f0807f06ba1bf458d84d5008e018c1b78bcb0ef61df488090c10f0e1b9c3768bb503e20ea409380f30a9a152c93b85590da2166a0f7cbab03de2ea4071c3911646025c04f86c103761abc0d484df07962ec40718bc50b86034c2db893683df027c03f851700620dbc3bd8787075215540f78bc486ff01fc018809f0a2e0dbc3bd8787074a1df437686fd0d5e1af426f85ef0c5e18f42a38b1307fa2ec20f7c09f0d5e1af426f84d30d162f2c31e862f08a22be2031c515008e009403f836f0ef61e143be90c10f0e1c0c37681f103de0ea41d280630a9a152c30880b90b2e1564069862d23aa0f9a09cc097035206c409c837f177606241f14417882e2e7237ec4e109c614cc2988b9323062eaa20bc27d171d0f8e5e5809f0d5e1af431e862f089a1c2457f84b113d90dfe09c837f082e0f8c37e90f90d5e1af426f863d1182124421b8af89183356c2268aff09ca34e237ec37f0272105c1f190f909c2137c4608d5b086e1bf2460c62f013d0f8e87c83e29177138427185330a62) (ReplayFast.packedGroup 6 0x43e43a4800303de06dc2e7807d09e630840038c35131630a2279c3cd086e30b224cccdd1a1a0f341df83cb03de340c68b855903d507ee27084e312dd06de2798d0709e606dc6628c2309322fb40fd828d06b107ee13a828110de02d41a041b789e631742de86af0d82172c6118499036e140426f8bed0b36000c1ac81ef21f2106c56a87491a1a340c2488a2f03f6081c856834104de21ba2cdc4f318462fb402881b70a061b140dd827b050e21bc1a082a9040e166613282ef048913ce27184e123062f3c27184e123060e4461084f306b2114c28b803506e21df43768c2900fa13d460a44f389c613848c18c290722308424c81b70a02042487c8003000e1d240f78bcf186a10e456a80370b6e2ecc61344998d5e138435e84e30baa13cc8c183910c7a30843178451093226a2279cbed0baa0a4c61181b70a060d6413e828910de0d041548608836f31d45f681b710de166c1a08c75184613cc140800306b2331488381ee836f31d40db834104de2fb20dbcc751846081c8dc8bed04f601f436081bb17da146462e869d1a0e03ac4d584f51a2e340c3f487f521e501f629685330a6201f42e78c750b32000c1ac81ef036e191c437827518163312323c52d0a6614c403e85cf18ea16642cd8af30681166e63a8ace8b3314cc298807d0b9e14b461181b709e709ec143886f137a0d0203ec5310a6601f44378ae10a5a14cc29884f3184644cc00d807d10de000c1ac81ef036e09d42cd44f380be138427184f1a3060e6203ec5990a6214cc35786bd00fa0d04322813f0c6a26a203ec5990a6214cc35786bd15ea04ec03e85d50c7a18bc4d4407d95ea178403e828d036d01f6299853125b21d2457a80f10276009c27884f30a5a13842718803230644cc3238743183e011400d86f903de1b9c134807d05de304a401c6c10376308c66282a904ce099400d82ef0d3a08123a1c5330a624b643a480f10276009c2cc84f109e614b427084e3230644cc3238c1f008a006c37c87030dce09a43c282ef1006304c3a18083078622ea57ac5310a66000c1ac81ef01f21cba437c4e109c621ba579c5310a66000c1ac81ef036e09bc1408c8f220e3312570c27b036d2b3e61189bd840e0144646496f998a460c60f45998a6214cc4b785d5220216643a484390e8525be2988533087611544b787488b3314c429991010e9210f421b80030b320f340f7496fa1f20d62437cc8f230630623a4c4e109c630ac8c18d088c8f44cc02280648b9f13842718b3723062ca22cdc4e109c6460c8828c1e868313842718cb52306306a075c0eb000e17541a0859b0ba90d0627084e323060d045f6459b979e09f460c434184fa323a0f7c4e109c62d82075c003013e138427183410a6614c45b0809f068214cc00385310baa03ac1ac80f903de441435b81b1060648dc154859a83df027c29985310baa158c0f78089044e0bbc2cd434186b203e4003800306821cbc5c5434186b203e436081bb06820aa430492370a06173c177869d259e08122e7c359055248dc07c80030d6e06a40d8830303de25bc5b98b71031a46220f7c2a90c12141c0f792508b370a3c60f434181d60d041ac80f90c8e027c001859b0b9e1d22323c35900062dcc96b8b708b9f03e496c86b7036200fc1e4811502fe0c0c13485cf079e0a3c667835f0a32077c6638cc30ab600dc323474996c61cbe01f811a8b370d6407c8003035206c42b19251044608944b782ef0026166a075c359000e000c04f86c103762d7460781b701d6158c928824703df022411382ef007e03e40f486af03520aa430483550a16008c0fa82d8836f138427181ee81d70f245f88bd30ab6078c28a92d917f617441af80f90e5e1d248828bd307922fc435b81b1060648dc1548bcf17ae078c11680ea800f0d64001809f21f2001c5fd8b5d07920f3c1e88bf117d22ffc28b843f06d61dec3d880b717b6267c2f090ad036e21bc35b81a903624944181868d02fe42c41ab832c93470224112486fa15a0aa41a0c6c10376091a0dbc359215a17844cf81e900062d7401f86c10d6e06dc35781a903621af45ef82b9124e2f8c1a983030ac602241128bd703fa484c1a0886e924f149c962400786b2027c0038423079e0f44677803721f235342cc851908720dc43be86ed18de13d469e4423800625bc5bf40078006108c37e8359013e14640db86af09c206a435e84e307260e6c1b19183178e014c282852d13460aec0038927137a00dc1aa82dd0c56482a4deccc304ea322a003c5010a4e1b04357868d000d268e01f86b7036203e44cf80230112440c1814927924e09bc1408c84924f32c413a8c8088470d6487c800307820f3c5ba842316f51cb656784b915c11bf65b98b7086b3000c04f8b590dfa2e3c28c8359178a0f3c5d4803706de1df4376872d17611f7615482648e5b2e6427ac51917d50d6604f8b8f0a32000c5ac89bd124e2f2c27a8bad07860f1c5d48bbb006e0d6227acb8f03be249c04f851900062d645d889bd0dfa2f2c4d1835d09ea1fd43ee86ed0b6e151c2bb872d0cd22ea41e68bba95ab137c271808b077926f62aa8557175a26ac5ca4927937a249a53ec4e5081526f62b88b8f00062d6404f86c10d5e137c4de8ba9079a2eec1e18bad0922170c5d889ed8b6e139458849bd8a3226ee01b92908e5b13d439687f50f06)))) (q (q (ReplayFast.packedGroup 6 0x94446d4bd3863a09a25e7ca03049a27fa5e2c6c30d8205fc2e64bbf920609445284bb3836603825d8c0c10b612eb60ec91209753296c5cec25112112e6e27c84f7224e46ec2d84b9994e217cc53740ad803e02b247ec8fd049e093447f48fd946a094447e4b9584a2242a5c9c10f138d2826505895508fe28225c2c48514d92de647a825114052dd605f824096e70c545084a3b849628ea5b1c5bd1e1d2d8611d85b0949f2d8418a8309149d2d86523831114b92d6605f81d501d12a2e2fb85f515152d4607e8266969b16f45944b4b81aa241a5a0cd2906dd23be07d88ee967f18ac3014b3b8a66152a59bc1d501c12cae2dc8b2994da2a042428972963f023c1124b1b8476088a586c35d223107f60f481fc9037093c876450b8a16206a4dec62113792c2628f90f2960f00bc65d45f98a3617e2581c51318012c06018836e8ce312bc33846f78b2e1bda57fc1cf237d2bee25f8ea4902749d440946c5a2f61b12304c1d10c112be601781ea95eb00c41b84af38a263122578c51321e52bb619a92ac95d309449214ae383a24702570c6e322412b7601487a295b300dc5cd4ad58c4249a2569c4cd15d12b3e0e391da959b13348d94a2f89be42d2515c1a1035a039a511c5310a663cfa4f9c32513db0cb40a9830493bb145c3e649bd8a1a142c85b8023071611ca4dcc3b1018a0fd24d8c629246926be30882a68f430224042869c87cf13a43d083e693531b6432249a1879e03924c5c155094925be35d86b50bda167a4aec1ab034606224adc565077923be266843291d31b0c35d84e1026211cc45dc057037921be08d81889017202c13d82932005202e74f827d1cb5200e401900b05263972401c27d04f63aa23edc4e3018206f23dac1e506c6150c32a47498f8e1ed23a1c4d709b62c3237cc6f90222042c4c646f99296043c4ea46c5936226e44d8847b16190a5e12c82968c8f3a647858293210518c62d3850e8c13093c0588403217644ea2eac6d71015173e05984010b2a0f9a2cdc089044d166635686b50d2513ce36c863c89e3075c1a944918b2a4552209c43d08aa114c2788cfe87d327741fe89f283ff07441ff926083df094448241bb852609fc5ed40eb83fe13cc88080e30d821abc27181ef03762dec6a68003077e0f2c0758d231aaa170c69c83e10b6e2b4a0ddc1ef01c607fc279846103760424001800716fe49ec1df8b7516f20fa44d741bb81c613cc23084e109c60d6407581bb07962b34577927b15e20ff46a385b918cd06ee1ac80eb09e607bc1b4841303762ffa209c4e1168a04ec4d041ef81c607fc0f7843708c212ac27081a90362104c4f281890212000c57784e516f1104e21b846109c216642588aee83df12ac0ff9101035206c45bd800302ce0424075818903de34e20ffc4f32202038c1e683c30d821abc27084e3079e170c0ff8d3d1a9a349c6b185b707c2118456e41ff8d821abc2e184e30b36104c2488d2303fe34e2248c4e108c210dc2488af10b6e34822cdc5990d821abc2e184df1aaa27b469c459989c2137c230843715d915660bf921c8aa700ec08d44f381c60de41c944f1a20233aa24cc5e10c0110d65118a2707fa28a220ac41517b60a34642441584f609dc5f1441195a62bf41ff892c8683060408c41ff89ca16dc1f08ae283df13944f441bb8d8a06ec149828d050e09ec0f78c3919b232f46568051040e0aa464685030b3107be13d8287051a07fc6108cc31966322c10385e103dd07fe07580e3220207fc1e683bf07961044230834083ff14ac88080e304f60a3407586c10d5e07fc2f08607068211846678d4d1a721a3427285c31aaa16dc57e434189c2299a0f7c6c1037601440f741ff821213840d481b11942327423081ff19260f0c0c48b6b02ce27c42728c9883ff138426f84e309222b641f08c9883df0aa40ff826505de1a72075c0eb03de4404229843d19d507be1a080eb03de0a4c67f41ef868203ac08484e109be11748b98367086a07ba1a0c0eb06822fa422e8c0e86830d048808bfa868303ac2238be881d7038c07583cb079a0efc1a08455087a10448808d35171623bc6bb44118a322dec6918d3911d235521a0c43d17f611548808c0e83f7303c0f7c27b195906de3c7873681d703ac880844f08aa359a075c44f087a3532071c0eb09c2138c07140eb836e173c03e86af0d7a07ec0f785d509321054149841101d60d0431f82130c6228aa24cc0290a3243bc23ccb4d0fdd105627084e308f107be0f781fb89c2138c62e9183182907be0f781b70822001c27084e309e21b0435785c5041a30d42dc8a2883df06dc2e78287068213cc3a4835f0a32077c03e84e109be138c09d827b10de0a342f081fb2306305410690c712ba25644af895b03de11f420a854d0fca1f6c2a9839f093107ee0fd81b70b9e00a428c8c2318ba200c15490c70a0209940f78ad505c20bbc6818c430f4644dc8a344f389e644042ea44f389c2137c1b3843504fa21ba24ccad5184d104600181ef06b214640db85cf00fa138427190f90e9213cc8c18559082233740038d171316341a208c00303de0d6487c874909c6138428c84f323060d7c0db85cf0052077c03e8369079e0f0c24c8d171a0649ec2488d070aaa2c1c6008411242115662ea8441088a34341e68cdc89e70d6487c874909e610ec2ea44f386b2) (q (ReplayFast.packedGroup 6 0x68c68350e782420aea6c6c0c124992b3e2b38222931b120c4c64a7983ce07940f4923c91130d8c1b0839283df222465e90e7159e07bc6b98cbd1b1a29e2567c889197a2b3c873c07721c3171c79fc0e5079e0e6a567c1ef1ae632f46c68acf090a3cfa863c76b0ee922264448b28868b07141898344a1870f3c2e350bb8a06141c2d850b586461a6279fca51146e092c4814f1989a216342cc49c386260c244e14b1f85fe2c7c1804d9982b608926bbc1b301d1341e0d980e684bb1ad435d825d1aee0aea65aca79147a1224567cacf11b528f651e8a5a98f728cc1848a349833017c0a04bbf83420d52444c1ef111231ec60c4889911231ec5df925f12a92efe5df897098f707bc63d8d07090a2b2263dcc7b1112497c5058c7b1112497c65a4d7783560c126a3c38308d9345e2ae859098f735dc68b8c7a983707940f482b4970b01dc10949c1849a2702564ca37049a2942318c5ab0c6122260f78c1b111212146a14889946e093c4814883890a2a020f7c5a503de25cc0f785a51709212618c89c483df366465e85a90b5a118c35686bb1092295c44481ef017e01dc44189710c7a177c535847b1e3229d2441c84912e22b24424cd4711061b4c6cc85a90b5a118c35686bb1e7e21244b381d3216a1dd431e87d50bf613a44b584b912ed42d635686bb185a18f415e85fb24e225da79fc5af24b9351e4418bbf9a8e25d2441c88308fe121453348839a2e366465e85a90b5a118c35d8883090a2efc05f8b750a1e1ab435d80770c7a177c78cc471034603a2753c36706c611b2752c077041936be0f483670bd6143a6ccccbd1ae6363616b8c2c9ae735cc4ba8d779a2e2a0a6b9c62b1a8e31ee63d8a6a9a8f31ec68b896a9093211c424850e911f2234447850e9113221c444850e9a5b1224423488386ce0d8c444846d08fe220a5bac1e703ca2dd25c9cb9312d604444a24c9ba16e11ca63dc487090625c2635c5df0c0930ce63d8a0e947b24241258a3c94f329e4482415582aa10ca5f5c0cd03792e6e2398d2d08d91c8e04682248c9712a40d5847482db192c0a3866f0e4605b2267c4cf23692b3e4b0824b12cd29e652b8a39849628e24c3c01f003603324b4c58b0b8d259664d88f48fa304cc15d446388c6171c2c5846397d625cc6198a7908c635cc5f58c330a4e351c4ba86d111b6093c4b085af1ada25a44b184010c2225a426e857112e21f442c789768fa31ab42c985f30fa225142c48987060e31ac4b247d1897a2b3c18c87d094f3163c356846303b20d54619852709f62e6c53c4d7397d625524f5c10b021e27aa5c9c10b172531ae326926f18d52fae619852708c62fac6a38d7315932a0c2438ac89ae735cc5f54bc588062f126b9c4631866149c6a38d1697d730cc29386ad0d7618f45f54d6d85a2357e0f9820a9aa30b4c31f4beb941e12245054bc587fa2402564c48914d529e627c84f7159216c40608a7895931ab423181d906aa30cc29384fb017e29e65f586ad03b20d545648bc514b3202c2de8803900629646a88f189017202c7888a791c592e6e35681d906aa13fc27e86c30d822e6c564806d00e6037405180ab025e008c8fb832a9aab014c1fa4d5184fe0a4c76b4d478d5a1aec16b863e9a8724141278a38975307548d64463975230cc29386ad0d7625cc31e8462975330cc29386ad0d762ea46a1863d141d350e5d48c7b98f6282a696c12d086521be00f815110dd2ea661985270d5a1aec6968d4303de18f45eb84891751350e5eb86ad0d76295c244863d175134b603b8d2c8df7048c4d746eb8df61baa698c4a7094205648af4a59900638ba51dc20d03e60b7410948fd91fa241c51d8a589a5b30cc294839a9a53259c4b0824d12e5348607a8134978b00fc5e24d17890a344e2448a6e9a1f00a48614d09820206f2683ca571a07093451c4cf582be055c2194c2980522b74024910c94cb30a45324cf18d6a1ab418f8698986730cc5948cf10b7616e4288837513764192678c51106ea26ec83385bd20dd15e62bc873499cb06142cc4cd388421e3a621c1011885331e0e283170fad32f65058955196b12145034bcf979e2832659c3fd141532c601792c3195330940f54ca5a01209ec7534c9982160502640cc811b19324e87383a8991b00cc0f54c8184f636ba63dc483140d31ae40b866c82df12f4567912902dd319e47a8401140927fe4ff8a0c96f32de45064c61a30644bc1204c5d8952134a62ccecf04fe389a5d8d0af206216e48174ac989f213dc8a18bb101cd2b0641182ba932b26545648485158131360af8304989701741004bdf83e60b72563c0c317bd2ade55b83ff158d0bd60d682f5048131260af81550655310e17882689877421c2dc9088987316e48334c35986a16f42dd8ea6986b3a742dc8e9a98672d8c5944b85970a2a02616c6ad0d761912231c463150d30ae5438a6d09062a02231c48714d90046008846298530ffc5404c279e2209cc7694c23859a0b2c4b34c218592280a60fc97108fa25b253cc27f1da51e3e4ba8a8308fe29e239fc73f0f1e44424ffc8f5049e27fa5b1cb630b76307a5b1cb631e2d307e2dc8f0c9837236c12789609833259c1268960982b1ba41c04c138912295a600c0271b310bd617a808f23992fc61268a3697d71b0c360826704ca0bc407e81bc97bf02241204bd792ce) (ReplayFast.packedGroup 6 0x1144317836b2506122a1d2c4dd09b248ca022c02d008a14445a483a51aba115c5e480d718e50e96288802b181a353c27d83a522e22ef422e84fc874b137426c849d1a561f343bd87871ae20e946b5807f07a22e0a022c045005913f626c84d715ed0df626c84d716a901166018bd10ef61ba426e84db05262ef427e804500a60df468844fd8a2200dc6068d4f00762f443c087c90ef61e1c26c84d709fa357422b84c318ff058485e44fd89fe13f427d84dd09b200ec07d91710046127403d83a51a55303622283712262107626c84db0ba210725e4c4dd09ae101c3bf836a8e93035462b44c189b2136c2e8844109821d2420e44c189b2135c33484410981022e0458022971316ec62b43b389b2136c22285d107660dca5aac66909810ece898841c8437136c26b813b087a123463f87b10f7100b610d8cfd07662f2426e84d91a362d5460687a70f5e1e1c3868d751712034c01692331a6500b61df802d1ac935d61e78d751ae20f0c6994d7189ba13642aa83a29a3735c460687a70dd2086c67e92350722346a91ac4dd09b64a82606cc0d1ae148ce03f83a49ab3059c2614c7f89b2136c078841e953b1e1c3e243b39ae2086c67e83b31a662a743d38c0d89ba135c20285bd18fd2a7626e84d90f0e0e8c1d2855500fe35d41e78b888767086c67e83bf0765109607d80228767359410d8cfd00860d8426e84db09ae10941da83b3075a22cc5688adb216e10dc6ac84270bb30d841ba8a9c884b10946ba84d909ae35c42db85c71621109610d83c119f9086e48b8c0c829317642124081a19a020410d81490dcd48ae36e835097a715541d445e597a607bc2f24acf959e4afc3a04d8d83b23632910c5fb0bfa18c2909c33b0c3e1b1a908c5a52375425e84b8204a41f189423942f785ee48ea906c5e504c9178e2f385e30d8d4636371918c8eff1eac3bf520b8bba176c363513d8cb20c1205cc0b92279480e30d86190a1d160e36f85830c3217ec31f51f98b2a10042df5199839e46628fbc61d23b70e0c86e81b307f1437e65390df193d46668cc80da951b09441a446538cae194c35984f30bfa2e6c1c4865494431b643494a158bf613ca034c61d08e5019e034800100cd23de47b8a1511f6092c510490d951a2432509c561077923e629f86c691ef23e4128824d11ed23e6509824f11f147569358023018e014412351d3877a0f62124c1e5049147360e78346984b30945c84c2f89ba0cd42ce8c2f046d2cbe2938b2f0b2147162ef842ca383240c528825114d93ef6528830914912b0627b85010b211d6e200881c854f3ef47d084471c9906562af8590832706540c9875a83331dc43b6875d0ec206641534133826626c48718c4b158146fe84e8f8c81d703ac04f51bb8dbe172a8d6c16702d6390278bc3632359275e25d84ad13ad27de25d84ad13ed2c0628b8b0096c3159c5b04c5f8a4a3c5a37dc18118bd0b1e16386faa36716748e24b1b8ace2c6a669c51f15f1133e32b84ce9897150c6254ad5825a2b52569c65f15a5307e18f92488f1f1e3c6698c1ea35b14ec28750e9a1d20daa8d2c6330c6a3f228c8c96b14d611fc5334dcb9b9611442298e5092db11dc242896c9b5f36bc8714abb957a27542588abaa313121442b471f8e3e0d0a882c0512209461e26087c70efd45be02592aa996732cc5064d998da645bc2df4b618a7a2d82167ca0312aa0b3c5074cb399662812526ca4d14ad201e8ce88071b3145ee21e844f21153a8622a844d08763a828bac9c70616292252fca6d14d60ff452f4871908a21c423f8872a2e70f3434951698a32424278bc51d0a2e3c5a886c5190a3e149483751058a7a080287ec46b0951372e7d284551c851b163628dca9d4f08ec87e43eb87d6448a6e5c8c7118611f445e4d89887211446e5491d8bd62472609c0331b111da63b48ea6932b1b548c8919e931b2654609898c9d4f3a9c8824fcd83a6072c42a43498daa0d224c6c98d1321366636a85be949b29344e44acb900e4672526c30b149910862108c1e958b45f46cc91608ed33a9c0e581c512a11d7e07d85ec8eb71d6c4d743318662184416182590d4e1d7c3b48abf935e06660cc82ea83e3012c0f84763897e46923adc7630eb52a768ba850e93b70c3c18889da8e371c6c3f74a9984260abc1064a958b7a16ec8484a91851a3a7a547c24f15252a365468abf04962a524bfd02f0c5e40ca499ce631f9a09ec76e492d8d861b048869187040924760828432922f14944dd483390760934419490f923a245c487491d923a093c1258ac4923b2a3c1288a98921b243448a824d1259245e48b824d1265244648e89111596092c54e491192222a4248ec91d127d23764bf92d311be093446e497f9326239c125897e923b244448e5165a242068c15c464b8d6a1aec325515185ba082a8a3c6c30d8203f46845143a00609d47884fdb9dda3f6c13e9054a26f14ec1c74dcfa0a616e48284dc79b8e16f42dc8dc89b8f371c2dd8dcea2531784133511981820fd2886c05921e53a9e0e981c7039a252a5d9c1a31765326e7538c9a93a70c24189831513a535de0d18d76a20b26440e089d882df071c0b750f38d861ad436086ad21e5440e043808503790bc608082f104c543f62b38224a1eb096491550f38a820812877c1a1240536be0998daf057543b60d683049a0f))) (q (q (ReplayFast.packedGroup 6 0xd8402286a9005a17bc352819b032e1a8426d84d706ce4894566868313e217fc5878aef0dc22b0c1d189ac86cf0d94022802d0a56149c1cd86ad0d520eb4566874107ae0304062924086cb011426c84db09ae03fc582436186ca00b42ef80450d5a1aac26c84db09ae2c141c1836086cb00b42ef80450d5a1aa41d683f309521d021b0c47507f1011601684cb008a177c1b083830e910d861b084d909ae0eb457b4045899600b4022852b23f9011626584fd06ca0d8426a84d7118601121b2c36706ca0d8c2e440458c6201143cd85810a1e0ee43a081b907761b1a27ec36109f9132e26d84d706c22bba1f8c5dd0bbe262a1c6c15f0c9610c41f84361871a18ac016860309b2135c26d8361160a00b426584d909ae136c5828657075a34c42ef865a8917057c1f8c66306010e361b084db09ae26b41b0874309b2135c26d8b05005a0e344f8810f07e22c3c5178cd1163a122a1f8c4db09ae0d840168743071a27c426c8b0507e20c44558852d8cc62b321f8c66509b6135c1b0802d0e86043c1c689f109b22c141f886070bba2b321f8c02d09b6135c29585270f4e2c2c1f88cf71786335466881831aa610fc6b043f18b7616dc639438d89b6135c1f88ac3066e04340b085ef0d4a066c0cb86a10232122c1c68b0e8917136c26b88c91196136458284d50cae488490986c7155218e41608b9e87e304340b084db09ae232446584d9160a1a9426a819b032e1a841f88b0f0cae488408c82c9163a2e7c31c86c687e317bc1c6c31907190e8e18b838c86c30d840d983a307e2136426b8b1308d3187486e43f18746136426b848713650eee359846909510e8e1d183ad24090e8e1b081b30d760fc4239438d897e486c3b14361805a0d84903838d0bbe0e0c3de438d8d760e0c5cd438786ca1eaa1b0c36115450dee90585df0bb606d423843618d6a0d840d583ad21fa0fd21b0c6bb21b903fe35686ab23b501162818505071a1e6a016c3a3005a0d843d783bb09b6135c24580450776136c26b87b2808b0eec07f804509b6135c1b3852d0776136c26b848a86c30eec07f804509b6135c1c3837b09160d8426d84d70a5b2bbc21388c30f350dee1dd83a3070e00b41bd852c8f671ef4577452d89b6135c1cc848b87062bba1bdc4dd09b6135c1c892591a22353c20e87b30f121eec1bd9111091614b461886332372081c65c43878f8e00b402280ff07761efc1d1838708aa2ef21c3c3ad06c2136c26b804301f622d432f8383070e23240118581244d22d607d8043099a04723e3c02d074622d23dfc3bb01fe0e142d583ad07e50eee26e84d707461efc3e383bb15a200b45a48d2b089a35741e683cb170635ac069802521bd22d621d8d4e8777137426b83bb15a105660ac802287771f1c3df84dd09ae22d445984db15b603fc1d18045005a0e6421d838b0712353c2148427093a143c1dd8023008611345dc47c787361efe01683a301fe1efc26e84d70f5e2b423dfc4dd09ae00f4568844d08aa10ec6ae8bbd1a9e133485e479b8c620fcc1fc83b90366483c28744a9835a0fb425440ff89ba136426d84d701fe2c1456f879b0f7b11bc23681b30d760fe23d7c45119e503fe02284d709b2137456f879b09b62c14467836713721ebc07f90b708660ddc1ca909314591ebe90790dd0d7618841f987ab875e143a3a4c3f307ea1aec23ac1b308e9197e1f983f50d6a485232dc4a109461ad4911464b82be470a2e4c64b07e5160632d865f0a1d15f62d187408a2303041fc4117802e008408b4139802604e2204c6db0b910e8e0168515074600b428a857d08122d5467b44098afa00b42888581078a102428a8b55089a33b22c0c51507aa2d545b78cdf074a1e643ca87bf0f121ea43a492351672115421d8cdb16662e9c674803b217a13343cd45118a2a0f441e48b5519da1134288803f0f5e2f9a288c51509ba135c5aa874919be33b43dc87bd0f0e1eac3e383ab080e144462080cf02c21602204c57d005a14545aa874916de10243de4b3989ba135c5db457d805a137426b8b390afa11346b083cd077e2e1c69783a50f2a1e243d49235080e34540698391169d15f659c802d09ba135c3a487bd0f5615f42024b39879e0f2c1e0802d09ba135c59c844d16fa34941d287950f121ea491a84071a16034c1c88b42967300b426e84d70e921ee43de86e90f0e1eac91a8407080a16f45b383a501a634041c88b38979306ac2384bb988aa2ee25dbc0d3080d2e2601883a50f260dba204c7ab18ae137426b85bd01aa10221d5c4dd09b2020c2ad83aa8f37137426c84db09ae2c141c18ade8aef15546b8879b0aed2a766b88a9d06f91e9e26e84db09ae2b6c3a185a324cd144626c84d70a211d2626d84d7199915f62de8c788a23113426143a389ba135c2db84050f521eb43f987ed0af615f427785f30a8d01161ba8511008a1d241d183c519bd0e8e5f383a319e51d26288804509ba135c67b8749176e1e9c5c48404976f1e1c6b883c719bd1d26022802d16de2f9c3a487af85262e9a3a4cbe709f61d2401784dd09ae101c3d7870d25860a3c620827d1982322407c8ca28bef17dc5db4511808a33cc022802d19da137426d84d70c5e113424587bd0f5610142de8c568747315c26e84d909ae16f420287a70f5a1e1c3f683a309de13d2022c02d008a14445aac4db09ae) (ReplayFast.packedGroup 6 0x6ac0d1818a968747ec8e391e287f7032c1fd4b338236063a4cbc9971046040408f45e78bce10b2518d0331e220a0482a46879d023bcc14990608cfb19f4147871a8cfb19f471982791c4919f613b82911db5178e363849f06c51576343867d0d8d14fe1e2874088c707641ab43638bc610ca048c091077902ce61980b30dbe1352059c0b3179e02cc2318c331462014c4ff81d9227e1a3427986bb168626aa059cc3308c61b640598a3100a60d8c91689ab09e6285429386770d1a14fc89f835500f206940d4801702b22c4a29fca311866014c059922d16f202fc2ae824688c702cc599853f08c62de22aec6bb0d5a157461691370c7a149c2f282d888c728c405f84629673149c31e4b33979e14fe61980b314620cdc370853f16722cca5a0c36307124a9445a4b3393fe2b042318b33225d2ce659c8a308a7f28c429f8b39958231d229fc0531462076461986e1167214fc19b8a59168114fe35d853f071e2d0e06091b6968328c461986e10c7a2cfe2938590967328c461983370dc21384599c61d0c7a149c2c88a598aba157c3634a11a2062faa3cdc1ef0f5517961c484758c5236ba059cb0b189602cc3cd8b79189602cc3cd8053161601e400a91791462150c899873d25521b7423a85e5142229646154a118dba1a3433b922b056207bc36345e58dba0aa42f283508167312c05986478b4a0f9e2e586df1ae502ce0298b0b00f200e48bc8a3107222ca4625837911ea282c5088403016615841e28591140e149c25c86468167100c0e886d307ee0f5450284ab0b2a02cc1f34b1d8a4e1a92589d1530a1e158c34e4b0f93d604444a9414f829e07540de80e7014204ba585c077197928c651885c716512996532890695b73c347ff827b1d352b3e914836494632d8c1c88a30959b043c4864abf8eca04148714ab18de20ef2556c12d11692aa632286d90c0d2a8e2ef84329543443462f8efb0a263be2519c5fb0bfa143a518d10d137628be51785bd187128be83285bb20dd28b63708474930b121c48642bf930a0b0415f899293bb296c5ce8a8693a30c6455649b3a13a373a4d7c6dd190526164c282c9154126ae29f861d071d267628b836a920313d48ef80989197199459f48c98c3e0aea45ac61d08e1205e3178f3c901f1b7c07f4463848e43642318d168447158c11148019c5e09dc76b442b86c60e2409684710856143a3ebc5170a662d023e8c6db0b951f1e06a840a8f7f1aac35d85ca84470f8c111808d048d1e863d091d48f770ffc4ce47b38b4644da3d7cfb908a23e6a3d5c0bf048d1e9e0e384b109d1166e2b1859a8f37163436d91088ecb18a43e847639ee609ec72847098e1227723adc49d12391d1e3a38c908dcf14cc68c441980920d7c37486e708324a121b2c36523051d668f080988eab43542a647438a56181a394c5df093a10ca392c27d051e0a4c72a471b8e3609ec1468fe48e373a0c13a8e608d4707cc1234361881e1a8c1b042c782461c9416342218442031456746f189f2141c30346c993a6276c4e846a58bbe181a350c45715e919be24e92788cdb1dd43b584010b2a02cc8e780b308021dd43b98715100203648fc80970ae20f6232dc4e123d118de05f8ba88c2303d408d45ff983e0c0432e8606872b03048d1838317660e541e19118884b00ec21245c98666048c39445b5889e1134728452f81661d6a27ec6e306a1139e13f8ecc89ab07bc2e544cb89ee140c30344a98622018a23ac2d30c3e19121ddcd2103790ee61ea8a1307b90e8e28e85170a4242421b3c5bb21e109260f3824886cb438c39e435b8dbe0b5432242a5867604ac68482978c3e0ada14ac0d1013509ae28f8c9519a506761358339033a456c60e83d6833b315419c833b067a06745198a31052a48dc14b429586760cf4518833914662e9414a829784b2321a14ac33906760cf49448b5f19ce33ec2248a3684d7315419c833d066e09ac5e6819d18f509ae65f8be516ae33ec1358339067648dc966419d843208b461f41998396073c4724193a35a374c0b48dee824f2ffc69e809f122e33bc0c98d0d07222d1456e87350fea049c1e18d2715e206620c9c09f024e245c67783c31a4e0f3c6b18d3d219232ea093cb7f052a33bc0938d270782358c66987350fea26ac62385570a3e15ec69e85bb18dd049e0938519013d049e5bf807f033a2d1414a8cef005e077c0f5800303261cdc1c88d0d06b6000c09386f1009603aa14acb7f005e14940f587370f060dc414a8d67220235342238002852b11742228bbb21f235320cecb7f005e31bc06882951a4e01fc04d819d25c50a564d58c471962149428f8cef0782358a0cec4e109c6011c02484e683370f844804199879e358a0c9c2931acd049e07880ef19424b646a6406385860964308864d0d9217cc1b28755101e205c14b82950c6e19b428981270eca0bac0cd83310b6a14bc0198062824f17cc32686c904b20b0c1b288170cda15c43378611101e18dc2898755052e113c14a80330332064c3eb875d054a0b1c4d78533033a049c19885930b6a0e8c55e8367136d0e8e22784bd02261c6c2a543678dc617120c9c2c304b2064a1b2c7590ec22afa1b0c4b5242d065e18e916082bb18742364159867a16b436340ff8b3e172a045c15d02b1011601c808a805b00b426e84d714c500b602280ff06ca)) (q (ReplayFast.packedGroup 6 0xa86150830d837e02ac173c1bf00c6008400b84d116650a860df806322820a82172c0af05ca092c12788ae85cb20cc05742a1856a14dc11780af066a07a40f281e7105e222c43e80b10b2e093c0e786d5233a3d4478e8c530eda0b9417386f505421f7c0908c7310f10c2e060874085c7018c36d81bf0b1a447c44242b5837e018c8a081e903ce018c8be887b061221f2119c2e3115908c64699189118908be03181e903ce45f443d41bf837e07a40f3806322fa02bc0f2822f10f6216c4438145038e0c2c29b8f1d05ce08cc118825910f20bb443e82b510d10c2e0f481e700c645f419842ed89ae02bc19a81e903ca1b5c8ca87750eda067c18887de845f02bc0df822f03d2079c031917d10f6216c44381ef028a071c26b82eb105e44fc43e824d0fa2222a175c1e903ce018c8be887b015e0cd40f2824b10d221f415a8be510f20bb442341bf83d2079c031917d015e0cd417586dd227e0d541a8882f037e211c43d885b110e02c40a284d710d20ad416b887905db2d5444642eb83d2079c031917d10fa0c2c7ab8eb30042005c13d81150e4108b63b6912b0eea0cd405881cf0bae0a8c0cf421785d6085c176406380c607a40f38675112208b4186831705fa054c42d422d90d219d4448873b045a143427f86010e4a17ca116c2bd03ca0b5443c884702460c5436781cb0a6e08b43b8827b0e3a3064106473b9ad221a2116c0af03ca079c1168eba8be702bc0f281e70be51c9629b80af03d207940f390a504fa08b6759822d1d5d1c8605781e503ce390471d822d1c6d19d6031887c8cdb07a40f282d5173917ce7cb8f39045a3d7a29bc0af03d207940f38f571eca08b479544a9805a332218ccfcd115a0734428430d861a21f2188c60b21cd0ba60188b9080c7018c434415f83d2079429b406380c607640f481e7056a497c1aa86a905fe050e43c8891111a12a443d406380c621a415a887880c7018c28681e909fe427c5c1860080c721a416b84ff0a1a18040f4802103ce005c031867d022a2e1c174406390d2224416b84ff0a1a18040a180af00c6093c0f481e702be2e1c18885f31f2d0c460f4922f1151057e0f48021002e045433a85f30e4a219c42c810b1c51018e0f4802103ce005c188883d00c617cc4188675170e04520a1c66d107602bc05881e903ce19b442b88d7039212a4453815f170e0bf446888650286136425b83190e4119b60f48021002e479408a867d0cea17cc44642b583d2079416882b505661aac0d183528a6f0b4c5ce4217842e14da188c1e903ce0c4418c8831170e20aa198c87b061e216a174c891062221ea171c851090a22aa163c6ad034a4482124ce3104e23b62057c877058e02bc5ba883506620ffc63d883a815f21dc0578b75105d02be43b81e903ca079c93582410d761ad40d68a79060a02bc436824910d502be43b82c7015e49ac35d8a7903ce079412081a505c6224c927884b0912227a171c877058e02bc0f4926b0d6a079c0f28241035a0c1417188a104b23cc4769885109123ffc28c85330a9a1cec65b42e383d249ac35a81e703ca09040d68305034a493c0f482e3049222a2171c1e909122134124c25903de3da2057c2c703a2033c26b887717d607940f386d7049219b412882e3119e4654174926b04821aec2c980af14f2320c44a42e390ee0924336825103d2079c7b482e31ea519b663d888a849321dc163824903d207940f3926b104a090435a90ed114d0cc65f581e503ce209445b42498dae07445f581e904a2092488e919505d2228c0af88b1096212bc42e8c1f11710ba625582510cd90926183824910f50b1e43b8beb116621cc63d88d30b2a13740f481e503ce2dd49358241107220d435d86ad0d6a02bc0d681a514f20c1444d88a50666320c4568355249e0c1c42a88d503921b4419882591eb60ba41634c83866607a40f281e704a21b540e78f691ea63c8417282a185ce0a7c15090fe98f707940f3882498f344f41914c738c160aea41ac87717d631cc41a883898e721dc5f58403080222ca571ced31dbe09c471648cf95c6447441ac3fd106922fe0e983fd1b31218643088cf10c612d44614861917e2184256885e917f12c425d88be861b0c3443d430b90b60c2c43d424983d2079c17e82ff035a1ad41244beb819616bc124471b9c9e3b2c13d8f708d3f4174777827d1fbd19d60f4871b1de9057e0af8bea8ce719d434f867298df096c1824c5f91121b7c8bf4c57887a3b1262ac5330a321532623c5250a2e3b22620c5b51c9530fe35d86ad0c7930e67dc8c319c8e0a4c7614c0da14a3e5a228c451087641a2601c44d089610dc8354b15896a12fc25d8b148327064c8c04bff9c1a413c0b38e7a97d707a40f3866306092f9e2d191ba9037100c40d4be585ae082a5e6c6df0c792f0e36f863e977f1ad434b4bbd8c3e0ae25ddc31d24552ee63598696975b1b745d64b8786362e1a5dbc0bf0d452ece21e9068975310dc7434ba79d72245c7bb4ba58daa09342e04b9f8dc216225cec61f05692e1e0a982fc8ff700a428f87fa892714742494b838dc20d421adc61f06b514e687d837083e314e40f84b7f8c7e2df6359869496f31c9438d4b6f83ae493a390c12306661c8491c4b679e2a3b541398ee296af37e46f5827d1bc52d5612c82c6969f1b7418e8bbf22c12d260d0924e968b) (ReplayFast.packedGroup 6 0x35a410682bd00be058c33682d7063207742018855113622b409186d5239a1dc438e82178282043c46141dd907220a4242883682c7143427f86048243036443a882d080621ca06cc00f0103168c8dd80630a1a13fc85884090c01012e6c887d31b3d003e417800f110e0ffc43f400f815e003c443804b105e020404ec1d10162093c36984d70b2e1e943cf87510e2e1ffc8a2823701b603646d385c1008e00942ab85130afe1fc43fc90cd21821c043858c91187a01945c881450b910206007804b105e21fc44381d1015e093c36984d70b2e464c2e7809d0102366424a849704590206057824b073e0e841ae80b1049e0774090913b114a182424887cf004a012428985310f8215fc87b87f10c9e020420c849a824302bc12584b1092a125c0b181d1015e02c412783790da6135c0578597066a07a40f282a30b82435c40287ff0c161194576912b0242085c11b42a38a2614c486987f10ff21fcc374870b0dda2e442a6800108fa0e02125c3a103a202c412786d30b2e45145a1874f22561f5438a87ff0f4e036c6d385c1004a144c970422d86f202bc1278597066a07a40f286f70b7e47cc402860b08ca2bb4090821785460aec239889882c7074405780b1049e1b4c26b8597066a47ec8fa870f08ce44ac3ef8237054607c204ec82f001e012c43f9193110e02bc12786d30b2e02743a78805228a369c2e08513042d0276057887f03a202c4127871501b2036c01286d30faa13a426b83352326173c03f822d08ce11dc0cf8163098e02743e5422d8162093c2cb822d0ffe44ac8a28237253a4314888422d849e165c6d385c117a643149424217a53a1e1c7b0404b905e221c0e8800f0da602bc025881b0162093c2cb85bf100a1c5406d80250ffe44ac3b58063060e19c4057878910fd012e02580af097a02c412788a500be079445d404b815e093c2cb80b10da621fc11691ab015e093c058859703a208b43a78237228a15cc2ba86d309ae079402587a50e2e036c06c805f008e085c1068826809702bc12780b10b2e08b43a78237228a15cc2ba86d309ae0cd40ee91930b9e0d74041804b0496085c8fd86090e1e12bc33387df07ca185430981f0849702bc3a791452326020c1ae824f0162165c11b85330ae615d436984d7066a077445284af0cce4a741f287e10f2a18343f342178ece018c18380af066a077401287471722193438287e10102085a116c57303a21f5438a876b24c2036c06c8025232601fc4f741ffa50e15320afc1e90216052e7288e3d04fa388a05cc123024a07c2007c00f10d220bc05781e50496221c43e8be51a5a2232007c00f10b6008400b8115108e042c723400f80c6003c1908891001e2324417888700c60c8418d816110f621fc32686cd09ae02bc19a81e903ca167405c87e1029622043b2814317ca21a20a5c50d09fe1424282860f0c2e223c0af8878817302bc2ce864d0d9a074426b80b1066a1f5438a876b03fe47ec85991e72366009402480b90296119435387510f11052e88883810a6a30ba05cc07f0f220276386809c801f2324417887d110e21fc0578063060e1b5c57f91950eea1c543bc80250eda44ac3b5911d0b3a479c8d991e3017201fc00784950f11003e024835d00c60c1c8ca87770dae074426b80af01620cd40ee86a708ca44443c8878b001e1e5c94e814b095a0bb411688968f13479c8d991e301724a743ce87950e061e245a9847f2221232605788c9105e092c43e48c99116018c0f281d706360c84371886922422f9416881429177083443448b9a32225b44b8847b14e9016e02d88ba916f1b4c8d048b3812615b411248b19dea09fc76848a98192008a453c68f0bbe33d48b048a588060744896473f88da26c431082668aa31aec356863e8a9f010c93e41f18e7e07c2275c55109d6153a451c02717b1222629d88f8901f222440748a191122c4a0a7c889029d22564448a32910b2224918442591121092022c88900891606444858090ef22248bf408b9112022a07fc88901fd21b644491d48ca7222432945839112160a435c8892405219644492208c632224318485d911225ba05ec88901792136444915283fb22240fe459f9112167a40ac8891029212e4449134907b2224889465591121952097c889025d1dbe44490b680d7222403540239112008a287c8890a1d19ce18b8cc70ede19ca41dca2b01291e8644480730f42039a41ac11b1c4520ce7b7827d1f91139e2738eb6906309ec7b743b9894a0ee2415c6b50b951d860f481e51191114622684508e77165c5d2453f818214fa33ec3070cf90dee270837a856b143415a472582ae31ba350c5a50d45074e29086a08333074c0cc41cf839e2a32390c61914290bde04482f6805b00b45d746f5805a3192367c02d19c519d60168b3c8ca300b46a045f3805a34ea29bc02d192d142e0168c44896f00b45fa4331805a2dda188c02d1a890c360168d1e85d700b469b42e7805a3522171c02d1a09031e444822b015e031a0b6c4b702d9078e0f18b0c856b188c28542a188aa45ea14fc30913b508be29e892c837f453c630414d84f63db2031c2a1045e0ad40df8063015e0cd40f481e509a21634171888723da13640a6830d105e02c40e882eb05ce025c188887f0b3a0ffc8fd91f50e1e048489587610576175c328829f10f10c4615090db00c5))))) (q (q (q (ReplayFast.packedGroup 6 0xc003812708360d62001c027000e049c18c80ef00ca0a341ac80030aa603e408c818116d50196032809f01de0c640898ccf05da335c21e81b11742330a0d8c007024e0f341c88b6d198a2c1c665406580ca001c093868b036210542f08bdc8363001c09383d1084506a624c862b0a9903be0328319004e2f6c2f080ef02262fec075809f000e049c5f08343087a04245f18007024e1b0435784e1035206c427183cd252e238c5ae846117ee170c0b283e915dd0d0e604851317f610f403e8be9068600d41b88c750efa13dc376924517ee18ac2db854686872fec5f68c0917d208c428e80350a710c660138007024e0c645988b27165a0a3459180f9251e000c5904319813e01940138007024e0c645ed80ef0bc204245f081fb0a26302218cc09f00fa146418c854d0fde0d0639c8adc8633138421041fb813e038c03e84e106b2228c210875480cb01946078cd9051a07ea12bc439174107ee0138cad179603e40038127251e000c5c5406583f6095a023c029008e019212bc027190a2f8c1498ba301f2001c0938003251e2db20fdc027000e049c147829117b62e3c07c8003251e2d720ddc0f925ad044e206910121f207ea013c02704ee09d4077c007024e0d64001834116b9009e12b8319082a0c6413d80ef0212095c003812709be027c0dd91010d1e03ac5fd843d05460d0c5938027008e04ec45186ff0e32044c0b084d286872fb4003812722022fec21e868f00fa238c63a8be909ee140c01a851706e218043be862b0fcd0c8656688dc86330bb41ac800724da049a176cba3000e049c001834116d90b9607c8552859700ec1bf42a388c208c495a9280853700ec08a4233975609ec647423188c244420fdc4df09c206ec87281fb1769001e0038232845b13843c7414d829a2b42003c22d0886001c08c8358845b08b48808007089e04645da422d846212ac35b86af09c2137c27186930536284c1e0801f085e08cc1168d5b087e33fa116c441045908c600382a3046226d2151c4df162a0a8c25684b313f90a8e26f8b1513f212e44fa429b800e08cc14d82a305ca0b2c25a82ec854734d422082a285db137c27189df09762b7a172c3e1086e0b92151cd2321f20a8a172c44d1ab6301468e42cb89be138c4f084ad13bd0a6e14d8d3921f2352c151c45b06b10a6e2208d4a8467001c4e384df14d612c45344231800e137c11889e713d108c626f894c845b115c6754007846208b411984b30536001c18384ab0d8206a40d884e30312025c055890514c62a141908a570a5e1f4454042318536001c084817f21f208c40018b7a846708cc14dc22d095a0a6c27084df14e50a6e23b822d94d61384533847f12d5001e26f8007045a08dc125ca71095e29a211bc4b9095a29fa116c22d0463138426f8a7514f6103c535422d845a12ac0d481b1031643e469c422d800e12ac0d89265045a08cc1188a6a8467137c53d423189662a12116c4e3045a12b42578ad707fe24ba116c4df09c6085c1ff872c842f24a425c8938800f06c425581a90316063435b86af0d320f3c00341ff849a201a003c6b70d5e0424001800725461bf20fdcd5b05262fea0ddc1bb082e2f2a0ddc1bb03f5038e023804901c507762c2858b0a1d058e2c3858f10d5057e00990ea829b0ffc2008afc8287050c4bd8489152d050e24184851301050623a8081989626c200ec73f025a11ba007c869003a003c5f38141001e00746b4808105b905060f481e50eca1b12040c6e3212901861498e5280972b74398873321821bb461e829b03fd0076417801d00c207940f4804b113e1d94466885908f6231a030c141003a02040f481e50286057c030876505b901860308481090e22f2030c0810282050c0af82bd029a02bc05881e510ae2144368820d00be01848cc415f83ba0b2c1668850829b050c0a0801d01020b7c42282cd03b9050e0258141010221e442382cd03ba0b44434414182c602ba025c0af02c6007414d804b028200740408021002e04540a1884110ce121c42f414382be211a0a0c06306420c6c0a141239ed23ee413e8ec280970a6c00e808105ca260c16e81dc803b053417280af0162020400e81e5002e012c02f807904160af410b812310ae214436a91988247085c0f2801d002e02040a682e5009601e410582bd0cda017c05780b100c60c1c0e480db0e2242e438e87730686224c0918141021e22aa10bc1e5003a005c040814d05ca012c03c820b057a19b402f8063060e01840e48217113a22bc09183430ee21c740a0810f1189085e0a68403115a100c0a682e5002e0074040804b00c207240f2807904160af4336805f00c60c1c36a91cd0ee21c7444d8123042d018642b840310a9012e0f2804b00c20834422406180c607a401081e7002e01847668eb704fe20d2030c06102361d8a030c06104fa0a4c2918f4d1c7a04540bf81611bd630940f5404b83d2012a0a6c14d10d107760f480d99f0a3ae413e8f62810302bc04080d9105e058e127888a829b0b5c6b4408190d2143427f86070102018c347800f0042079400b811d029a08344308163075a0e4432f416380c61a34347800f075a0f4a0a6c1e91c96053476340818102018c1908307015e0794417820d04160c64058805f057a036c85c8773068608ca090cd7b1d110206007808104620484031830703ca) (q (ReplayFast.packedGroup 6 0x3af413d8f6690373ae471f827b1ec5204e7d28ebd0526390a3eac5e10fa91bf614782791da90ade15b8c1b025d0ace37e81e50565202601180bd1075201e2cf8232900b040407147ff81660e4a14fc29f13a11fe63b784708857008421547ef8c3a26a23f3cc2312ea0b2452d45838db6172c2e385a10aa2160c34680628c9b193407544e78212139a3f0cb0b15c91f7e58590e08f3f1e7c4248a5c8faf451c13147d58bbe041a3e9c86b0da219dc07542f385e60992053c0a1014e008a263c4c71dd90c5e18b896688ef0cb423b83248f9f19641f147c1865a3dd23d3c6df0cb6172a3d2c6b50d310c5e4bb831712891e7e18a831313991e5663c832c8f131474874857a8eff280c4aa82c5140106a610c81a8810302043b2438b896629ea041cf511f1a3c747c480831f15022e1c4838b01151dce4eb8aba8ecf0cec097802301c6040415d476385263f223aacf251f663d547d680831f4d1d4636f87bf0c891d1e36f87bf101e149c31f474592be287c1628a1886d7145c490836a8e7f1dbc64d920f0c420772256c62509591cb62d291048e3b3af47d2827d1ecd1c6619c80e28ab700dc3eb414189ee462a041c55b01060f8496a893681eb18a40a080f502651c5e7cb827f1c811c4675d8f9705263902387c5170a263e8a382d12705b91c0e01a8e228dab037c36a46ff839223c237ec60f056d1bde10f82ef0c1e0aea375c1d715c11b5e4de842b15a91b5606e80ef00d5050e0a18a9312fa121c54d4209847608222b7c6b30add1b46435863c86b7082c028820b1aae1afc1ad46cd8d1a149c1d085908adf15bc30746c78cc63132362c6e100b51b062c785870c1d1af616b82128d6f1aa441546afa54e0832207c6e1081d1a9e16882128d4b083495383968ce306a41764667a3920694333466d9a6210b2333c7230a020bb2330c60f01d5197662c8ee88cb70b64616460b9dce182c738464f8b4a08ac057833d0dbe21ac07542038352080a00ed1150039157e3598b390abe1974287464d8cb6189428746419fda09ec74644af8a0e089a04fc09f12d62ae423f8abc895b0e242a2409f813e121423d8ac2842f085c25684af125d188e0e688de8c3317844f94617912a1542130c261060a198c2164615923e0ff4495461381a2019a308c49d134d183e31386230a1d022e2c0808b094d183636c822b015e18e40ac88948c1709ec7ea46098c7218ec07542238446090a300c5630a1d178e4f58b0f12d5173633f868901d5172603580bd0129170608985908b7f1b6434a418b835a06940c541fd8d661aa431f4135817e0cf40538153183e07ec0fe80590ede04d2203ce2705223ba21b6c4e50896101c3bf836c8b3b40741498e62898f131c82a411390d6044a2bac3190a1d039e0ec80e68ae70aa4953456985163bd21adc6df229a0d6c2aec1a9040904e609c92188a8f355c321852710d513fe07c802289cf13fc2734541809a355229cc52b0d4914d632a86928a5f0a1c1458ecc8a13022c2524505834e06e4073413581fa04d227fc2930ec5138e06a802f1952138a276c76f08dd138e0178ca6874f0e9c27681ea89c3028c01144df8aaa324a263c2931cf512d62b483bc89370a341478e50892f125c143826f1cb5125e735827b1f9d12561468e3e89230a041378f648907190430c82668903202423ec6ed09d50a56012829485ff27b417f447783aa07ea10ecb79116238a20adc21d02b6476434e447585de208a02cc05900aa038a233c3fd11c9119608285eb17f910fe28a90be885f0f8420241b1809e01b402681b0884705c4071441b88e204b408d4419807603c220bc659063a1a5a20ac5a30e820fdc3914413811e038a207c61f1aa107160e282c91931019603280e280b7187432240038006016a1f4c00311110f96001920c8777000c50843a1800629621cfc0030bc50d8e00183628703000c2ae414f8006053a1aec00307750d66001861082b3000c0ac42a580060a921a1c00322050c66001920a85db000c84b42338006484a116c00324a507ee0018b16837b000c8e541b78006443a0d8c003103d06a60018540824f000c40941138006212a07ac0030cc103c600185cc81df000c07a40eb80061b1a071c0030379027e4c88477131d01f6435864080cb000c0b885cc801b16ec3fd4005801a001404d40478006079433b86810b0e1504287402789ca461c1b540078e661bb496d400380061abc35e863d0459000e0018007024e44043478065008e03bc013809f01d601f45fd8be9088e00d428b83710ef61e143be86e90e061bb41188bed01c631d427b81a881c72c9c07188a2804f009c0238bda81df011c0018007024e1a3c013852b0c0e17845ed4047808e06c404f85190006001c093868f0836009c29586070bc207ec5964047836203ac04f80ef00ca00cc0ef8007024e44040db83c50dfa044c59a8ceb19c204ec071835f01e201fc3758046836f245c59a8b7119f204ec669910b008d06c607580ef2202044c0d88b7119d608cc27b852718ea33e466e8cd3036e08c2119c113004e06c464580ef16e2000c0038127013e146403e868f093218ac3ac41b18006001c093809f01d6146403e868f0836440401387450a560e4431586070a9a17843f28c9d04661ba4118411386d201942098ba081df000c00381270d1e137c0c284d280cb) (ReplayFast.packedGroup 6 0x3a12059c6d90c7d009e28b8031004e0dba049c5190a621d6203dc27d1ffd00163ff8004804f1df429886ed22ad001627380f500f610a423b8093000a10a42828d070722039c013407b80f6341c619800507220c2a03dc07b000a024c0a780f5078242bc47d80d5077e38144608a29089e375a03dc0050722024c214807b076a02cc073c511185a0b3a013c0f5059e009c0288375185a190c8a682030db2181c28185e1052e459a03dc0050722024c0a783c1109501ce346922a804f0afc167400581ce00142348854800b009c09980050182341c8d1850514561f6c0ea8093029e01cc32183af075a0f741c9838510e222542694073826600140608d0723461e3a013c7ff029e158409980050a0a0f7c067809301ea009c32185270b22149c34685fb00c618c43e94027859e3ddc32783c506da3dfa002c7ff0266341c0678093029e03d40368073000a009c03d83dd0726190c4d589a909260d9415f44938e52127400f8ab080f73ddc7c1807b0c9e124a03dcf771bda00c404d92c300f63d3c0f3861100462ab445c4027826600140368d07019e024c0a780f5004e0e4c32189ab135214948c182bf977a0afa292cb1d1169009e0138f76800b04cc0678093029e0b3c7bb8ded0062009c7c191390ef61e143d8870d1eee37b401880cf258600147a789a70c22123c7be878f0872117c20f40279bda00c475c852517a21e143c0870d0f92009c9618f4e804f269c1e2848f1efe13942258027098619940b0816b0f8114be297882c88ef0cdc6838a2b03b21f6c65940938852024c234c3371a0e28ac0ec87db076910d685d8318885330cc0078133072200f4422413390aa039e404839281670304073409381ea024c0598133076a07bc28843b581ea32ca099c0b311ee49642ff4093905e341c16f809308d22822049c2df105e0b64683814f012618ec099801f076a282455188b48267341c3b0807300da053c0118763141210a445a409385b20b7c4178d070ec201cc036861f029e210461f84f3086a008c05e8093232e2824099847717f110d616f882f1a0e03d45048069116a0e4407d8dcb086920be16c80f50bfe20244d88a0890130e0c5044763896a256c119452f8a5e388c1448e50858f0fd416383f28e8b09ec7b445d385223b322cacc2112a914fe13c828f1da513de23c8c5488c71d8c76443d78a4e21621eac507105d080e1198202829f053c1c0c8491a0e30cc1c8829a861701a4504414f8ffe0e4c1eb83d518662124515814f0a7e466c35a8c3f0d162e0462e414f909230cc029814f01ea01cc1858463178e140428283d5226e0e0427b8590857f0afc41b83fd0e89118e1ea85711a0e22d45c08643187e18f437082d90ec22afc2ca880886171aec18589aa829f21240a78d0718660a6e03488b8829f01440f28c331092341c282873d1896150c039861f017e0fdc4cc8471029e0a6c0f2850500a201cc39e8c4b017e053c68383f70a86266430f847108c60f5c1ea8b810c8613cc154832d0f3e174a14dc0fb0535212607a815f0b42215c42d803d1091216e3ff885688cf239c23388e084bb1b8430f825c90af215c1c8803d001e35cc422c845117115ae2b585670c11169e89b85a71e2d215e42b8392907720ec481485790ae139a42cc6f10b21215e42a83831171215607a85fe8ec71d8c72644e79f36245c761414b89ce052a34bc6d90d2d198619d866090a3413c70d81651d311b4636c86d08c9f00dc327484b9f0637b47bd8f811ef22c1c75c484983de21b44ff484792e629dc23d8a6c908b18740348c9b1a0e057a420c6b30d5218f241dca6b080629b241cc6bb0d6a17b4318461187ae18441ee483792b2285c1628a1c888f38d478f84471e451f4e36c87d29063315c71145b593d2279423f894e88ab16d462084551f8920be27d8590901f1d044d545958f5622cc18583d50956280c5058a050b2a283239fd1a51f0218bc7c2472d93c623cc1ff89fa8e2f18c41fc465b909a091a327c0311bc517fe6338a64848b49d40289273017e09122e9c7171ec9168600a916a83c7174c0f14427884e0a3413a8e5c884f3f8413d8e7e877339344188ec886d73c1c7fc827b1d2503d62e380f507820f143df86b70b0a162c3ef815f001e30cc36f880f0b96168c50983930b461b7c3ef800f00a61ecc31e84270bfe06ac1dc40f58d6e171c2c2858b0fbe057c07a924b0c9e30ca07ac5c70fbe057c00780f5072200f439f88b881eb0e4c3df872d18661b7c07a825d0b96168c3ef800f0b8e162c40785030c5620942d085850b66014c5e38079085618f401d912905a63ab47118ebd1d9214cc229836a85a7245c40f425d85a6459207acc330dbe172c2e3858b0e5a163432d87df001e203c36f85cb104a168412e832501ea293c04145a18fbe07bc3fe896481eb168c2d0805301ea44da40ac1a3030d06c600c81b0808f163c02346678c52228211cc2390ccd0276201809c8bd349ac44242f38c5220520adc5e905e5030e061815a882f1b7420b41dd905e077241ac401232520be3ef800e8c532dd4007407780ea01bc03b800f004506a60f681a88bff2d04034415382a617fa2cac595117d17962f289b0826718a4099472d8e5a172c36f8c32905b38fc75c82931f0920ae2cf854490530a341478e72892b3dd424a8eb8904f0334071481f9c86))) (q (q (ReplayFast.packedGroup 6 0x174a449cd9b1b9a09f46d64885912a21ac0ac42058352081243ac7b30ff92116422888510e92246498927d0ff1223e4df848512851b5e396846e80971464025405587f6015232dc6290cb5098621882608c4b03249004601814a46ba2d5c6250b55172618e89ae847306b411c45698ace15a227fc1e909fd13ee0f38600826b13ec36b40a1814204d2038c0710b91157e354855e8def079c37b4065807e0192130c10304c122363a088048c2b00141cd441186ca0b720a6c411029a1852445ca5d172a2a22444c4f106fe427a402ca65178a24142008a628fb728fc485824f15111cb60d581b30fb50ed639683b508061cb440283b4829b100c0a6466795820f543334857823213c22c4c6ab0b11214642b8850910f27241898a56910b035c06a8d7e910307bc11188fc90f3081c1cd4251920a2a041288a568e4723f4249463f90f23ca2292c56323ae1c8c2928ac4839b073431f410184ce0994080915c905325ac6898a6a8ad308f4391427984f23ada278c4f1110220a42b48e2890530a141418e3289e313c4203c829080d0b3635582cc8b2b1654518828505123bb2319c63312fd165651885951dbd18ce3198635210d2206143828105123a0a43fc0fd04c516ae1c4846c870b0e142d583f282a3054404a48499092116c2208e9684770b54106823b21e50bc60ad82f10ce121f6062887b8c621d0202ac3f307ea015487948799c6a0a4c756485790ae2ffa224c84920fe112474c48759b46034c6fa48739f76392c2248fc490933a7c84084432105085e10b88488c43188420d48718432316c1188c68826739040998eba90db05ec0b981b690d3081c8824867818a0fe2430cb690e060dc21fec3fd1235217e745827b1fd506360c6818e90b7370c13e8da890b3198416e43fd87fa246242bc16902d6376a42ac9171c651f5e96483e5047e1f5a425c2ed04192126495893d096624d2357c2d10d5d21167d98e1b01a2371241bc1190379063608d80f7031900ae01580351b0120be10682d5254d053e13b814f1d6d20b6555830f13a9209e15882dc9037245c38e48179d9a245c7d2475f80b20abc413456f9f2636847c3856f1e39080610282d50401061e0d681a5030d1b2610682d505d90bce21b8f9c82872634615824d02850b7e10682de818f090c17982410d761ad406380f90ebd0a7e36489d3053d0ff61fe8403122520562008ab48fff3a145d08e2c88cf119c4cd8401136d1e863ff80ea818b031445442bb8f42245c15d480d8d5a2efa404c6ab177120161fe88ea88e30b34238453f8a7e3f6a34fc7650d3e438a3ffc1a90b611f6e04a876e8f83205c79d42bb9dd63f6413e9040825f04bc15d45e78cae179a228cc0308a11ede35587b688a31144836843921151eee32c83e48f6f1acc35d864c8d3f24746b78822898f131c34f47a184ea0a3c3cdc9171fdd1d9e6ce82791b251bf60188de68a7f14fc8a144c78dfa3c5413a9006876b1cb4478840113c10b3635986bb0d7e1932148c4c7076a3c441488e2c85870b0c16082cd14891d861078cbc8eb3060c8bb47478aae15547ae4413811a104a056c01501591cf63a385c68e532dcc50142c392c60b0c4ba47198f6e0032384c3ed07a519f60e188e48c7f07440e388d88af315e40f54611879a0e6a292c0fd04cd134e2928fce8927428424984d31f2d13864b8925d12e502a605484e08bab14cc95c45d38b0e143a2cec3c307e5165614790148adf14cc3844525a06609f476f451184e63ada278c59d1db9134e1448eba893b03f41344493a1423dd223bc6e109e111a61339115155910a631883f2883309ec7ec41219af604842278ba8824335ec5d9812083e311840f843ff9bba09ec6fe43b5851e2a421c3c3b5070e24f42008ae6870f0ff4201892486af37ec13e8e18864f41cc17bc27d1fd90a9652885d514d50876836827d1fd106f633e821c824f109c77841179c52114c77540ef8d0219dc33040df870a0e1a06ec1ab102901b623384030f75014e031817f022d0016002805300da30cc06f80ef01ba00e405182f7066e06f2077c053024e03bc122c7df0f362f3a077cc3301de0e441228a090c8618740ae89a90a7103be029806d000a025c12282a501de20346278c5104de2d6a077c0dd01be03ba152c24500a6001406e80df00da00e404b832701460a9417bc86900450a9607e8595103509166198053000a037406f806d024e00e416c861f0156028c3b381e703d2018c3b08323065a06ac89e41578b6e393a095c17d02ee038a029c005007201e40298c33009e0a6a093cc33000a00e4028807901be04ac370835706aa049c17b8244825730cc002803900a201e406e80df24ea04ac616815724e61e840dec1bd155a28220abcc3300a204ac002803900f2037406f81e5054a1382095c0050072014403c8c3302560b644d888b88257037406f805124ea00e439e8c4b02ae0abc0958c2d0f41055e62581e50686038c011815702062b3a1efc6bb0add0ed64a08b1907fe2baa1c0ce471f1a0a34761436d8ba6388a077c0ef083205fc03180a686cb438c3c740fd81fa2012185c6bf0d6218fa167ce6f1dca09ec7e942bf8a4e0e8433b859080131464004427fa252178408080fd0e320992101ce3f1f0a09fc7b1414f851a04ce13d8f6481eb3aec5d08f86800b0e0400240e7850e) (ReplayFast.packedGroup 6 0x67648b819c81d303a40d3c19d012e245c5ad40e9842206bc0dc81a701d106be2e5833d066e084447b81af078631f41b486b90d8606e435881d1079a4ba4631874118da19a41c3421186164a4c108430b835e1ac435f863c842306bc1858211036a1afc3c7839108e5084610882188b971b0c35885ca8d4b09f46274245a55e0cec19b877f043207b419e8337048a31421c5c3cf00e906be19d90ad035e018c35f803f126249f43fc88b8835f30740d7833702fe1e5211bc23707162a122d9c01d0861152e229844b1c950cce495911d122904561f9856907e903de07b8114865f0ccc1978a408a9300bc61b8cd289ef00bc27b44798f6e11b212ac527032a345c3048b2e80cf3b6c12a8037005e3fbc6ff8067079e4032033c2551db6402c28c80671e6614cc80185b70a961fa43fa8edb005e37fc01b8fef2016400c57886a484ab019c799900b0a663b6c8018f7304a711e427a40679db6402c28c825304aa40340338f73200603542a4425580ce3b6c7b9900b04aa16cc7fb900301aa32ec6ff90c90d4916ce12a900300ce3dcc06b83911b6109563cd8eda84a726ec7f740679db63dcc8058cab0b661aac3598db104262b7417887370e6a1ccc38087530dda019c80185bd04a60954275822b067e2612359c6ab0b66402c7b98b0b040e400c7eb86430b7a18d449f46ab8b663dcc80586b31b622c2c35588fa8d673b6c7b9900b15ba30a439a8ff70ea6312c801822b0b7a094a2d9c7df11ea1f7c80585b31b62081c3218fd70c6a24222d9c7df0b663b6c7b9900b15ba1cdc39a87330e021d4c376806704a60954275822b09122282003c519000e3232355c5bd20051a961e18ffa8a930f3c6ff449b99a609ac39984ef0a910916122896486db1c4424d836c8d2b19f420446938d562df22bcc5fb10ed14d628f85788a03140427c91ff0a6907f60fe8692899301fc2644663805e4a6457c45bf972247ac63b4193832612b21b1c47308de1aac35984a706c515761098cbc896b07bc93388fc895f169468b44ad9392271c2428944804346f401040e9800a03a2010c00501c9005e00b80210235098e1318265003e12ba126c24d15961cea232c6ad0f490f961038004855b03ac15683e486f713440c74355835a0dea195c4d10d3502ae055811885e346f4055811901750ac607582b10ab908e652b8d031501050e36c867d0f7616fa05dc0e5015602ec0a1839b079e0f3434d4143828602ec92f83230cb21b641cd81d1879e45ca0a1c20d03a20b7485381f30fbe050c0a540bb81760bc419581d905a20d54893911b041a43bc35492c904720c0a195c2f101761e7c1068d7708ca429c45a839b0fbe0f3c31f884685e302ec196820d0552076489382f083a3449c3578398817702ec0de87df065a2b040ec82d1224e1a5205dc1bd01760b4419640bb86560cb417081d9069a449c074820d21de1abc33880bb018208e433184b50d4a0f343ef80cf1016052c25681d08c23184407244ad895a297a1f5c3eb23511936344867f0c9914ee3d6840a87d714ec1f5444990921122256c4ad186a116c54a408f8556023c07142f1869a0bc20e8c803054e07422afc55f13890e264e183888ecb1f7c3b248018fbe138217ec9a705f91d9e3ef8d288ecb07bc5288a6d0f562fc234ad0ef109519f635686b50d29195e28f91b119a518fe4d991be8bd72aa432145758a5618ec2b585748ba710ec6e0455f9382272a24ec49d097612e44e6455b959229b224eca85097e272217cc6571a61023e04782f9095e1272256c9f7150112862f0810087470e8c77e44978ece09d41478db0883310647754471892e2b8a213c4a10cfe3122093c4271002049a1c4ca47061e271215fc6b30d520afa153c5190a2a144c78d41d183a20a9a0f1c27d2011074644981d10a6230a476a8eb51e2a078c78242a79e26423c13e900483a33fcc780827d20f106660cc81d08393066415381c912310dee0d98107018907060e0867c854f06640e8899080eb003c30a839b040e22e4153807506f60e4c1c483d70b0e22521bdc527165e4914302868d0d0211c203ac37b054e22e430a839b00ea003c6b9861d187e47dc4488dcb11350dee15388b90c2a0e6c103800f03de12b42ad837b05ae187431d88810abe22721bdc55b0a4e18541cd8207117207bc25682a7001e2cbc340837b0ba5156e0f782a7117218541cd8075040e003c6b982d505ae187447e922d0bd220145568891222a202a223d27d08a10a9e45c8615073601d4103800f0b661efc2f588910c7e149c3b288130dbe03fc2ef85e1054e20c4223855b103d204e2939245251a181440f85df1af51d9630a839b040e17ac45c800f0f7e01d4448863f0a4e16cc3b2862b0dbe03fc2f083b909d61fb43c1899d103d1d962c686028c7f1d942d98dcb102618fc3f6878310c11d966238ebd0a323e822f5c615073607bc10388b9095a1ff48dd82dd21c61d942f581dc914328e4482401d9362007231fc63f1676118a238c5070bbe1d9423881a32581227e13a8e3c8d4707bc35188fc902b2054484464d8b0e193244ec1ef11fa0cf40754815a43e2a1a311c38308510ff61fe8ab7080620520e8c1d10c45225e41d8c388c371c84279861b0b1e225a08ac1730229226e0a68c388f671ecc2e548999206242424388da82b3189c0ac4897801e)) (q (ReplayFast.packedGroup 6 0x17da04cc2e7039e074c367852106622e2418683c50be6026432841d3839e0b9c26c84d706620f041e58377061a17cc1d2844d0f321bbc3e4841d03a6130c1758c7f0059074e26c84d71ab102660e987850e72026425b4259874a1e4c57a42098eb614da0e7c2e7039e0f241e883cf0a160c3436785f30756115c3c3877b04072da425b41cfa4a2137426c83c907ee29842cd83d1235101ae0e790c70b9d003650383fb015e28dc006806b03de465c24e833f0eca07cc12081f712d61f7c536839514d612245378575176101ae1ca8b851d4a07dc295806b06722134287857523fd01ae2958b851d4a07cc0fb833f00d6465c2ba82dc80d717842ee8507170a3a940f9833f0fbe1ab42d78b6105ba221405089f305fe3d9452482591485003605783fb146e1f7c58582f1041207cc0068a6d048212745d8400d8c6e046403582f1041207cc16287df0406297c178914f24520bbc0068f7505163e5a101c2f1041207cc1208202858b09047bd420985e20822120ca43058a25aa035c30700d60904050406b867e3ef42218307018601ac050c31514e101ae0ea80bf0142307c59b80fd00d5110e18984ac84831eac24e867c8227185c0894209817e1eac104824087f70fec51b40e186b200ec01f80e087f729440ec8b0b224904b630e85af21ba0e0c1fd812d073e0572074d1ed0a8a03a2220c8730886392422080d08cbb07bc34e88fc85430a8475080d088b7393c76582931f95018632e806101a209ec033406184fa0182221c8730886116c7e0465582320cda074c0e90ca9000e074800286b303a41ac467181d221b212ac0e904a911e607484788c9b03a432640bb81d202ea178c0e905e1050e0748142855b03a4156408f81d2023a158c0e9056115d607485748cb703a443f452581d21492304c0e90f411736074865a81fb03a407e42bf81d20afa2b5c0e90ad504ae074812a886b03a421a45cb81d21b322e0c0e90b99141607487d288f703a4338447381d21822089c0e9022510be07485c080b303a402c43e981d20fa21ddc0e907750e8607483a0873f03a41cf435d81d20d721a1c0e906850c66074831885db03a4176422d81d208b20dbc0e9036d03c607480f081d703a407540e381d2038a209c2b50a1d0e5e13782871cb90cf614480d0820304048be404781d2011a19cc84d232d0ade0748caf019a0d6212dc6af000908265858208802b005412d82b681bf037c43d4115a4b222cc08a43379cfe39ec71483371b0e2b7419b83391d02361c71485b70e661bb458184ef0ff50cee35591df19a50cde71483371cea0ce47408e7b067a0efc1e68e791bb22c243f8878707220cec64f433d9cf639f419b8e7509ca0e4473b83391d0216dc7148b0715e637643f683c30f5a10bc73c400d9cf60ce47408b0b1b0e38a472080e5122e003473a8555078639e219cce7b1c820ce41e883c50796376473c8e750062035403f809b0e1a1e145808e7e86770f8473b433986720cec58589a086770ce47208e7d1cf60cec6c383911cee07bc1e783c11bb239e40cdc3f301aa066a19dc0d7079e063c25689030976241219cce75066f245c714426d96160e4403a424581d2104a10cc28104da0a0c71241b59f6e37cc7618f53005e147c2df41a78a3e14647e3419da3de0e5a074c5cb01d2067410c81ed036a1afc19e8337048a083492b8b0b08e62374486847b121d03a638880e90a0a31f2074cbd501d20ce45b2802f18e21e8c39886e9034e31440ce821903da0cec19b852b18d60b6c92b88708a0b2f545a386a48673086463880e916ca18ac27b41a786720cec2828c4f182214146278b47034e2e5a282c26f17a9069e1458c7c833b069c0ce8bd4834f069c35c86b10d7e0cdc2e5850511391c465cb871116be31f41498bd48e23313c13d8bd48e03155c32b416582ca12b2151c43705451b561f783d88c27184c91f82948d9303141fa416b859a1fe20b2c1651d02377c0b58ea28d87171c47d4169a07e0f3482d41658d8605a40b28e208d87384c0b3905a8d672c2c03c44919eea124c75d8491050e267c72040018a62301c00487e50002305232ac50f0caa0e8434c46af81d21b5209ac507026902860ea80a080cb03a4032439596160e6a0d8c0e9036107265858394838f0b540024199833207220e0c1c70381108e0bc80e90845196e3648212847708ec109463d86761d7a27ac6af042512f64178212826b143409a40a183ca028225cd2cb0fad053e183814e81df149c077441388260892259c043217912765858f3e839702fc32d41c583960c4c38f81c4880312b424e8a71097a29aa1c3c29320e1085e0a68387097212cc10b8adf08022c42068c0d110aa3a3a271c7e50dd2432a068c0d109ea363a068ce511d5203446f083cf1d563a7c7198add0e6a1fd4578863c81a33aa404b80d100be138c74f80e50b7a241a271c6b310aa37847478e511d5238cc28c8e9f0b8e138c1e08e948d6721548618e8e8d5714642db869ba1a209aa27ace5109ea1f943748ea910aa3a3c1c88e910a623a7c719890104a6378486583e10c7b0f0c74a44f59d52215474783911d2214c474f8e3309ea39421b1c26f00cd0c2e06988108327063c0c942f390a212b2108c1ad034a06220eec58b10560772001c02300061dbc474836283a32a3c57e41b988960bca0d7c1810d35) (ReplayFast.packedGroup 6 0x31ac236878e80731f8401c85c7100900e62688cf1007207bc332816107b2456c0da403989a21ad435d80590fc2003c8a08cf1018a16a430682dd147607cc01c8ac7025e208c1b240c588ca05f40bb87e1018e0834062822e818f11940be87e102ee06dc1dd87e10072003c052876f117103161068a99068618f2059c0b30e063af2059c0370066390a046c133029e227c711405989a202cc2c68059011a1f84062914111fa14ba02cc0590167023406340598fc203140468cbd001e032409591d701661a240b9817b0cfe082c109847b00b206a401d81490742163c300841281670234059412b8cb20c7c34b8d72819303143f091410256023465e800f0e46082c2c3868902e605ec33f86090d8211ea062c08d197a357c04680c50aa2023406281ef2282260c7c28cbd0b5e16943f08f7b127617d40a640c589a2023406280c79ae61b640fe40c5818e03143f0800f0b1e19343c740c7818a17043f0800f02c5031604684d1016720240598d72811b074c0c280c9018e03140468cbd228213442cc8189034a2f7c123418983122f7c17a41d38fc204ac064914111fa061418f80c7011a19940b084d108aa0f648ad883b03690616064831f011a1a2433f81850d760ab40a580c902560c7c0628cbd0fc245044408bdf11f90616064812b0b1e19fc3f091410d1222742e0808d0d220c7c06280750782133c61c83c1030a05340a5891d088106161bb800f0c6248a411086010c4a008c16e825f029504ae2c68f1908110326063808d06f5031e04687e1228203240e9831f030a04ac0638823040623f4065880508924702101c1d3063e031c0c280c9011a1f844118441112d031e046814b0256032404687e1228223f406580c68257074c06480c5011a32f43f0914102560b7415586a30295074e098832a8193163436d869519ca1712062c0c50fc2186a063c8051015031627984d122ed023604680c509e60234268811d07ba450416e854f06c903163ac8692811b074c0468043079616341e783c1018e03146b9869712621f3a063c0430fc245040b0865d04060314406888c818b05ec1ac408d83a614a41e58043197a1f8400791410b1a161c1e783c121520c7c344867f011a031c30080c9070a031427f80fb107210bc42c40c7811a14a402180c684073ee47618df31f56148c33140c7834a003c49882b7018e081c11f81f7085e28ea0e9c7e100e9023604683e2835f00fc0bc835882931f8400786c082631f841c5411d82fe06ba076d0351dc609f47e840c18782170a05ec6a90db627ca05dc48911b5026604c80bd090a24143ef810d02c207bc08c848715060b5c11c88870f560cdc1f2832d064602ec32c8472817b25c425d82bd11b61f7c4b986d3116e1f643bb834512ce029e16b8d72813325542428a0a80cb015c36f85fd0fbe003c2bc40578ea2014e3ef838a809f10e47c7402d896e00b402784531afa1942027c04f05c61b3c01680c109b6135c1e685f3089e0e4433a813b091a1ee41e783c30f0e0c446b8830c805b00b40298149009e0b8a029c0ed005a030407d805300ca05e46e84053818202642ef916300a6003c07d803f009e0214011805705c5019606080a703560192053c0c10132177c8b1804f09ae038c23586fb1a16112c535405381f600fc85e805302e205e405380bd0262038a076c02d096e047406084d909b6353c21c80ec823b12dc17584391af903b65b4877b0f62107c076872e809f013c3678651246a1ba43bd8bd1096d013e0608651246a0f3c1e1878b0622013c18641118a4e1a042c383e90a1d03060608917096d030608e83310d9e00b40e980c10be6059c04c852b09ba136426d84d706ee278443189f513e20eb4045865e818300b426e84d7018227840888ad081830efc04c852b0406469c1c180c107e61d2400785df0c61080e01684db09ae2bbc4f8810d1359074e016809903a617cc101867504360bac26885388407026426e84d909b6135c1c884cd09a22b7c58285390f79074e0b082030cea194410487c503a50826374923507220b8a101c02d089e135c09d89a4823b0cc408e81498d9e0e4433a8651029217cc25b811902c2074c1a087ca82930f2c1df8311061a35c43ce873915ba12da08ec2e30d9e194491a878d0f161bbc3e48797074a0c341df85f3023a05840e9411d8086136426d84b306fe0474175853701da05220e9c09909b2135c26184c5086e199429c82ea839f145c1b8404f8f2e35c2026c04f009a108a04cc1cf05ce0cc40e9809904060bac10486cf08ba1bec0164209839e0cc41e681d284071114101409983a6073c198809904070f34367409983a60b9c04c83110a36073c19884b7006e0dc43bd87871ae20f1c18641d385ce026418885f303a60824367837d0f921e041014209839e0cc42f981d301320c4417383c3153a0c320e9c09906220b9c334851b039e0cc422b86cf0ca20f0c18685770b721bd20e7c2e701320c440e785f3096e0b14175844d06fa1f243fb828f045209f4254850b08ea14da0e7c2e701320c4416282eb096e074c36781cf04120c320e7c51b09ba073c12c41d3877e074c186420984fa08220e9c4dd193e1e7438682c505d600bc149929b03a600b2162c2c50d9e0bfc18684c1077e17ca17fc4dd193e1e64377843b08390b1601883b283a7058425941cf8a36)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4294927d0782116411c86d7117104d611b8075008601741cc87bf001e0f940ee927d0c4222e2045c1a3036642ac078405d846e01d41368529026a11645608d17032a022c0df8a09041a13d425e805d0dca0ac2045c23700ea0f040078529026a116402182390e5a0f540459171116a35ca09ac23700ea010c29485850f7e04d465788750856046a09ac585046e01d41368239008614a41e0823f041a017409a91830f6615f41fb8415034a15cc05e818d023104d6007820d0a86143c3df8931026908fe11f8647189508fe11b80750b0a14a450485e50f4e0b6a11cc38b046f02ac010422f89a21a44345885684532e4c08c819a844304645c987e70335086e15e81fd16cd0826142828301a101b60368466805700dc0154155806a00cc600410382060552101c28d051e03420fec28906c5026665e807507960f3c2008203013207f416b88451131080e03a84ad03de32f41e5820302321ff416b83d710522bec3ed420383de23f48dd8cb4813301d41e78099120607f4422409980ea0f041fb84ad03de15c415e81fd108a23fc48580990ce620142f891bb121107f60f780750a520f9412183e708b107a611b824b14d507560a684871245074e70f802f210e1e8c39986ed211216e428f869a83970db424c808c836f16142a341a98a3e198a0cdc1a91cca066c71f41b58d0203aa0d4c9171c4d066e0d48d851cd639bc1c88b0b1cce06d473883cf0782375c73481ef033506d62de8af325ca1fb473487ad077e0f0c7368dd709ca1f1a0d4c1a91cde39ac06b805f0b7a06bc10986c2835f2e1465e41a99cde39ac06b85bd079e0f046eb8e6900fe0a5430987070dda1ea427584890815067e06b8d0e8317046406841898c7203242fd85fd10990616147827882ef0af40bb86eb0fcd05de15e87df001e171c0bb85070a8d05de3ef800f057a1cf20b2c6790d0603aa0a7c5d703da09720a4c62d15e1044e2c78587022502be2d485ad045602bc2a886170a4e12ba018c0310a3a1cdc39a870b0f061fd41748373097e31da08fc4a5023e132c2c04133808617841bf84d10e8504c6068806704e20182070c11903aa0382082c15d0bbe2e6a07ec54b089e390a077c18f02c903360148c1281830a1c19e408f8f221e2c39c8797074d010604492408037004489f801b0bfa023a00dc0110082178432c87dd039609a400f91dd00360992047cb0b01090106020849d00221a645858610810b429c16f405b811e09fa020c6d92489006e34f88b880231a3c346801b00822c2c00883dc80830e6c00dc5e10d1e1a14346867b0a560104302805b16a2099c88a88b500362c2c29585e103d2157423985a70731016e3ef85e10c0a07a4119884d00b6438c50480658c0a187c16a85ea80b7041441185b307d610ca020c0110d1e17840f4852b008209a41328997003e181404283d8808b0ebc21440418bc214ac34280410192181431c805a80831784020801b003e0c74295803903d2213431880cd03b603f2020c5e10a560044347868503d20f64020859f0181010634780110bc2099c1ec80410a56310c01c81e9008a07bc3188065023e12cc09840458d1e1784133852b0d0a19ec0f482330a021982020c52b0022178434786850cf607a402281a900810116177852b00221a1433d85e103d201141f486270a8a07bc2cf86310cca20146f98fb71d861c047a940458bc214ac008868f03d2010628783b707b100462f08039015a099c342867b03d2004402085fd100d010600885e112d21812008c041007202b4008868f03d20f4c022839a808300e407780ad1ba21784133831d05de1a1433d81e90a560f0c02083df10fa2274098cb93100a391a077c0390bc202b413440858d0a19ec11988650ec501962f081e907ba256c295863080b31f7c007859e808f08ac057884c8027004c4374039997a03bc03281af00ca03bc099805900721a343f09141010a011c3f3858d0cba1252023c5fb008e082a042c13101dd01960a480ef00b200e4346868b0fc206940c58085007e161c29386770d02003c15b883d00ca03aa0a4c05900721f840a48d7281df016401c868d0d1642a4077814f0d761a743f0805900721a2c346818f029e45040bb417d8416084c028820482ef176c35d85270cee1a040bb8605195e082c119820482ef003c31c86c105b9053e02c814f02b317ec6b9414f80b200e433b868101d60e84346868b031e03bc8f8899f2156149c3f0800f2282143c29e820b041a498c16e927f116a22e2077c05900721a3434590ab031e149c3f0800f0ac6053c2f090ad01f213ec077860f25ae14f403a82b8829f00e42b18c1f1262089a0a4c5270cee1a040078587110904c609880388267016401c85270cee1a043f0800f228249442cd8563110a307c2f084fb03ee05648a8402d805a1c9a097c02d0e5504ae016819e81931a1433d80ea8073032402c80390fc235cc00784730ca622e2064cd73018f1b6402dc05b11710316109820d08e6209a01cc0590fc2003c01c806590ca35ca01cc03900b2084c0628065007207bc8a087e7174d01963f080c703de0164032880509cd031e01c81ef0d6a1ab402c87e1001e450433281610416084c0d484d119e22c6c0628aa1018e1f9c2fd85830bfa213489183da818f3ddc7c18f4f1bda193c2df40c58d5a1aec29586450722) (ReplayFast.packedGroup 6 0x5c40bc825b017e1732029c93102fe018c029825b05e1014e123803f24fa046c556817f02f20d6416a8053258e06040b882bd0332092c08e814d098e032c423809f09ca24341a48aa715de1dc43ae884121ea0c04557411d8496091c01f927d02fe05e41ac8053258e06040b88451079e047412c8841131608e406584bd187e167212cc01d10820c04527424b82fe00fc963853e848f00fc93e84110f1e05fc01f85890835014e02985c68473085c26340a5814a1dba0decd89037907ee0fd865a804b00942df41f5804607d42f4409181220bf20dbc6d9036d079e11c8212830b06148524115848e045204bc1e7012d08261048406819b004424c401f806e033200ac01f0029091e006876682931f7c0a442438a2e34fa11fc427094508e6908835a838b0b240e2423783ce15d2115c27305163892110c32500720c8a10dc25317e60f8427141c388a6066a09ac517026906e60dc8fbb08723e7a072c3cb00b901c60728a2b00e106f62e98dc28193192489d40c5818a032206cc0d903fa144476640e3848e0abc07141b78bfa22120d8c03b197a08340d8804310f106c601d855c817720546158d430176093c2448960831b0dd41c9418b83fa134a0b7c16f006e00bc70b416f8dfa3bda0b6c98b104214220b4c11900721bc2076c21b01d905262d285a3130d050e5c9818a814f32f4053800d027b04541288485238104565eb8972821b050c41b40e1814e32f2006ccbd03de2edc3d580e1001a0f94382400d81c200345d68039044103860f79197197a1eac0fb8629001a2c2c10982f1012f15ac44a400d9ae600344bb8cbd24be07bc5858b5901ca0c5c04b88b912e203848fb880081c312b45c9816e801b02fc070822b001a12745858b59095a043461a87df11050376527849081272a2c5cc408b87e61b2407c88388113147c24d4079831e0bca026c0dd009a0f2c1e78391007a35cc045829a809b007403c804d02da3792026c093009a00f406e801d0722018c1e181b10c7e171c08a8089084a13b442341158c7e144c3a3813d0af618d406ac47d0fe5024e03c804d003a0e441b48ef32036411c8298e1302d2146431a8c07078613943f6904b0f5a0f8431f840480f3013406e801d072200f406a80791dda410c08a809281ab3bcc80d826f258e3f8a03cc04d07222c2c2db85c7120e035475d8b071f1101365859051009a384431f85c716963e4a026c01d20323bc401e80dd009a01bc08c80a509fe09bc7f0404d961600f48b6804d00f104f680a901b20324044972901281bb007406e84f10a56491400e812e81bb0cdc00e839100c630b406e8237027a0f3c1e083f3036e06f209ec391003a0cdc11b80dd007a190c295914d185a2c2c933814907860fcc0c68039236a01b410b813d202d052661692670c86018c1ec8149037a0fe443383af035a06cc43587d50bd506f60c78337031b2c2c1da818d0299052611b833681bb00743218c2d066e0e4458583cb079a0efc93383f3037a133406e8069238a05240e182379dda0a1c80a41c3887a05320dec1bd066d007600e8119038506f61e581bc838700745c98336837b18fc2e385e2830f14142c8401d87ca00e40c381bd0b8e00720dec3cf00ba063a00ec187003a0e4431f81bd168a01a442341bd8c7e00741c881bc830f00e400e839116160f2c31f85c7000a0b5c0e18187037b49fc0de41c38a7206f60ae8846830f0cdc2e3836d187e0c8412383cd030d00761c881bd003a1e3a0dec03d0722018c0de927f126213b43c741bd8722018c0de852b23fe31ac0dfc4790f1d06d61da818d821a01b20a4ce0f20b2415c822904d029241220b6ce131c22380428c816d0722383470586350b6e001c000833708be11841448e0f19a238520b6c9171c1104be19b8933050e09c47684115a02a18d482840b7816e0e0476181151f72139c29580b71c8e1d14091c5e10022181a08acc31016f3ed405b862b0c5e3ee4084c1dd0c0502de05b812f1ed102de08a810907963ecc0c68ec31f6a146413e8fb9079e0f046f98fab00fe048c39887330f0e1ec437680b70a9a3ec42778b8d24f1048e761811502120f3c6f9802f0f463ed2084c109024604be0dd8114821304542f78fb71d863ed428c8109025e3ecc1e68133077e37cc7b48fab037e01fc2aa86630a92195c13581c30d9609d40b6412f822a010c09781b503bb00e408c41b5822a14ac30385dd0956180c761826f04ea3dec7c684730a56181c2ee850d0de214e402192d7195e0464498822d0a1205fc36a91d2822b04540c6cec3036a3e6c3d7844b08723ecc7d8818d036a1ebc7cd84391f62112c5c08fb2837f3eac7db8df319a601fc26f41b5836a3ee4226843b1f663ec41df8fab1d863ed428c86fb096637cc0b08662836b06d47d881910a7106d67da8ec30a3210dc7d983cd077e37cc7d5925b0cc5064601c84b2831b19bc7d58fb70aaa49e42478bd10ef61e1c1d4807f0df637ca0acc52b18d504be9638f68822b3e6c5d08ec2810704bc3a6823480ab163c007805502b210a41e0807480ab1a34915868d0b0e020c2fd80548107163c2c3800f0c62143c0c8818c80ab496447e868b022a163c2f09149036a0fd432f81b3056601540418a4b0ea906d61e0803900ea088403a922a831b19dc0da41358dce48240e7405d846e003c03a804300ba)) (q (ReplayFast.packedGroup 6 0x3847848f0f06be10ec2e8843f25761fac2aa87e31e0617e41df8f0a81c301ec078862f01ce02dc2e38b290b72038488384f71c3903c607380091816057a073c0090006034203dc009210e3c340bc807a81a3190c319820b141d005e8438289205d002602192c70a9e0024068801681cb2d8c05b40d1857a3ac47698f09053a07c477f83910ec100262a78043258e002400b80d10722039428c86e70fca09bc3748ffd04623fc2068c2bd0ec1005e2a7852b00864b1c07b811924da05a496b8017126205fc08f816b045a28243c780390c0e177407380d10722083a073c00308e60f641f7895a8013153c29580431e8a039c79a800301ee49b408c816925ae005c498811f003a05ac1168de907b2108401783bd00120fb451140e780864b1c1378f3081cb09bc7ff40e184fa4002068cf35205640b47e782a32049012e299804a80df01bc05b8cbd01a2419c0018213203e419407081ef161618d407287fd130607cc51e40e580e62772037c0e5016e32f406890670006084c80f80e103ca07bc8dd80e70a862c2c3218527085e1584037813c81cf18ac77b906520c614c4004828104de05bc81d91071fcd039677b80d120ce000c073901e81c332f406890670006082a068c571016e41942e38b2a817f0924773409b850e09bc72f40998c86260c37986430c66244204bc6f10a8e0f5a029c0531979025600e8dd080f3007408c40778a5e441c06c40758a0e17742f08b1e80c3141c1d786228017002c04d405d82aa38aa00cc5bb1651005602e80190b6a01744b581991206006400a811902162ca44b5806105ae11fc51240619412066c4b58061146e35b403b40618336100c4b580750e9e018403bc47f05822a9203ac0b1049e100c38a813f01b50186207824f0b2e1b842eb81ed177a2e740d183530246103c29587fe802b04644b58b2913d2042c030819b0582289c5538d6d146e07442cb814f023227a44b5810b00c2066c51382c1154e35b451b80b1066a187c57781250dc21d3c0958145028e2abc57b8015222e103c968864b1776159426583ad0b61018616b8a2680330064503405d83ae493c503405785ae11da00cc2d70d89000e030807900ea0f3c00c800300720f2c072821102a2063c02b860312ba32f435b805d05a21b8c0eb84d503f6052a02ec2dd044227cc39280770109015e02e805680f30f0403a405d879601d202bc003197a162c3ef800f0dbe03fc16b80570f7e1adc00c8061007201740c786191799006604a924b0032000c9288061007232f435b807501ca0f2c4ae8d7300f2495c14d409580ea025429480030b4a018401c8cbd012e0b7435081f3034a06cc111882501ca0f3c37b9184812f46340014095a422000a03cd2110dbe0b541024061997a01e4030807d85ae024a030c00300c246ec03a807901ca1f7c2948099065a072a030c07500f203941e781ef0796018203cc58d000732f424e8003016e04f4029c2d700f9004e8d491b50645000e03a849d078214a40078cbd00060f2c1bb801307aa065412a80e50cda0a840a6805307ee02fc1aa857324ad004e03a849d0a52003c65e858700260b5416b86d90072058c39086d1032604640ed813d0b9614940e6403f80aa00fa009c78f000701e403a849d0a52003c00181d3029a0f2c1bb82a100ba106c2c382cc8007127403c800300ea14a400791ff107a351c402400380f201d424e83c10a52003c556815d116a16ac1c181ab034606cc0a683cb06ee0f3c001801301e20254150809708b101e603a849d078214a42a783cb079e034412a85df0d1a01e2068c07501a232f424e83cb05ae04f40e980e10299034603a854f093a05640e98923029a17d4068810f00d9038603a8455032203820e9c38300a501e60078623100a01e20e6c36d011a128412a41c18ac609120dbc3890cb21e7a0ccc1c1039a1bfa0c9c677036d05f636c8b7e81c301d4072825508a901ce070807282870b5c65e40938c06024a03ec0a7017501ce03991210dc235ca039ccbd034a01cc24e800f00fa050c2c285470c05050e2938b2f057e199c3708a2d02f901f60eb80730c86024a039c49d001e00e42c7858700e648ac36e867f00fa046429781ef0452198416140938126050a037c6e1000a448403781a507261914616880e80fb1b8403e418b8d520d4207ec54b01fa3e7a0c0c5bd09d505e60d892c680eb127403a404f809e3e1a0b8c03b0d6619c4410415f9e22074c05b40379e3600dc81c828702be034201bcb0b001e00dc0b88f4b040e008a01bd073006e3f2c1f28f4b212214cc129908882e30e4483d9091026242240bc80d11f962fcc3f286e90a9e05c20bcd091072241ec29890890066094c7e54171846242320afc1fd0376245c83941318a3e45a208ec59703fd037e49588ed096224a205fc0df0e2d0296269818b184d0186196819280a700fc1c9405180c204c4144822a807f14a41e083f303de345c1e580390232115444b40238b42057c01e805100450076123801d02fe2e7a00ec24702fe018c01f801d014a49f445a401d9412091c0c08179007e49f41ac893102362ab40298039099602fc08e838b003a0e4c3848998803b00fc963817f0a5600740a98a4e823b091c0bc803f06b2014c01c84cb24fa046c556811d225e0e6208ec24702f2014c01c84cb02e2173205fc17f00c6) (ReplayFast.packedGroup 6 0x89c7a88b9f149d018600a8a5080ab000c1178416804f378c7648ebd004e3afa006c05100aa00340398122801b01540288073001a121408a4055816e014409a8d73016e00fc028805500c206e40a640618006190c001822f012d015603980b7007e01440018055045e0f141ea83f7185a0fcc8fb874122c610b48af8431034a06cc266829703824a9c130839b06520a7c07b40558006190c0288527057e015459f85df0ac20184336405580a217ec33b811100a903a648b8e8a80bb30d402e8e4c80d31874034812b035628842538104812b03e404a401795ba477c00b405d82ae02da015c46501d1007e015801f00b905e637c882d066d05de13a8e5682e3069c64640dd952a30ea007c00f18bd003600680dc82df00340da40d1801e0342030c00f00c1025e007809680a700340294015801a005206fc00d01bd05b600781f4804700340078022827b003409e416b801a12d205dc00d01750116007804482cb00344454163801a075202ac00d00a9010600680408273003409c415f801a15620aec00f031103a600780e88223003c0884159801a0cca0aac00f08f10546006889c829f00341fe414d801a20ea0a5c00d0fb5052600782cc815b00340564145801e10a20a0c00d243904fe00683b4826f003c3fc4135801a2012098c00d11f904be00785d88257003c3294125801e21aa091c00d2381047e0078f16822f003c64d4113801e18c2087c00d248104260069218820f003449140ff801a23d2062c00d121502fe00688fe8153003448f40a3801a23b2042c00d1229018e00688d880430034478401b801a237a007c00f001b1f840318b0b035e00341788021010a0cb433d801b014643bc10687951d4e0312042c1af16160bc43ef912724be36341a684f5086a0672031c119035e2c2c00682f100c60764893925f05a244fc877820d02820bb2031c021035e2c2c00682f100060e541e680630c7603fc31f80be80c706bc5858085072a06bc0108b0b001a08348778d7700c60bc40ac82dd020e07e405440ff8f3e06dc34c400d8fbe003465981c9141102fe3ef85e30ca901de03b84928137182c04d80be81ef013419b8f1d1f263dd47c38453006a04d2027c04f01e903c604580cf009a0cdc07b80f11dba045c77586350a2e00d41b8877d0dda3aec0c08eec81e30cdc07b804d01e20a1c80740f1866e03c404540f781160134001903f1de603c62298d7c819f033c6cb40ed850e0cda067c075011636f4067803f1b7e2cac6d040e580ea2832067c9171b7502ae13d8336801700a4069800b0615006681180191eed0126120896b05822a7a006c00d035e000c07280ec801b03c428f8021035e000c0768b0b0fbe033c05580f7016e00346e38b2b1022012483a857315b503de585820d197903c60d7800301e203dc7a340f1835e000c01080ab1d3a0a348298293211209ec800801b210a2c2c6e480cf01e230a483b40f7835e000c842851916163724067881881e306bc5858573224e2d6419640ed8fbe2ca206ec07304a100fe028849d007d026603a8b288117022c03a905101ba417c01f8099207903762b880d980ea020a05ec13b066d026648b8ef0811712743ef80838c7e2ca203ac0510b8d01c6295812280db0cd404140518b0a1f7c00780030a8e35ca01fccbd000601c40289255007d014602886ad0d76000c32281d500d901461e0888d00a201c42c383cb0782003c29481ad0366463c48e8075072211bc0c3878e80eb161c007800300ea140c0898d7280eb000c007850f070a084c2ff40718a5216440078003100a01841eb86430f1d0146001807100ea014407b8099025d01d6038807503ba0f5a03ac00300ea0e442ae40758796153c03883c10006427c11f849d001e0da4004864301da010c294808b042e161c0df4071800602f484f84fd0b1a180c5ee91bb00e201d40f780dc817b03c42a787bf0d6e1f7c00785290006042406c85ed1786217465e80ff0ffa082c05e84fb03ee32d2084c0430d1a180c08d81192376052411640f1800603dc078812e81ef08640cd828d04ee3b3a078c00300a21a343a8860281cf3ea409b8f2681c316dc59440d18c7218ec295816506321bc4265850e815f148c09840a585a244a2038c003015d005e28990d10a6900260378009002e18ac02180e1002e18cc02183e50149005e021801700e202962a78119195e046c11683991ae6150c556912f040101c6038801701a2039c021811b01f20292073c04301c314ac302854f0c421e3a068c1e50c860e648a6854f00860464936816925ae05b4498817f07b208b41f683bc80e3005c0f2800300e2190c1098a0e80e3000c34680970c05005e00b807107ca05c40688109210e3c440528519059605840bf8e1f0782198c83e40d18c86079c04cc9270d1a0f52038c0170a9e0f94038839102ba22e2038c10902be02940bf82ca802f0f942f78071002e3c32038c3e50bde190c05b80710ae216e42e38a8680e30f942f78643141e07940688f0f0a523b7c05b80a501f2433c165803902ee0f0422c807100e60262068c51507ca0a2481880d115f20f3c70140d18a2a01ee39986ed180e0e44812400980de0024068807b1e8a00247a4862f0a9e3d0421d854f1e8217440018f471e8a49b47a180b70bf216e4240407b80f6002407382a70a6607842a780f10c5e))) (q (q (ReplayFast.packedGroup 6 0xc0435a8003154224c4112800f195e058401380e306ba04b404880431bc63af42648ec08087245c6f881a91f31009e3158caf0366032c45a838f009e009c13a89171ecd00fe29581bb02a500b603a80390c06132c001802d0a56010c11b860706b21b5411e90ba805b000c1ee400180ea02dc0008b29007e118a000c07900010086149804a800301dc39f8643005a00341c8818d000200841ec40458676374a010c075016e041c01e8045076200843c7400180ea00b405b86430e7e00f41b4805f00020e440c683bf020e05142a089b9058e0ad44c1402d805a018c7c082891f91018e03a8213141a02dc01fc03f00a716dc007402d80ea02dc764803f01c2003a009c02d0026014444481b1041100b603a803900a600b465e81ef00c6456485182090262293c07c81b1018605b2031c053005a016603a8cbd014e04f45b780ba80a701d401c805302960594053915880a70db402c80531d99016601c80c5051e06146f180f90aa6364406980b6805b0db4007802d0cd6014e01780f90236010c40b405180ea014c09e404b9f9214bc0018035801e01d407080b6805f0614606802584ea019a007c04b1b4a01447d1800f07223ea2007c04b1b4a01447d18379004a3f2c765800f077e0f3405b8faf1bee0f84017807f05123e0c1f2808f01cd003e0288fa3001e00d42a78fbe806b10347e18379006900960288fa3009636941c88059004a00d47e1402580b23efc0258da500a23e8c00783911f523b2c0ef83bf079a04cc7d78df71ee200bc03f80f3004a3c9c1f2826f1f0501660288fa30a9e003a028cecb00963694007927f04ae3efa025c04b1bee3b2c0d38fc715ba1cdc385800b016d012e007807900be084c0078139181600e48ac87291f2900d605b84e51f523efc21b846100ea2bbc3de8a5e801f1c6c01a845b248e00d422d852b001e4af438d4035806a3b2c72787850e7205c201acfa31c9e00d47e3870f06dd012624b80ce808f070c00c402d9d963aec3358ecc80572b4c097402586be45bc118401980023ddc0128075003201ba012c05120422d3403740218292045a000c01b0042000401080990b6e16ec7c040238b6e03545784001a05e3b7c289802300120e4481280250002117c230859519a240aa012c62b0c6614ac92290988047008c76f819b205e144c0128c8c80473b7c0cd862b0c6614ac011402580f640ba011c471051a03340264021803600348189037004240a47738391204e14c47c189010786381a010c00d206e40c465e8ee70a323e0c92a90270a62086a00dcdb5003636cc01f8db91b6e16dc10980e480370da46ca89171b65005601c800f002a000c65e82d502190056007800d02f9004e08c836c801f004c2ae8143197a17f40078013041a1ed41cc400f8026005400784bd0731003e00a800f001a1b6434c801100360b640408a0880371fbc5044015801e004c00686d90d3205742ae4013802a30b400780150bf617f402c8047002600e408c8005003604c407e401b8bf617f402388690072046402c811300be004c1c88131016e13840b7813f029e38d472280b90389001616b8004802b003400785fb0bfa1b6406384730cf600541c8802b040e008a00ac0c708e600e408c800f002604ac2f38120801f17ec2fe800f002a1a2c34780130072046419b863f161d0056010830f062600e401287690bf617f400a8059008e044c34784ab029e00b400d8992805b00841898025013e00e42fd85fd002a1a3c0098485149a287c032810108d2159c453811f02a9006e4c8801b12f2213c42989890da60412010c025007217ec2fe801500b2011c08986790d1e12ac009855f111e04fc0248021129620fc421806312a2251c0648096804312144ec8a4d0042273c1648065005a2ba2024c953090a27ea016c215020100962fd85fd002a1aec00980390bd60b5c447830f002a28b42fd85fd0d7617ac16b8013004a11a401688a71792065a016c957090a286a012c0150bf617f435d85eb05ae282200ac68f0cf211cc00a86d906a1005601c84430bfa19e436c80eb024a1874119868b0d1e004c2fd80390712040410a856d043e0e340b584ad146a0cbc05f87691482294c52a80b10252051c016806d0f860d82009c0830db2004c00a82330092020c00986d9007203ac30e8473023216d40cd810b12d5004e2fe85fb0226003404186d901ee12ac34c8307002a011c02c855b165228dc2c986bb007217bc332876914be29ac369806900260d1c08e824d01461dd43b685130162207438a912b01b6009411a4013860e12ac8cf87750ed617ac02580df0152479c1ce801280970af48cf876d22561dd438a87710eae2654058881d0ef2175c0b3804b053101a62fd85fd00b22ca453580f7095600540238a370226003401c8665010a1dcc559809d106a173c1ce837900d20be207bc0150bf617f402380590ab62ca451b81130b2600e4315866501ee1da452f8a6b223a056404e91551b322acc41a85cf0a26155460391d10afd03de00a803901ee110c4ea41058c9213a207bc5fb0bfa016418980608107020c00ac0750029020e01c86590cf603dc8ba86770d6a1f4404140f7823205e204bc039067e003436c8485012e447425590b4812f0c241898948801f014400740918916024202ac0550b91011627c8507008901ce01c81690c06) (ReplayFast.packedGroup 6 0x2b6c1b3836a8027000c0078017002a004a00bc0011949005600880010a3e334c39b870b00162b6a009c00107fd003e028800f000a00b405b400f8006000400a8013001e009c15d400f800200140468b79007e003c00f801d17de006c39985b90dda005a009c0150006000400280190026009c017800700920f3456e853f0c7e131c39b80d709ca14ea00ec2750155006e0008fe3051a397a00bc4eb1196005a00cc0150006000400c8027005e001c0258fe304fa418200cc015000a000c000808d16f200ac02581ef01de034451d4015800a0e6c009836900060194004401380060264032805d016e004c09d80428027000400280411b15004600080051901003e0008005019e0a3413a8d82800f00041478024800332f40078007000a084c10686a7000600440098015012a000200ac34d0696007425c4013800a084c00180150026036200ac00f000a084c35386bd041a0d341a580390971004629580710021003e65e800f000e001410980030032025400d8001800e02bc00080050406033c00a819f0521006600780070036001c00282130006003c04c8013011606ec1b685b90d0d003e00380050426000c00c80710046003a00cc1bb000d003e0028213041a0aa40018d79008e1cc4866822100320b84028800f004238e46488dd2803714ac008401985de098a00ac0bd019d004692280152579001e1cd800580be001400880070036001c00c8011000a01e484f40198022001402f8019000e006e013927f00360a04137804d1fba095c7ec40198022001484f802f0006004c045804b006e09f47f1401185ca001e0028007001a0134146803a800f0014003808b051a03a2003c061001a001402b805f0036001c025800d122e3a32003caa1000a017c019828d191a1cdc39987830dda03c42dc80e51676081c79b8453039d001602f800506d200340038031001200d4013801904de004201ac007181600140038369001200d401e8069000a001c018800d03c600da01ec007000a0da4004800d00c900d60028369000e0024018800d001e2d5c19d8832806300f49634007800a00340188071000e2b6c01d800d04f6004684d8098800f0014018801100e200d41c8800d000e00ee02e8098806b003401a83b8800f09ec01985190f461ccc376803b0b7203940038b3b040e3cba01dd00117e63fd2018c005001a00c4011c023000100c600680310047008c04c4031801a003c2318021008a02da011c0dd052630d2008c005001a0da402f801904de0a1c0088055013618d4238833b004637541e18e588023001402f8369003201c40604005802200ec0188027000a2e849368446800b003400280110062013c01383a307ca016c60580590f82018c13e8e1920e22be42dc85d480c7019c3178fea80b70bdc01b405980b209f470c907109ee3cf2027c027103500c648b800500be006c137801124fe00c40068fed00b6057c7ac85571fd618d42dc804e80b7001402f801b04de004493f8031001a01aa018cf6704ae3daa008c005001a004448b86410096217a008c2d3000b0b9448b8063000a003402f801b050e3a34031804b1d15001602d80110c06071c002863b0c72056c018405b801a016c04c406385ca018648b800d001e147c05981eb00c61ccc3768fa1001a0f9478f80611675018e48b806280b7016c2dc8e8d052600da035c05f003209bc7f68dfb1fd618d42dc808880c7017c00c82871c8501667f58dfb09ee3cb202bc28101d901561cb82ce807f00fc1468418807f05dc19b402d85ae0e643c78383007e00b2023c0af03d5010613d8daa803b32f400e831b015a011c02a86e1229a2d240208305145a44a424140418082084a02ac0390039011e00e831b063a01f201cc31b063a024a00ec04700ae015400e803900b2180c1b64055a2b2011e02a804702120504043818b0605011e02a84f100aa0d445c186a9008d015605682d11ba201441b691290119011e056804700a20b448948dd10119011e0238039069e06841818bc11345011e061810f042500e601c8047063a19640068713079a1852023c31d00aa1b740568b4f014a0d4200dc01b00be00640238ba11dbe017c00c806b008e3ae42dd80631dc901ae023805f003200345d08ee680d316ec04c404780be011c00c843924fe3b8402f891700310196029809880c3018403740638f1213bc1214061945e3e84029c5bd00a5016e1c38e8a809f035460b404b80ea2caa021c075022900fe03a8162806301d40a8402d80ea1382015c0750261009e08c80390c06050c03a802b02f600b402c80390c06007415e80270442053415281e9140e1b1c16a90ac805701d401c8603005a016400e82bd029a018415280a1095607a445c80f521560fc4015402d8072180c31c8931117200b40d88136805b000c01c86030c7200740168059001e18ec3158caf24fe49e42a780fb0bbe040c01f83db073e127c0188301060602d411d87290add00c64988039149e01cc6f780cf01163aec7c38f9100622b7201fc5df11dd00b603a817b02e6060c02c80390c06007415e8027165208848a586070a5606e493f927901f614b4363826707320b541bc8a0501fe01ac50140278072180c31d8931042a00b40c18073004e42b402d82fb0ad208ca013c02d030608544988073007e00e4301863b02ea05a4265848b24f2)) (q (ReplayFast.packedGroup 3 0xe7648001997a0014109800f00060004093808b004e001a001c0030022004c013800b002e002400a40178002001442d8ba1164a06f2004c0030022004c01383a3005207ac39b87830f9a002c009815f004e004400180010e3a005c1e387190011005e000871d074600a40f587370f5a087400b80090b7629f200bc0d70011005648b8001064d002e0098011004e06c400080050016216c5d0927d0379002e00180110026009c1d18917000a2b640f587370e1600540058008802b00041ab40138022003c000891710bd00460078011004e014400088328023003c00180010772004400b851f00261d2c39a83c30fea) (ReplayFast.packedGroup 0 0x6003400080988007003404c800300a602da000c00116c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26525 : (runProg 6 (evenMask 217) (s26525,get4 s26525 0) p26525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R Z7616 u104 104),(R u1 Z3 1)⟩,⟨Z966,(R (R (R Z5195 u20 20) u22 22) u86 86),Z966,Z966⟩,⟨Z2040,(R (R Z6222 u82 82) u116 116),Z2040,Z2040⟩,⟨(R Z3013 u90 90),Z6971,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4290 u22 22) u86 86),(R Z7822 u104 104),(R u1 Z211 1)⟩,⟨(R u26 Z1299 26),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2252 44),Z6404,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3214,Z7126,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4791 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R (R Z5849 u106 106) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6571,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7261 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z715,(R Z4964 u76 76),Z715,Z715⟩,⟨(R Z1789 u36 36),(R Z6090 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6731 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3637,(R (R Z7509 u88 88) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R Z7649 u116 116),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z5265 u20 20),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,Z6256,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,Z4470,Z275,Z275⟩,⟨Z1356,Z5605,Z1356,Z1356⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7159,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4880,Z512,Z512⟩,⟨Z1542,Z5956,Z1542,Z1542⟩,⟨(R u49 Z2549 49),(R Z6604 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z7313 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5036 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z6126,Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6795 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R (R Z7528 u88 88) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u76 76),Z7696,(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R (R Z5341 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z6311,Z2142,Z2142⟩,⟨(R Z3120 u108 108),(R Z7084 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4657 u106 106) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1397 26),(R Z5736 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2369 u38 38),Z6495,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,Z4902,Z586,Z586⟩,⟨Z1617,Z6008,Z1617,Z1617⟩,⟨(R u113 Z2635 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z7377 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5073 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),Z6162,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2884,Z6842,Z2884,Z2884⟩,⟨Z3733,(R Z7556 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,Z4170,Z7732,Z152⟩,⟨Z1280,(R (R Z5392 u22 22) u86 86),Z1280,Z1280⟩,⟨(R u44 Z2191 44),(R Z6372 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4743 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7232 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,(R (R (R Z4937 u22 22) u76 76) u86 86),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6040,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6695,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,Z7445,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5168 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R Z6190 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z6900,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,(R Z7585 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3843,(R Z7630 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5202 u20 20) u22 22) u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),(R Z6228 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6982,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7832 u104 104),(R u65 Z226 65)⟩,⟨(R u26 Z1303 26),(R (R Z5416 u22 22) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 Z2261 44),Z6411,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3218,Z7133,Z3218,Z3218⟩⟩,⟨⟨Z459,(R (R Z4797 u22 22) u86 86),Z459,Z459⟩,⟨(R u26 Z1501 26),Z5855,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2536 113),Z6580,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z7272 u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z719,(R Z4991 u76 76),Z719,Z719⟩,⟨(R u100 Z1799 100),Z6099,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2790,Z6738,Z2790,Z2790⟩,⟨Z3644,(R Z7513 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u76 76),Z7665,(R u1 Z38 1)⟩,⟨Z1075,(R (R Z5295 u20 20) u106 106),Z1075,Z1075⟩,⟨Z2122,(R Z6268 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z7042 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4506,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1369,(R Z5639 u112 112),Z1369,Z1369⟩,⟨Z2347,Z6444,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7171 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4884 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1550 u86 86),Z5968,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2573 113),(R Z6618 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,(R Z7319 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5040 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z6132,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),Z6808,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3690,(R Z7537 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7706,(R u1 Z92 1)⟩,⟨Z1181,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1181,Z1181⟩,⟨Z2146,(R Z6338 u116 116),Z2146,Z2146⟩,⟨Z3124,(R Z7089 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4678 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1406 26),(R Z5748 u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2374 u38 38),(R Z6507 u104 104),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3265 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4909 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1631,(R Z6019 u116 116),Z1631,Z1631⟩,⟨(R Z2669 u20 20),(R Z6651 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3525,(R Z7382 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1960 102),Z6167,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6867 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3746,(R (R Z7565 u88 88) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4190 u20 20) u22 22) u86 86),Z7755,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1286 u90 90),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R Z6378 u88 88),Z2229,Z2229⟩,⟨Z3194,Z7110,Z3194,Z3194⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4750 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1467,Z5835,Z1467,Z1467⟩,⟨Z2478,Z6547,Z2478,Z2478⟩,⟨Z3318,(R Z7237 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z690,(R (R (R Z4944 u22 22) u76 76) u86 86),Z690,Z690⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R Z6702 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R (R Z7494 u88 88) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5174 u106 106) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,(R Z6196 u82 82),Z2003,Z2003⟩,⟨(R u113 Z2956 113),(R Z6925 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3795,Z7593,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7634,(R u65 Z19 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5207 u20 20) u22 22) u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2086,Z6234,Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R Z6989 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4310 u22 22) u86 86),(R Z7852 u116 116),(R u65 Z238 65)⟩,⟨(R u26 Z1307 26),Z5462,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2300,Z6418,Z2300,Z2300⟩,⟨Z3223,Z7144,Z3223,Z3223⟩⟩,⟨⟨(R u26 Z478 26),Z4811,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1507 26),(R Z5863 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,(R Z6591 u116 116),Z2541,Z2541⟩,⟨Z3394,(R (R Z7277 u82 82) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z723,(R (R Z5008 u76 76) u112 112),Z723,Z723⟩,⟨(R u100 Z1848 100),Z6106,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2801 u86 86),(R (R Z6750 u82 82) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3651,(R Z7518 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R Z7671 u104 104),(R u1 Z42 1)⟩,⟨Z1141,(R (R Z5314 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R Z6283 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R Z7051 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4630,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R Z5694 u112 112),Z1376,Z1376⟩,⟨Z2352,Z6452,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4890 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5988,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6624,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7325 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R Z5045 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),(R Z6144 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,Z6817,Z2855,Z2855⟩,⟨Z3697,(R (R Z7546 u88 88) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u76 76),(R (R Z7715 u104 104) u116 116),(R u65 Z117 65)⟩,⟨Z1202,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1202,Z1202⟩,⟨(R u44 Z2150 44),(R Z6354 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3140 63),(R Z7094 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,Z4698,Z365,Z365⟩,⟨Z1425,(R (R Z5819 u106 106) u112 112),Z1425,Z1425⟩,⟨(R u102 Z2394 102),Z6518,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R Z7216 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4917 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1654 u88 88),Z6024,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6664 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3543,(R Z7400 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z5127,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1970 102),(R Z6174 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2920 49),(R Z6884 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z7574,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z179,(R Z4230 u20 20),(R Z7767 u116 116),Z179⟩,⟨(R u26 Z1291 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2238 u108 108),(R (R Z6390 u88 88) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,Z7116,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R Z4764 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,(R Z5840 u106 106),Z1479,Z1479⟩,⟨(R u49 Z2516 49),(R Z6558 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R (R Z7245 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z702,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z702,Z702⟩,⟨(R Z1736 u36 36),Z6064,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,(R Z6707 u116 116),Z2753,Z2753⟩,⟨Z3616,(R Z7499 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z941 u20 20),(R Z5179 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2022,(R Z6204 u82 82),Z2022,Z2022⟩,⟨Z2977,(R Z6949 u88 88),Z2977,Z2977⟩,⟨Z3810,(R Z7598 u104 104),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7640 u116 116),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R (R Z5243 u20 20) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,Z6244,Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z7000,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4446,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1314 26),Z5496,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2313,(R Z6424 u104 104),Z2313,Z2313⟩,⟨Z3227,(R Z7154 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4855 u112 112),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1519 26),(R Z5870 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2545 49),Z6598,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7291 u82 82) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R Z5030 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6116 u88 88),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2820 63),(R Z6754 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3666,(R Z7523 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4034 u112 112),Z7687,(R u65 Z62 65)⟩,⟨Z1167,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1167,Z1167⟩,⟨(R u44 Z2138 44),Z6292,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3101,(R Z7068 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),Z4646,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R Z5732 u106 106),Z1392,Z1392⟩,⟨Z2360,(R Z6483 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4897,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5999,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6632 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7352,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5052 u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6155,Z1911,Z1911⟩,⟨Z2872,Z6827,Z2872,Z2872⟩,⟨Z3725,(R (R Z7551 u88 88) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4114 u76 76),Z7721,(R u65 Z128 65)⟩,⟨(R u26 Z1236 26),(R (R Z5370 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2154,(R Z6364 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3154 127),Z7099,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z377,(R Z4733 u76 76),Z377,Z377⟩,⟨(R (R Z1441 u76 76) u90 90),Z5823,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6532,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7225 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4929 u20 20) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6032,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),Z6671,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,Z7413,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R Z5144 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6182 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6890,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7578,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4262 u22 22) u86 86),Z7793,(R Z188 u76 76)⟩,⟨(R u26 Z1295 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2245 44),(R Z6395 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3209,Z7120,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R Z4773 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z5845 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R Z7254 u82 82) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z708,(R Z4955 u76 76),Z708,Z708⟩,⟨Z1765,(R Z6076 u104 104),Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z6713,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R Z7503 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z951,Z5186,Z951,Z951⟩,⟨(R Z2028 u104 104),(R Z6210 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2986,(R Z6958 u88 88),Z2986,Z2986⟩,⟨Z3816,(R Z7609 u116 116),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7617 u104 104),(R u1 Z4 1)⟩,⟨Z967,(R (R (R Z5197 u20 20) u22 22) u86 86),Z967,Z967⟩,⟨Z2050,(R (R Z6223 u82 82) u116 116),Z2050,Z2050⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6975 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4292 u22 22) u86 86),(R Z7829 u104 104),(R u1 Z213 1)⟩,⟨(R u26 Z1300 26),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2254 44),Z6406,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3215,Z7127,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R Z5851 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z7265 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z716,(R Z4980 u76 76),Z716,Z716⟩,⟨(R u100 Z1796 100),(R Z6091 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2781,Z6735,Z2781,Z2781⟩,⟨Z3639,(R Z7510 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,Z7650,(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R (R Z5285 u20 20) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,Z6260,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4482,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1361,Z5606,Z1361,Z1361⟩,⟨Z2343,(R Z6438 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z7168,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4881,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5960,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6608,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7314 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5037 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z6128,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6802 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R Z7529 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4051 u76 76),(R Z7698 u104 104),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z6316,Z2143,Z2143⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7085 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4658 u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),(R Z5739 u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2370 u38 38),Z6496,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3261 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R (R Z4904 u20 20) u76 76),Z618,Z618⟩,⟨Z1627,Z6015,Z1627,Z1627⟩,⟨(R u113 Z2636 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z7379 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5076 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),Z6163,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6847,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3735,(R Z7562 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4174 u112 112),(R Z7734 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2192 44),(R (R Z6374 u88 88) u104 104),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4745 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1452,(R Z5832 u112 112),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6543 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7234 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z680,(R (R (R Z4939 u22 22) u76 76) u86 86),Z680,Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6044,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6696,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R Z7489 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5169,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1980,(R Z6192 u82 82),Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,Z7586,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R Z7631 u116 116),(R u1 Z8 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6230 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3018,Z6983,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4302 u22 22) u86 86),Z7839,(R u65 Z227 65)⟩,⟨(R u26 Z1304 26),(R (R Z5417 u22 22) u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6412,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3220,(R Z7134 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4798 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1503,(R Z5857 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6587,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R (R Z7274 u82 82) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z720,(R (R Z4995 u76 76) u106 106),Z720,Z720⟩,⟨(R u100 Z1800 100),Z6100,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2791 102),(R Z6741 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3645,(R Z7514 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R Z7667 u104 104),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5296 u20 20) u106 106),Z1129,Z1129⟩,⟨Z2125,Z6272,Z2125,Z2125⟩,⟨Z3071,(R Z7043 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z288 102),(R Z4526 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1370,(R Z5656 u106 106),Z1370,Z1370⟩,⟨Z2348,Z6446,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7172,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4885 u106 106) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5976 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z6619 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7321,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5041 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6811 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3691,(R (R Z7539 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u76 76),Z7710,(R u1 Z104 1)⟩,⟨Z1190,(R (R Z5358 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u44 Z2147 44),(R Z6340 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3127 63),(R Z7091 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4680 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1407 26),Z5750,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2382 102),(R Z6508 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4910 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1644,(R Z6020 u116 116),Z1644,Z1644⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6652 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3536,Z7397,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5085 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1967 102),Z6168,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6873,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3749,(R Z7566 u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z173,(R Z4202 u20 20),Z7758,Z173⟩,⟨Z1287,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1287,Z1287⟩,⟨Z2230,(R Z6380 u88 88),Z2230,Z2230⟩,⟨Z3195,(R Z7111 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4760,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1470,Z5836,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6548,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7238 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z691,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z691,Z691⟩,⟨(R (R Z1733 u36 36) u38 38),Z6052,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6703 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z7495 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5175 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2015,(R Z6198 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6946 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3797,(R Z7594 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7635,(R u65 Z20 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5211 u20 20),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2089,Z6236,Z2089,Z2089⟩,⟨(R u63 Z3030 63),Z6990,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4426,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1308 26),(R (R Z5490 u106 106) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2302,Z6420,Z2302,Z2302⟩,⟨Z3224,(R Z7149 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z481,Z4851,Z481,Z481⟩,⟨(R u26 Z1512 26),(R Z5864 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2542 49),(R Z6592 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7287 u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z5009 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6108,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2806,(R Z6751 u82 82),Z2806,Z2806⟩,⟨Z3661,(R (R Z7519 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R Z7672 u104 104),(R u1 Z43 1)⟩,⟨Z1142,(R (R Z5315 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z6284 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u44 Z3087 44),(R Z7052 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4634 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,(R Z5725 u106 106),Z1388,Z1388⟩,⟨Z2354,Z6456,Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R Z7191 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4891,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5991,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6627,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7331,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5047 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),Z6146,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,Z6819,Z2859,Z2859⟩,⟨Z3699,(R (R Z7548 u88 88) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4079 u76 76),(R Z7716 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5367 u22 22) u86 86),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2151 44),(R Z6359 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3151 127),Z7095,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R Z4710 u112 112),Z366,Z366⟩,⟨Z1427,(R Z5820 u106 106),Z1427,Z1427⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6524 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3272 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4918 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1655,Z6026,Z1655,Z1655⟩,⟨Z2700,Z6667,Z2700,Z2700⟩,⟨Z3547,(R (R Z7404 u88 88) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z768 15),Z5137,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6176 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6887 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,(R Z7575 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4238 u20 20) u112 112),Z7768,(R u100 Z180 100)⟩,⟨(R u26 Z1292 26),(R (R Z5403 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2240 u108 108),(R (R Z6391 u88 88) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3202,Z7117,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z426 1),Z4765,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1480,(R Z5841 u106 106),Z1480,Z1480⟩,⟨(R u49 Z2517 49),(R Z6559 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R Z7246 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z703,(R (R (R Z4949 u22 22) u76 76) u86 86),Z703,Z703⟩,⟨(R Z1737 u38 38),Z6068,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,(R Z6708 u116 116),Z2755,Z2755⟩,⟨Z3617,(R Z7500 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z948,Z5180,Z948,Z948⟩,⟨(R Z2024 u104 104),(R (R Z6206 u82 82) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u26 Z2978 26),(R (R Z6952 u88 88) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3811,Z7601,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7641,(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R (R Z5254 u20 20) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2102,Z6248,Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R Z7018 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4454 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R Z5504 u112 112),Z1341,Z1341⟩,⟨Z2318,Z6426,Z2318,Z2318⟩,⟨Z3228,(R (R Z7155 u104 104) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4856,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1529,Z5882,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6599,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7292 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5032 u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6118,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2821 63),(R Z6760 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3668,(R (R Z7524 u88 88) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R Z7690 u104 104),(R u65 Z63 65)⟩,⟨Z1168,(R (R Z5324 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u44 Z2139 44),(R Z6296 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3110,Z7071,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),(R Z4649 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R Z5733 u106 106),Z1393,Z1393⟩,⟨Z2361,Z6490,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4899 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6000,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6639 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7359 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5053 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,Z6156,Z1917,Z1917⟩,⟨Z2875,Z6829,Z2875,Z2875⟩,⟨Z3726,(R Z7553 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4126 u22 22) u86 86),Z7728,(R u65 Z129 65)⟩,⟨Z1273,(R (R Z5371 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2155,(R Z6366 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R Z7100 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z378,(R (R (R Z4735 u22 22) u76 76) u86 86),Z378,Z378⟩,⟨(R Z1442 u90 90),(R Z5824 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7226 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4931 u20 20) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6672,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,(R Z7416 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5147,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1975 102),(R Z6184 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),(R Z6894 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,(R Z7581 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4266 u22 22) u86 86),Z7796,Z194⟩,⟨(R u26 Z1296 26),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2246 44),(R Z6396 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3210,(R Z7121 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z441 65),(R Z4781 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z5846 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7255 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z709,(R (R Z4959 u76 76) u106 106),Z709,Z709⟩,⟨(R Z1786 u36 36),Z6080,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6714 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3632,(R (R Z7505 u88 88) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z952,(R Z5187 u112 112),Z952,Z952⟩,⟨Z2029,(R Z6212 u82 82),Z2029,Z2029⟩,⟨Z2992,Z6961,Z2992,Z2992⟩,⟨Z3817,Z7611,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R Z7627 u116 116),(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5200 u20 20) u22 22) u86 86),Z969,Z969⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6224 u82 82) u116 116),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6978,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4294 u22 22) u86 86),(R (R Z7830 u104 104) u116 116),(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2255 44),Z6408,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3216,(R Z7130 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R Z5853 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6575 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7268 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z717,(R Z4988 u76 76),Z717,Z717⟩,⟨(R u100 Z1797 100),(R Z6092 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2782 102),Z6736,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3641,(R Z7511 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7653 u104 104),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R Z5292 u20 20) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,Z6262,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7040 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4498 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1363,(R Z5632 u106 106),Z1363,Z1363⟩,⟨Z2344,(R Z6440 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3239 63),Z7169,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4882,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5962 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6615,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7316 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z6130,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6804 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3688,(R Z7530 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4054 u20 20) u76 76),Z7699,Z88⟩,⟨(R Z1179 u88 88),(R (R Z5350 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R Z6323 u104 104),Z2144,Z2144⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7086 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4662 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,Z5740,Z1400,Z1400⟩,⟨(R Z2372 u38 38),Z6500,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3262 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z6016,Z1629,Z1629⟩,⟨(R Z2645 u116 116),(R Z6647 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3521,(R (R Z7380 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5077 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1958 102),Z6164,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6865 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3742,(R Z7563 u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4178,(R (R Z7751 u104 104) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),(R (R Z5394 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2197 44),(R (R Z6375 u88 88) u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3177,Z7108,Z3177,Z3177⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4747 u76 76) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1464,(R Z5833 u112 112),Z1464,Z1464⟩,⟨(R u44 Z2465 44),(R Z6544 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R Z3316 u112 112),(R (R Z7235 u82 82) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z688,(R (R (R Z4940 u22 22) u76 76) u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6699,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z7490 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z6194 u82 82),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z6906 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3793,Z7587,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7632,(R u1 Z12 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z5205 u20 20) u22 22) u86 86),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2083,(R Z6231 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z6985 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4306 u22 22) u86 86),Z7842,(R u65 Z232 65)⟩,⟨(R u26 Z1305 26),(R Z5457 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6414,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3221,Z7135,Z3221,Z3221⟩⟩,⟨⟨Z472,(R Z4806 u106 106),Z472,Z472⟩,⟨Z1504,(R Z5858 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6588,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z721,(R (R Z5005 u76 76) u106 106),Z721,Z721⟩,⟨Z1808,(R Z6102 u82 82),Z1808,Z1808⟩,⟨(R u102 Z2793 102),(R Z6745 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3647,(R (R Z7515 u88 88) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u20 20),(R Z7669 u104 104),(R u1 Z40 1)⟩,⟨Z1130,(R (R Z5303 u20 20) u112 112),Z1130,Z1130⟩,⟨(R Z2130 u106 106),Z6280,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,(R (R Z7046 u82 82) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z294 u86 86),(R Z4538 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1371,Z5662,Z1371,Z1371⟩,⟨Z2349,Z6448,Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4886 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5980,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2594,(R Z6620 u116 116),Z2594,Z2594⟩,⟨Z3465,Z7322,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5043 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z6140,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),Z6814,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,(R Z7542 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),(R Z7712 u104 104),(R u65 Z115 65)⟩,⟨Z1191,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1191,Z1191⟩,⟨(R u44 Z2148 44),Z6344,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3128 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,Z4686,Z349,Z349⟩,⟨(R u26 Z1410 26),(R Z5817 u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2383 102),Z6510,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4913 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1645,Z6022,Z1645,Z1645⟩,⟨(R (R Z2671 u20 20) u36 36),Z6660,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3540,(R Z7398 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5087 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),(R Z6170 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6880,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3756,Z7567,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4206 u20 20),Z7765,(R u100 Z174 100)⟩,⟨(R u26 Z1289 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2236 u108 108),(R Z6386 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,Z7114,Z3199,Z3199⟩⟩,⟨⟨Z406,(R Z4761 u106 106),Z406,Z406⟩,⟨Z1471,(R Z5838 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6555,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7241 u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z694,(R (R (R Z4946 u22 22) u76 76) u86 86),Z694,Z694⟩,⟨(R (R Z1734 u36 36) u38 38),Z6060,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6704 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R Z7497 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z917,(R Z5176 u106 106),Z917,Z917⟩,⟨Z2016,(R Z6200 u82 82),Z2016,Z2016⟩,⟨Z2961,(R Z6947 u88 88),Z2961,Z2961⟩,⟨Z3799,Z7595,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7636 u104 104),(R u65 Z21 65)⟩,⟨Z1023,(R Z5219 u20 20),Z1023,Z1023⟩,⟨Z2095,(R Z6240 u88 88),Z2095,Z2095⟩,⟨(R u63 Z3031 63),Z6991,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,Z4438,Z244,Z244⟩,⟨(R u26 Z1310 26),(R Z5491 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2303,(R Z6422 u104 104),Z2303,Z2303⟩,⟨Z3225,Z7151,Z3225,Z3225⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4852 u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1513 26),(R Z5865 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2543 49),Z6595,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7289 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R Z5010 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6112,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R Z6752 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R Z7520 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,Z7684,(R u1 Z44 1)⟩,⟨Z1153,(R (R Z5316 u22 22) u86 86),Z1153,Z1153⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨(R u44 Z3091 44),(R Z7054 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4636 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1389,(R Z5728 u112 112),Z1389,Z1389⟩,⟨Z2355,Z6460,Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z7198 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4894 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5992,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),Z6628,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,(R Z7336 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R Z5050 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),Z6148,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2860,(R Z6822 u104 104),Z2860,Z2860⟩,⟨Z3701,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4106 u76 76) u112 112),(R Z7717 u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5368 u22 22) u86 86),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2152 44),(R Z6362 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3152 127),Z7096,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z369,(R Z4714 u112 112),Z369,Z369⟩,⟨Z1429,(R Z5821 u106 106),Z1429,Z1429⟩,⟨Z2401,Z6527,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7223 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),Z6027,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),Z6668,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,(R Z7407 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z786 79),(R Z5141 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6178 u82 82) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2926 49),Z6888,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3762,Z7576,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4242 u20 20),(R (R Z7779 u104 104) u116 116),(R u100 Z183 100)⟩,⟨(R u26 Z1293 26),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,(R (R Z6392 u88 88) u116 116),Z2241,Z2241⟩,⟨Z3203,Z7118,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4768 u20 20) u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1481,(R Z5842 u106 106),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R Z6560 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z7247 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z704,(R (R (R Z4950 u22 22) u76 76) u86 86),Z704,Z704⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6072,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2764,Z6711,Z2764,Z2764⟩,⟨Z3618,(R Z7501 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z949,(R Z5183 u112 112),Z949,Z949⟩,⟨(R Z2025 u104 104),(R (R Z6207 u82 82) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2981 26),(R Z6955 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3813,Z7603,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7642,(R u65 Z26 65)⟩,⟨Z1063,(R Z5260 u20 20),Z1063,Z1063⟩,⟨Z2104,Z6250,Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7020 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4458,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,Z5506,Z1343,Z1343⟩,⟨Z2326,Z6428,Z2326,Z2326⟩,⟨Z3229,(R Z7156 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4857,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1530,Z5883,Z1530,Z1530⟩,⟨(R u49 Z2547 49),Z6600,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7309 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),(R Z5033 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6763 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R Z7525 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R Z7694 u116 116),(R u65 Z65 65)⟩,⟨Z1171,(R (R Z5325 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u44 Z2140 44),Z6298,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7082 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4650 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5734 u106 106) u112 112),Z1394,Z1394⟩,⟨Z2364,Z6492,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4900 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6640 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z7361,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),(R Z5055 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R Z6159 u116 116),Z1923,Z1923⟩,⟨Z2878,(R Z6832 u104 104),Z2878,Z2878⟩,⟨Z3727,(R (R Z7554 u88 88) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,Z7729,(R u65 Z130 65)⟩,⟨Z1274,(R (R Z5372 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2156,(R Z6368 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z7104 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z380,(R Z4736 u76 76),Z380,Z380⟩,⟨(R (R Z1443 u76 76) u90 90),Z5825,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7227 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4932 u20 20) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6036 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6691 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7436,Z3575,Z3575⟩⟩,⟨⟨Z811,Z5166,Z811,Z811⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6186 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z6898 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3767,Z7582,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4270 u22 22) u86 86),(R Z7802 u104 104),(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),(R (R Z5409 u22 22) u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2248 44),(R Z6398 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3211,Z7124,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4784 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R (R Z5847 u106 106) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R Z7256 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z711,(R (R Z4962 u76 76) u112 112),Z711,Z711⟩,⟨(R Z1787 u36 36),Z6087,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6721,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3633,(R Z7506 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z960,(R Z5189 u112 112),Z960,Z960⟩,⟨Z2038,(R Z6218 u82 82),Z2038,Z2038⟩,⟨Z3002,(R Z6968 u116 116),Z3002,Z3002⟩,⟨Z3823,(R Z7612 u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,Z7629,(R u1 Z6 1)⟩,⟨Z1004,(R (R (R (R Z5201 u20 20) u22 22) u86 86) u106 106),Z1004,Z1004⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6226 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6980,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7831 u104 104) u116 116),(R u65 Z225 65)⟩,⟨(R u26 Z1302 26),(R (R Z5415 u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2258 44),Z6410,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3217,Z7131,Z3217,Z3217⟩⟩,⟨⟨Z455,(R (R Z4796 u22 22) u86 86),Z455,Z455⟩,⟨Z1500,Z5854,Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6576 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,(R (R Z7269 u82 82) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z718,(R Z4989 u76 76),Z718,Z718⟩,⟨(R u100 Z1798 100),Z6095,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2787 102),Z6737,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3642,(R Z7512 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3907 u20 20),Z7658,(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5294 u20 20) u106 106) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,Z6264,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7041 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z284,Z4502,Z284,Z284⟩,⟨Z1364,(R (R Z5634 u106 106) u112 112),Z1364,Z1364⟩,⟨Z2345,Z6442,Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7170 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4883 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1549 u90 90),(R Z5964 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z6616,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R Z7318 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5039 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z6131,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6805 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3689,(R Z7535 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7703,(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),(R (R Z5352 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z6336,Z2145,Z2145⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7088 u88 88) u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4666 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R Z5747 u112 112),Z1404,Z1404⟩,⟨(R Z2373 u38 38),Z6504,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3263 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4906 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,(R Z6018 u116 116),Z1630,Z1630⟩,⟨(R Z2668 u36 36),(R Z6648 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R Z7381 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1959 102),Z6166,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6866 u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3745,(R (R Z7564 u88 88) u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4182,(R Z7752 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1285 u90 90),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2198 44),(R (R Z6376 u88 88) u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3185,Z7109,Z3185,Z3185⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4748 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1465,(R Z5834 u112 112),Z1465,Z1465⟩,⟨(R u44 Z2466 44),Z6546,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3317,(R Z7236 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z689,(R (R (R Z4941 u22 22) u76 76) u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6047 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6700,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R Z7491 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R Z6195 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3794,(R Z7590 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7633,(R u1 Z18 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z5206 u20 20) u22 22) u86 86),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2084,(R Z6232 u82 82),Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z6986,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4308 u22 22) u86 86),(R Z7850 u116 116),(R u65 Z237 65)⟩,⟨(R u26 Z1306 26),Z5458,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩,⟨⟨(R u26 Z475 26),Z4807,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1506 26),(R Z5859 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),(R Z6590 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R (R Z7276 u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z722,(R Z5006 u76 76),Z722,Z722⟩,⟨Z1817,(R Z6104 u82 82),Z1817,Z1817⟩,⟨(R u102 Z2796 102),Z6747,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3649,(R Z7516 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u22 22) u86 86),(R (R Z7670 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1132,(R Z5304 u20 20),Z1132,Z1132⟩,⟨(R Z2131 u106 106),(R Z6282 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3085 44),(R (R Z7050 u82 82) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z300,Z4542,Z300,Z300⟩,⟨Z1375,(R (R Z5689 u106 106) u112 112),Z1375,Z1375⟩,⟨Z2351,Z6450,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7177 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4888 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5986,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6623,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z7323,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z5044 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),(R Z6143 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),(R Z6815 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R Z7544 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4077 u76 76),(R Z7714 u104 104),(R u65 Z116 65)⟩,⟨Z1192,(R (R Z5362 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u44 Z2149 44),(R Z6350 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3136 63),(R Z7093 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z353,(R Z4694 u112 112),Z353,Z353⟩,⟨Z1413,(R Z5818 u106 106),Z1413,Z1413⟩,⟨Z2384,Z6512,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7215 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4914 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1653 u88 88),Z6023,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6663 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3542,(R Z7399 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),(R Z5098 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1969 102),(R Z6172 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,(R Z6881 u116 116),Z2912,Z2912⟩,⟨Z3758,(R Z7571 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4212 u20 20),(R Z7766 u116 116),(R u100 Z177 100)⟩,⟨(R u26 Z1290 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2237 u108 108),(R Z6388 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R Z7115 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),Z4763,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R (R Z5839 u106 106) u112 112),Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z6556,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7244 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z697,(R (R (R Z4947 u22 22) u76 76) u86 86),Z697,Z697⟩,⟨(R (R Z1735 u36 36) u38 38),Z6063,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,(R Z6706 u116 116),Z2750,Z2750⟩,⟨Z3615,(R (R Z7498 u88 88) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z940 u20 20),(R Z5177 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2019,(R Z6202 u82 82),Z2019,Z2019⟩,⟨Z2965,(R Z6948 u88 88),Z2965,Z2965⟩,⟨Z3800,Z7596,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7639,(R u65 Z22 65)⟩,⟨Z1038,(R Z5239 u20 20),Z1038,Z1038⟩,⟨Z2096,Z6242,Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6994 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4442 u106 106),Z247,Z247⟩,⟨(R u26 Z1311 26),(R Z5492 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2304,(R Z6423 u104 104),Z2304,Z2304⟩,⟨Z3226,(R Z7152 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4853,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1516,(R Z5869 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6596,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R Z7290 u82 82) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5029 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6114 u88 88),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6753 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7521 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4022 u106 106),(R Z7685 u116 116),(R u1 Z45 1)⟩,⟨Z1154,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1154,Z1154⟩,⟨(R u44 Z2137 44),Z6290,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3093,Z7057,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z318 15),Z4638,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,Z5729,Z1390,Z1390⟩,⟨Z2358,(R Z6482 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4895,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5996,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6631 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,Z7343,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5051 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1907 102),Z6154,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2871,(R Z6826 u116 116),Z2871,Z2871⟩,⟨Z3703,(R (R Z7550 u88 88) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4110 u76 76),(R Z7720 u116 116),(R u65 Z127 65)⟩,⟨Z1235,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2153,(R Z6363 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z372,Z4722,Z372,Z372⟩,⟨Z1438,(R Z5822 u106 106),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6528,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4925 u20 20) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),Z6030,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z6670,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z787 79),Z5143,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6180 u82 82) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2927 49),Z6889,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,Z7577,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4254 u22 22) u86 86),(R Z7780 u104 104),(R u100 Z186 100)⟩,⟨(R u26 Z1294 26),(R (R Z5405 u22 22) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2243 44),(R Z6394 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3208,Z7119,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z437 65),(R Z4769 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,(R (R Z5843 u106 106) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7250 u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z705,(R (R (R Z4951 u22 22) u76 76) u86 86),Z705,Z705⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6075 u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2774 u38 38),Z6712,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7502 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z950,Z5184,Z950,Z950⟩,⟨(R Z2027 u104 104),(R (R Z6208 u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2984 26),(R Z6957 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3814,Z7604,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7645 u104 104),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5264 u20 20) u112 112),Z1064,Z1064⟩,⟨Z2105,Z6252,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z7021 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4462,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R Z5601 u106 106),Z1355,Z1355⟩,⟨Z2338,Z6434,Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R Z7157 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4876 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1536,(R Z5942 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z6603 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7310 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R Z5035 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z6123,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6793 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R Z7527 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4049 u76 76),Z7695,(R u65 Z66 65)⟩,⟨Z1174,(R (R Z5326 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2141,Z6310,Z2141,Z2141⟩,⟨(R Z3119 u116 116),(R Z7083 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4654 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1395 26),(R Z5735 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2367,Z6494,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4901,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1606,(R Z6004 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R Z7363 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R Z5069 u20 20) u112 112),Z758,Z758⟩,⟨(R u102 Z1955 102),(R Z6160 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2883,Z6837,Z2883,Z2883⟩,⟨Z3729,(R Z7555 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,(R Z4162 u106 106),(R Z7730 u116 116),Z141⟩,⟨Z1277,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1277,Z1277⟩,⟨Z2189,(R Z6370 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7105,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z390,(R Z4740 u76 76),Z390,Z390⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5828 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6539,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6692 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,Z7443,Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5167,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z6188 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6899,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3769,Z7584,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4282 u22 22) u86 86),(R Z7819 u104 104),(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R (R Z5411 u22 22) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2249 44),(R Z6399 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3212,(R Z7125 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4788 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,(R (R Z5848 u106 106) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R (R Z7258 u82 82) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z714,(R Z4963 u76 76),Z714,Z714⟩,⟨(R Z1788 u36 36),Z6088,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6727,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3635,(R Z7508 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z964,(R (R (R Z5193 u20 20) u22 22) u86 86),Z964,Z964⟩,⟨Z2039,(R Z6220 u82 82),Z2039,Z2039⟩,⟨(R Z3012 u106 106),Z6970,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3826,(R (R Z7615 u104 104) u116 116),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26525 ok26525)
