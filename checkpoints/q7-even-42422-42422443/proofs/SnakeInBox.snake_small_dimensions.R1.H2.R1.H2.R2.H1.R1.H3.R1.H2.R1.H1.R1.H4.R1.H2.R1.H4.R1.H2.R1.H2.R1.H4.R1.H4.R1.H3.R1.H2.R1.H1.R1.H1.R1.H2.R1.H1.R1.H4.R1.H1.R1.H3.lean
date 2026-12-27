import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886237248) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 11677368366) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 860290894329774122) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 6936741473815424745508) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 702640708586242064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 14630649946) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 120960238477404) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 1098976173398310960) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 1134999473395925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297257) (lf 7896134310629814681664) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564517) (lf 114361558433848) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 1098992670905106492) (lf 3309875) (lf 3309875))) (node (node (lf 121508719730837) (lf 10469605404) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 828739303625916428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1657395039200723052) (lf 7748542315054057996300) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619))) (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 13825065012) (lf 11342766217) (lf 11342766217)) (node (lf 7852499029) (lf 115461539381296) (lf 7852499029) (lf 7852499029)) (node (lf 68727329366109) (lf 6936804524210208047140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1140973575) (lf 7895963147455695224848) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 9298023799943902789678) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492372788973043788) (lf 114358605643788) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3162371) (lf 1062960569982206000) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 864786790262095896) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 116555749425228) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 129756331835500) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 738671709124853780) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846315731) (lf 9002749779680795328532) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 963877534855512118) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 12482871354) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098999269653364884) (lf 1062954527366152242) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224719069) (lf 1062963872275464228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1224996691971784716) (lf 819734300642934800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 105558217064500) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248788689) (lf 828752500516913188) (lf 17248788689) (lf 17248788689)) (node (lf 3326229) (lf 9002857882564526833714) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 105558217064472) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 76974941528076) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726091) (lf 6936714439023520940044) (lf 15906726091) (lf 15906726091)) (lf 3277139)) (node (node (lf 10805813393) (lf 9150539909450900865052) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 990873288258060308) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028053) (lf 891810592686751764) (lf 139104933028053) (lf 139104933028053)) (lf 107214597963800))) (node (node (node (lf 92368171745412) (lf 136352529055820) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416622097) (lf 917580) (lf 35737416622097) (lf 35737416622097)) (node (lf 696345) (lf 990896933999181884) (lf 696345) (lf 696345)) (node (lf 1056887) (lf 1062963872409681958) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 9150539902853831098384) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9298023804341949300790) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 97865662087216) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 8707773031077955321912) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280076) (lf 136347495825432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 115461539823698) (lf 516155) (lf 516155)) (node (lf 138554371817700) (lf 6936777489418304241676) (lf 138554371817700) (lf 138554371817700)) (lf 3342691)) (node (node (lf 10773348927599102173218) (lf 954855485616848936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 936862535504150670) (lf 990896932388569124) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880279) (lf 8117414150532183326740) (lf 16577880279) (lf 16577880279)) (lf 107212853116956)))) (node (node (node (node (lf 9518673074317735018500) (lf 13825761358) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8486322021408760414342) (lf 11677564974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 1098983323848310826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599027) (lf 846766893926055972) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887797112474236461066) (lf 864770297587499024) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 16912449648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820241050) (lf 990907373118521426) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067577) (lf 114361557778480) (lf 8658067577) (lf 8658067577))) (node (node (lf 83418980840616371656237074) (lf 12482723864) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136352328261814) (lf 9298113881832055013440) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876133) (lf 108864268730428) (lf 1876133) (lf 1876133)) (node (lf 3506487) (lf 1062960576022282314) (lf 3506487) (lf 3506487))) (node (node (lf 8117414157133615939732) (lf 119857237147676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 909832137485139980) (lf 1630403) (lf 1630403)) (node (lf 1657395039200722992) (lf 1062963870664851468) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3449251))) (node (node (node (lf 1089541) (lf 927848737299611694) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 917556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7852433429) (lf 134153237332016) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672658419804) (lf 8707691955289546227748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301723143) (lf 9664102416) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 837769590141796404) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 747678911131074580) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 129756331606064) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 102258474123288) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 117655261069388) (lf 138001260109979) (lf 138001260109979)) (node (lf 16644882660) (lf 6051198665889813790732) (lf 16644882660) (lf 16644882660)) (lf 3342661)) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 1269903) (lf 1269903)) (node (lf 12175328519691929477130) (lf 81370236190740) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 68727597867093) (lf 9002758786880050085908) (lf 68727597867093) (lf 68727597867093)) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 107215269232704) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 12885524544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 108863999959096) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224522429) (lf 9003074047650059616292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1225005489071464460) (lf 9150404794865009737744) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 135802102669479) (lf 1116998268757737524) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181671584) (lf 114360216256548) (lf 17181671584) (lf 17181671584)) (node (lf 3375389) (lf 1098992670234017842) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 105560632983576) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 90169081061412) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 6567788564747913576460) (lf 16846250187) (lf 16846250187)) (lf 3293529)) (node (node (lf 1319057) (lf 102265856147496) (lf 1319057) (lf 1319057)) (node (lf 59929625468941) (lf 860278799299035172) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461982863588) (lf 6936804515414115024916) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086851096))) (node (node (node (lf 2885787659) (lf 963886881576763476) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 117661569302606) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 111063962738762) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 6936777505910978658346) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 10469212184) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 7600923351756606799930) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 13959757872) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1098992670636671032) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 7084306414808068325404) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 134153237495924) (lf 1564859) (lf 1564859)) (node (lf 16913375460) (lf 936849886958518284) (lf 16913375460) (lf 16913375460)) (lf 3342701)) (node (node (lf 125355601207458) (lf 864783492532666408) (lf 125355601207458) (lf 125355601207458)) (node (lf 14027448465) (lf 1098983323445657636) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 1098987170662613012) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 119858445107246) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 105015977410608) (lf 1744981) (lf 1744981)) (node (lf 16846315739) (lf 1062939679261065252) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321394720901) (lf 6198808649475800924176) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 864786790262145070) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 1099008064269221996) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 1098979471933243440) (lf 8658034753) (lf 8658034753))) (node (node (lf 117108525670547) (lf 14227767320) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 9298140903429819285568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 1062952875280138300) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1062963874825601098) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 783712100559470620) (lf 778273) (lf 778273)) (node (lf 1459221260487196676) (lf 945832893937762316) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852679219) (lf 6125057704176870785044) (lf 7852679219) (lf 7852679219)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 1116999921649516590) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 105565330604086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852433429) (lf 108864470401074) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792886373586534460) (lf 8117414159328276348964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745239183) (lf 116557896908816) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 100063074762804) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353237) (lf 846758102933405716) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 1062970465587003440) (lf 3326221) (lf 3326221))) (node (node (lf 14429905047) (lf 7516618776) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1135043453861691468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16644882600) (lf 6936642381429482881036) (lf 16644882600) (lf 16644882600)) (lf 3293515)) (node (node (lf 1564815) (lf 7822284264148849655836) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 108864470155284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187077582258228) (lf 828743699055116308) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 963877532305375248))) (node (node (node (lf 11208417415) (lf 105564055928896) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 119859653066816) (lf 131403384938639) (lf 131403384938639)) (node (lf 135254360244374) (lf 945860937456959544) (lf 135254360244374) (lf 135254360244374)) (node (lf 139104127525053) (lf 6936777503711955402790) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88520417976457) (lf 7822284257551779889168) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 138546787221556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 91268592304166) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 8707709980683172020280) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 119852807847960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 105015306944562) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941613) (lf 828739301008605196) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 860288694903832612) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982748884) (lf 7748461254658811691028) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 117660831105048))) (node (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333678120) (lf 119860995244116) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 104576584825608357357961242) (lf 129755660517471) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 936849888971784234) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013723795) (lf 954848888546885656) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 9150539925943575281722) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990819) (lf 828760197098307634) (lf 1990819) (lf 1990819)) (node (lf 3375401) (lf 9003002001051137835064) (lf 3375401) (lf 3375401))) (node (node (lf 121508719730843) (lf 8043537106642709839900) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222010417) (lf 860277698176778252) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584210991) (lf 7453331359479384997900) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 30239724216359) (lf 1116985074618302504) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512453668972429395) (lf 108864470302758) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712130805) (lf 1098992668220751892) (lf 16712130805) (lf 16712130805)) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 1335408) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 12214255668) (lf 101716168335525) (lf 101716168335525)) (node (lf 7852433491) (lf 111063492804656) (lf 7852433491) (lf 7852433491)) (node (lf 16846119099) (lf 891810593760493604) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771571798154) (lf 7822122127965194256400) (lf 85771571798154) (lf 85771571798154)) (node (lf 29140480991253) (lf 9150404811357684154414) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556749) (lf 801717708613107724) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050817) (lf 1098981670956531760) (lf 17249050817) (lf 17249050817))) (node (node (lf 116558702747794) (lf 16643981336) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 963883575726948428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892519) (lf 129755660746860) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 9003002015344788996178) (lf 3473729) (lf 3473729))) (node (node (lf 188431) (lf 819740897712701468) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 1062926485121916940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662547) (lf 6936714443421567451156) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 117660831105076) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 12214730806) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206549) (lf 114361155444786) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067180253) (lf 114362498187300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745222791) (lf 136349106503696) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 102259682132020) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763703452) (lf 1098959682066612244) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 891813893234950194) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 100060658843672) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 9150548947436481200212) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742763) (lf 8707529812508821061644) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 4362346525) (lf 981870486714155036) (lf 4362346525) (lf 4362346525)) (node (lf 7315497035) (lf 114362028294164) (lf 7315497035) (lf 7315497035)) (node (lf 139104933028083) (lf 990873288056373268) (lf 139104933028083) (lf 139104933028083)) (lf 1335320))) (node (node (node (lf 92918464454789) (lf 113262784528460) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 13825065036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991319) (lf 909832140706365500) (lf 991319) (lf 991319)) (node (lf 9445872513899808129212) (lf 936849888703348774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 720655664502898824) (lf 954842291477512208) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 864791189114060854) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 990883186614173734) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 1062958376059502648) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569877) (lf 1117009263874179096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 13289119880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314408012) (lf 945832893065068556) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277149)) (node (node (lf 1400995) (lf 138549740404776) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 909817291058266148) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 891816090244972564) (lf 16712130803) (lf 16712130803)) (lf 138551552344088))) (node (node (node (lf 13624270987) (lf 1117012567442522202) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 119861129461846) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439131) (lf 1062960575552520266) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 828760191729549360) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 92362466721816) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 981890277923455040) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 1098976174741028914) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 8117477222917199183932) (lf 3457327) (lf 3457327))) (node (node (lf 103914654638221) (lf 10469408796) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268019740704) (lf 105012756086796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911055) (lf 9002857861673805905932) (lf 16040911055) (lf 16040911055)) (lf 3539313)) (node (node (lf 100617059377319) (lf 9298113868637915480104) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972421138) (lf 1098983323579875366) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 141303956283577) (lf 9003074038853966594068) (lf 141303956283577) (lf 141303956283577)) (lf 1597492))))) (node (node (node (node (node (lf 155653) (lf 13087801408) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 100067235512366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 108863060434986) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 891806195713916964) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 9663873040) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 136354072559706) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855771) (lf 129756331606111) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 846777889042399280) (lf 2023615) (lf 2023615))) (node (node (lf 46731190542357) (lf 11677319192) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184553) (lf 7896161332227578953792) (lf 136902151184553) (lf 136902151184553)) (node (lf 827429) (lf 990893082218823736) (lf 827429) (lf 827429)) (node (lf 3359031) (lf 8707854098070271393852) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730829) (lf 113260167282716) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 860290892316508172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13577380161132323242032) (lf 8117477196528920117260) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3375481))) (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 14227767348) (lf 12416524453) (lf 12416524453)) (node (lf 6241820693) (lf 115455096930352) (lf 6241820693) (lf 6241820693)) (node (lf 68727329366077) (lf 891813892295426084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154255887) (lf 8043537100045640073232) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 927837185985052718) (lf 64325524332597) (lf 64325524332597)) (node (lf 12839352759550854397980) (lf 1062926487001071628) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3195139) (lf 1098989367538040880) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 1116988373152940056) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 1117009263874179148) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 134154378346612) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 1319055) (lf 981870486713958428) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063703115) (lf 860278798225293332) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16846315699) (lf 6567788569145960087572) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 738671712145571973) (lf 1116999922186387510) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8633913991695749628042) (lf 116560715481146) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184283796) (lf 1098983324385181746) (lf 134155184283796) (lf 134155184283796)) (node (lf 141304224719037) (lf 1098992669294493732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1225005488064806924) (lf 864770297587728400) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101717107957911) (lf 954868679756480564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832771233) (lf 846766899026427940) (lf 14832771233) (lf 14832771233)) (node (lf 3408153) (lf 1098987172675878962) (lf 3408153) (lf 3408153))) (node (node (lf 10537361547) (lf 927847081589604376) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 105013293678612) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 891802895568371724) (lf 15906726059) (lf 15906726059)) (lf 3293523)) (node (node (lf 12953329821) (lf 95668786282536) (lf 12953329821) (lf 12953329821)) (node (lf 7315628109) (lf 1062954525352886292) (lf 7315628109) (lf 7315628109)) (node (lf 136905641205973) (lf 7453286327881157722132) (lf 136905641205973) (lf 136905641205973)) (lf 107214866432024))) (node (node (node (lf 92368641532038) (lf 963883583041880142) (lf 92368641532038) (lf 92368641532038)) (node (lf 62126769446959) (lf 16643981388) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120868889) (lf 990895278490615868) (lf 8120868889) (lf 8120868889)) (node (lf 1056879) (lf 1098992669428711462) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 9298113855443775946768) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 981884780365316150) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 101164197019696) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9002920936257845018680) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663780156267462668) (lf 138546787516440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 115457848500306) (lf 516151) (lf 516151)) (node (lf 15906717924) (lf 9002812825677532119052) (lf 15906717924) (lf 15906717924)) (lf 3178861)) (node (node (lf 10773348921001831055364) (lf 819747496258879528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071971074416656526) (lf 990882084351082532) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880247) (lf 8707709960891962720276) (lf 16577880247) (lf 16577880247)) (lf 878301993364799516)))) (node (node (node (node (lf 1106053) (lf 13826023502) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 113261375242286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 105015306240048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 108862657396772) (lf 16980599019) (lf 16980599019))) (node (node (lf 9887797112474035109892) (lf 954842291477086224) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538930286643) (lf 138555109113976) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020867820175514) (lf 1062970465587028060) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067569) (lf 945857082320945200) (lf 8658067569) (lf 8658067569))) (node (node (lf 83418980840614172431630340) (lf 12885426200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475176) (lf 8043744292016778559552) (lf 136351858475176) (lf 136351858475176)) (node (lf 16443613413) (lf 909830487949262908) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 1098989373041311818) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 10469900316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 1657395039200706608) (lf 9002956940865608237068) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 963877534318641198) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 16643981364) (lf 1400875) (lf 1400875)) (node (lf 7852499029) (lf 134148203995184) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672658419772) (lf 9002839860469435924516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301985295) (lf 100065222246416) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 864791188308672564) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853149) (lf 81372987654164) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 134154378182704) (lf 3178765) (lf 3178765))) (node (node (lf 14429642899) (lf 105557411659800) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 119854284357708) (lf 138001260044443) (lf 138001260044443)) (node (lf 136354878750888) (lf 666609713886167052) (lf 136354878750888) (lf 136354878750888)) (lf 3162443)) (node (node (lf 1564827) (lf 7822257242551085383708) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694858) (lf 860285395295158292) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 68727597867061) (lf 6936741465019331723284) (lf 68727597867061) (lf 68727597867061)) (lf 878297594512916496))) (node (node (node (lf 13355786375) (lf 927848738507571264) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 113262583201856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135254360342726) (lf 909828286174543928) (lf 135254360342726) (lf 135254360342726)) (node (lf 139104664527069) (lf 828753594659766310) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 79724190736521) (lf 7084387473004291375120) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1135012667535654964) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752254009504) (lf 990882087102545956) (lf 140752254009504) (lf 140752254009504)) (node (lf 3391773) (lf 9002956961756329164850) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 1116998268757737496) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 105014501638182) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250155) (lf 6936723446222775697420) (lf 16846250155) (lf 16846250155)) (lf 3359067)) (node (node (lf 1581217) (lf 105564391079976) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 860280998322323492) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 891813891221684244) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 113262784528408))) (node (node (node (lf 5033271307) (lf 981901280086278228) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 13825343566) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398278219) (lf 13960265919) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 9002812842170206535722) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 85765396856856) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 7822284280641524072506) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 120955406614576) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8117513249515194957880) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230805) (lf 756690504405811228) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 134149546344543) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 8117396131735627300876) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 7822284270745919422504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027440272) (lf 105014500917286) (lf 14027440272) (lf 14027440272)) (node (lf 2039929) (lf 936859783100186644) (lf 2039929) (lf 2039929)) (lf 1116999920441557020)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 11677859886) (lf 31339370061863) (lf 31339370061863)) (node (lf 696403) (lf 103360468844592) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 1098968476816900132) (lf 16846315707) (lf 16846315707))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605901) (lf 1099008059235991647) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969217) (lf 909830483788398640) (lf 8657969217) (lf 8657969217))) (node (node (lf 117108525670533) (lf 14362001432) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 1116998268758130752) (lf 32439015923739) (lf 32439015923739)) (node (lf 1958119) (lf 1098981672299167804) (lf 1958119) (lf 1958119)) (node (lf 3375425) (lf 8707854105766852788298) (lf 3375425) (lf 3375425))) (node (node (lf 221207) (lf 6715398554930970476572) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 990896930777956364) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 738671705970737172) (lf 7718199347) (lf 7718199347)) (lf 3391869))) (node (node (node (lf 172037) (lf 1135014320159031342) (lf 172037) (lf 172037)) (node (lf 10994736881380117200906) (lf 12214435894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206611) (lf 108863597305906) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067245805) (lf 8707709969688055742500) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892722831) (lf 117657408552976) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 1116992771199516724) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 108861584375828) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 1098999263142838320) (lf 3375377) (lf 3375377))) (node (node (lf 963870385950048390) (lf 136347495333912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 7896161339924160348238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644866216) (lf 891794099475218444) (lf 16644866216) (lf 16644866216)) (lf 3359055)) (node (node (lf 855771900466610318) (lf 9298023790048298139676) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1053955576127045770) (lf 108861584039956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434528969722038816768052) (lf 846758097833033748) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 89619862257680))) (node (node (node (lf 13355901063) (lf 107215269527616) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 12885819456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108003719927611542) (lf 1062950674377728056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131228) (lf 8707664934791293583398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 114908697043081) (lf 7896071233846752313360) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 963886874261880884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 801732002264268838) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 9002857885863061717048) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 136347495530520) (lf 1286173) (lf 1286173)) (node (lf 105565801365660) (lf 105015709597752) (lf 105565801365660) (lf 105565801365660)) (node (lf 62129722712141) (lf 846753699786522636) (lf 62129722712141) (lf 62129722712141)) (lf 3539291)) (node (node (lf 417827) (lf 119858042454056) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 860290893927120932) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 8117396136133673811988) (lf 2023543) (lf 2023543)) (lf 119859854393368))) (node (node (node (lf 11476770955) (lf 117660831318102) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 14227996756) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357895706) (lf 134153707094111) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 9002857878166480322602) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 85769423388696) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 927847081589702720) (lf 66524279119897) (lf 66524279119897)) (node (lf 1597603) (lf 846774595607822386) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 9003074058645175894072) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 756690506821730332) (lf 88521223348365) (lf 88521223348365)) (node (lf 96716463925156082222497824) (lf 738667311078342668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449731119) (lf 936852085981806604) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 30239724199943) (lf 1134999473396219944) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078758055954) (lf 108862791999526) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 136905775554745) (lf 8117513229723985657876) (lf 136905775554745) (lf 136905775554745)) (lf 963877533915988008)))) (node (node (node (node (lf 1597575) (lf 1597552) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 12482723892) (lf 11342766245) (lf 11342766245)) (node (lf 5704933397) (lf 111057050353712) (lf 5704933397) (lf 5704933397)) (node (lf 9298289549712696230074) (lf 8117369123332002562084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771370446980) (lf 92368640737296) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987412517) (lf 864786791067549742) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995575837) (lf 828739306377379852) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105593) (lf 13960265776) (lf 2105593) (lf 2105593))) (node (node (lf 116558232961156) (lf 16912449560) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 981897974504865868) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 134153707257972) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 9003074072938827055186) (lf 3506497) (lf 3506497))) (node (node (lf 778255) (lf 837755296490618908) (lf 778255) (lf 778255)) (node (lf 1035945575395639430) (lf 1098983321835044876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662515) (lf 891802896105242644) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 138551552344116) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 136351656640566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134155184283858) (lf 945860937054306354) (lf 134155184283858) (lf 134155184283858)) (node (lf 139105067180221) (lf 1062958374717325348) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 954865381221548084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 747687707224096804) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 9002839868166017318962) (lf 3522833) (lf 3522833))) (node (node (lf 3959660571) (lf 954863182198259736) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9298276022413756923988) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 9002677717688710758412) (lf 7181262891) (lf 7181262891)) (lf 3539279)) (node (node (lf 2214797329) (lf 1134992876326453276) (lf 2214797329) (lf 2214797329)) (node (lf 5167996941) (lf 114359142178836) (lf 5167996941) (lf 5167996941)) (node (lf 136905641320661) (lf 1098959680723877908) (lf 136905641320661) (lf 136905641320661)) (lf 1597464))) (node (node (node (lf 756683911430455428) (lf 116561319460940) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622121) (lf 14227767372) (lf 35737416622121) (lf 35737416622121)) (node (lf 712729) (lf 114362028621884) (lf 712729) (lf 712729)) (node (lf 9335178535360133824700) (lf 9002857875967457067046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7674566190327676371080) (lf 981863889644388368) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558581) (lf 7822284278442500816950) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 1062940780652232742) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 1098987173078532152) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 1135023662652096536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 13288669279) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788191944845590604) (lf 990868890009862156) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3318163)) (node (node (lf 1466531) (lf 7822203205952626606120) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 114362028425252) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130791) (lf 7453331363877431509012) (lf 16712130791) (lf 16712130791)) (lf 756694358065217564))) (node (node (node (lf 11476885643) (lf 1135026965952036954) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 14362214486) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 1062960569982378058) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 846774590507466800) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 92364077334552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 105560633081920) (lf 66524279021593) (lf 66524279021593)) (node (lf 893029) (lf 846777894142705720) (lf 893029) (lf 893029)) (node (lf 3211569) (lf 8707773033276978577468) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 100066027552796) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 76972189679628) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911023) (lf 114362497990668) (lf 16040911023) (lf 16040911023)) (lf 3178869)) (node (node (lf 96218610196615) (lf 9298122875837170237480) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 105014769352746) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114361) (lf 6567788577942053109796) (lf 16712114361) (lf 16712114361)) (lf 12215148598))))) (node (node (node (node (node (lf 90119) (lf 1335372) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 102266258800686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 114360618573866) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 801730896981262372) (lf 8389615675) (lf 8389615675))) (node (node (lf 42333143965709) (lf 79168327057424) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089971177395601554) (lf 138553095848026) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126020867820241098) (lf 134154378797172) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1958079) (lf 108863999639600) (lf 1958079) (lf 1958079))) (node (node (lf 46732801155093) (lf 426008) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897448) (lf 954868681635692608) (lf 105565532897448) (lf 105565532897448)) (node (lf 1941733) (lf 1062950676256882744) (lf 1941733) (lf 1941733)) (node (lf 3408183) (lf 9003002003250161090620) (lf 3408183) (lf 3408183))) (node (node (lf 6936696433977169445004) (lf 116558702215196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 846753702135431180) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1657386792662171696) (lf 8707773006888699510796) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3408249))) (node (node (node (lf 1597587) (lf 878307492130979886) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 14362001460) (lf 11342749833) (lf 11342749833)) (node (lf 958549) (lf 120959097602096) (lf 958549) (lf 958549)) (node (lf 68727329235005) (lf 7453313358275015016484) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301739535) (lf 9297915697060171284496) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 954858786031042606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839492372788570325020) (lf 1098955284020101132) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3285391) (lf 115462680231984) (lf 3285391) (lf 3285391))) (node (node (lf 5838675991) (lf 1135002771930857496) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1135023662652096588) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711999657) (lf 1098993766927073362) (lf 16711999657) (lf 16711999657)) (lf 3260741)) (node (node (lf 1564833) (lf 85769423585308) (lf 1564833) (lf 1564833)) (node (lf 12175256455500821782538) (lf 860280997248581652) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16309182643) (lf 6936723450620822208532) (lf 16309182643) (lf 16309182643)) (lf 107212047581200))) (node (node (node (lf 9597689991) (lf 864793393975787578) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 12483166266) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 860290895269298232) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 9002956954059747770404) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10035244966473436872716) (lf 954842291477315600) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669491) (lf 963875879145439284) (lf 135802102669491) (lf 135802102669491)) (node (lf 17181671632) (lf 108862658117668) (lf 17181671632) (lf 17181671632)) (node (lf 3424537) (lf 8707773027779420438578) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 954868679756480536) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 81372988039188) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943819) (lf 7453223273088327909388) (lf 16040943819) (lf 16040943819)) (lf 3342675)) (node (node (lf 1319069) (lf 11274715176) (lf 1319069) (lf 1319069)) (node (lf 6241755149) (lf 1062930883168428052) (lf 6241755149) (lf 6241755149)) (node (lf 139104664461525) (lf 8707664924895688933396) (lf 139104664461525) (lf 139104664461525)) (lf 107215269134360))) (node (node (node (lf 92368641532036) (lf 1117005970372755534) (lf 92368641532036) (lf 92368641532036)) (node (lf 62125695688721) (lf 16912449612) (lf 62125695688721) (lf 62125695688721)) (node (lf 991257) (lf 1062954528037240892) (lf 991257) (lf 991257)) (node (lf 1056863) (lf 828755793683021866) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 9298275985030361579536) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1116992771199991862) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 103363220308016) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 990906279579582520) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736230924) (lf 1135043453861691416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 120955406639196) (lf 516143) (lf 516143)) (node (lf 16913375466) (lf 891813890684813324) (lf 16913375466) (lf 16913375466)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 7822239234749645635624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071971074416623758) (lf 1062954526426628132) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577781975) (lf 9002857866071852417044) (lf 16577781975) (lf 16577781975)) (lf 878307490923020316)))) (node (node (node (node (lf 1138821) (lf 14228414548) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 116559910174766) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 105015708942384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 114360215535652) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887797112474236461060) (lf 1116971880478343184) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579237) (lf 819750793317351470) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020317460381850) (lf 1098999268176199772) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067521) (lf 990893079265738800) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980840616371454885892) (lf 622616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261800) (lf 9150548936441364922432) (lf 136352328261800) (lf 136352328261800)) (node (lf 15906676901) (lf 114361826869308) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 1062970471626932316) (lf 3391803) (lf 3391803))) (node (node (lf 270363) (lf 136349911810076) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 114358605307916) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 8707854071681992327180) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 981891932828155950) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488267) (lf 16912449588) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241820693) (lf 860288695843356722) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658288700) (lf 7453331372673524531236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299813) (lf 954863182198259764) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766869) (lf 801722106659618836) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244301) (lf 990907372917112880) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 5100699672) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1117012562409111628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15436906664) (lf 6567707499954620760076) (lf 15436906664) (lf 15436906664)) (lf 3244363)) (node (node (lf 1237135) (lf 9297996768450533867548) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 860288693830090772) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528305913909) (lf 891806194640175124) (lf 66528305913909) (lf 66528305913909)) (lf 864780748316999696))) (node (node (node (lf 11208351879) (lf 954870336271843392) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 116561118134336) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211594469526) (lf 114362028589112) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104664527037) (lf 846767993437683750) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 114908697059469) (lf 864770298393133072) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 116553870311476) (lf 135801968418983) (lf 135801968418983)) (node (lf 17181573280) (lf 1062939681140604964) (lf 17181573280) (lf 17181573280)) (node (lf 3440925) (lf 9003001997752602951730) (lf 3440925) (lf 3440925))) (node (node (lf 14698111115) (lf 1135012667535654936) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 12818907184) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 8707610877302113878028) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 303139) (lf 11274911784) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 105014366699556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498644) (lf 7453313349478921994260) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 116561319460888))) (node (node (node (lf 5033517067) (lf 1117009268907638868) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 136353267253326) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357961290) (lf 13960265823) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974959) (lf 6936804527508742930474) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 864776894657298456) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 8043645209526441345082) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925283) (lf 129751499767856) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9002956965054864048184) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 7822176177757792567324) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 860268902083624972) (lf 1564847) (lf 1564847)) (node (lf 7584211047) (lf 8707691942095406694412) (lf 7584211047) (lf 7584211047)) (lf 3375473)) (node (node (lf 125355399856260) (lf 8043645199630836695080) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 8121131065) (lf 8707773011286746021908) (lf 8121131065) (lf 8121131065)) (lf 1135014318951071772)))) (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 136351119769646) (lf 31339370061861) (lf 31339370061861)) (node (lf 7852433491) (lf 13289119792) (lf 7852433491) (lf 7852433491)) (node (lf 16846250203) (lf 6789203550022498926628) (lf 16846250203) (lf 16846250203))) (node (node (lf 702640716170477700) (lf 702640710196887568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 95665028235310) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398229021) (lf 666609719791747084) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050873) (lf 990895278289027120) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 14630469656) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 9298276011418640646208) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023655) (lf 111063963074634) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 9003074068540780544074) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 6862972507520915324956) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 990868890211549196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691)) (lf 3416479))) (node (node (node (lf 303109) (lf 13086851124) (lf 303109) (lf 303109)) (node (lf 102816082649227) (lf 113261912113206) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 909832140035276850) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 9002857874867945439268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11745222795) (lf 119856431841296) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1135007169977434164) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 909808497716707348) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 1099008059235991600) (lf 3408145) (lf 3408145))) (node (node (lf 3825410069) (lf 138546787024920) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 8043735292514105196622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3408207)) (node (node (lf 2214830105) (lf 954848888547278876) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 909832138022010900) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676543674628493180980) (lf 108861583654932) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107212048302096))) (node (node (node (lf 13356032135) (lf 1116999922857476160) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 136352327729216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 712789) (lf 108864470483004) (lf 712789) (lf 712789)) (node (lf 9445872513900345131196) (lf 9002812839971183280166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 114909770817677) (lf 8043645186436697161744) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651826838) (lf 116555749425204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976162) (lf 828753600028540966) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3359007) (lf 909835988728627256) (lf 3359007) (lf 3359007))) (node (node (lf 33537050976269) (lf 963886874261880856) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551351550138) (lf 101164197339192) (lf 138551351550138) (lf 138551351550138)) (node (lf 68727060930637) (lf 909804095509233676) (lf 68727060930637) (lf 68727060930637)) (lf 3178845)) (node (node (lf 1351843) (lf 11275206696) (lf 1351843) (lf 1351843)) (node (lf 114912858300559) (lf 108862657781796) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 8707691946493453205524) (lf 8121147447) (lf 8121147447)) (lf 13087146008))) (node (node (node (lf 13624254603) (lf 1117010368419266646) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 114362766057546) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 114362498236458) (lf 2105591) (lf 2105591))) (node (node (lf 12013756563) (lf 1116978477548142616) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 954868679756578880) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 108863597641778) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 909835988997062716) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638229) (lf 9297915703657241051164) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 860280996711710732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943823) (lf 8117414146134136815628) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 56628540203047) (lf 8043735271623384268840) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469814947858) (lf 945860936248999974) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16712130745) (lf 9002956945263654748180) (lf 16712130745) (lf 16712130745)) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 12885426228) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 13960208432) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 8707664933691781955620) (lf 2072701) (lf 2072701))) (node (node (lf 85771571798148) (lf 7084306408210998558736) (lf 85771571798148) (lf 85771571798148)) (node (lf 64324987412501) (lf 7822284274044454305838) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556701) (lf 846753704886894604) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 114362765885488) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 95661001654296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 963886874261880908) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 990902977823473738) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 864776894657495068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1098955282677751820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 936838892378947604) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 878307492667850806) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 138550679928886) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960574963860) (lf 990896933328093234) (lf 120960574963860) (lf 120960574963860)) (node (lf 139105067049149) (lf 1098987171736354852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1187857) (lf 783705503489703952) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 963872580610506804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 90169080676388) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 7453331380370105925682) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 100063074762776) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 9298276023513268551766) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040960235) (lf 738667307924226060) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 4362346521) (lf 7896161312436369653788) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 945860935041040404) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104664576213) (lf 6789203541226405904404) (lf 139104664576213) (lf 139104664576213)) (lf 107214061027352))) (node (node (node (lf 79174032212100) (lf 117660831105100) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189333009) (lf 14362001484) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120885273) (lf 114361826533436) (lf 8120885273) (lf 8120885273)) (node (lf 9445872510601273245884) (lf 1062958374851543078) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 936836693155233932) (lf 7896161305839299887120) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813337) (lf 864791191529979958) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 846770197561311274) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 936859785516105784) (lf 3490079) (lf 3490079))) (node (node (lf 85837127537679366701088780) (lf 1117010363385823256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551351550108) (lf 111059801989194) (lf 138551351550108) (lf 138551351550108)) (node (lf 13429788193594314358860) (lf 1062926485121531916) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3514795)) (node (node (lf 1351717) (lf 819747494782468136) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 114360215920676) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 936852086518677524) (lf 16712130775) (lf 16712130775)) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 136352529055856) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 136353804124246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 1098989367538212938) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 108863596937264) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 954855485616750616) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 1116998268757835840) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693605) (lf 108864000294968) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 9002920938456868274236) (lf 3244337) (lf 3244337))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 860285394758287372) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040714415) (lf 1098987170125742092) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 127005338443943) (lf 981877085260431400) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 860285396771553322) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018041) (lf 6936723459416915230756) (lf 17249018041) (lf 17249018041)) (lf 13087719478))))) (node (node (node (node (node (lf 155659) (lf 1597516) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 105564793733166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 990885382885965866) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255135803) (lf 828752495148138532) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887797105876965343236) (lf 819734300642705424) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376418857106) (lf 16643981424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990912328639266970) (lf 134154378182751) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058960071049406) (lf 909828284765110320) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 46732801187861) (lf 12214255640) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780456) (lf 9150539929242110165056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2007269) (lf 1098979473275912248) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 9003074060844199149628) (lf 3424567) (lf 3424567))) (node (node (lf 8117288054694580748428) (lf 117658213859356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 108861047169036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323242032) (lf 9002920912068589207564) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 107214061273134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 14630469684) (lf 12416524425) (lf 12416524425)) (node (lf 696341) (lf 129755190755376) (lf 696341) (lf 696341)) (node (lf 68726792364093) (lf 936849888569131044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5301723147) (lf 95667175669776) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864357) (lf 9298276001523035996206) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853205) (lf 738671711876317204) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 120960238452784) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 100059182432280) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 981902372551442508) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711983273) (lf 1099008060578234476) (lf 16711983273) (lf 16711983273)) (lf 3293509)) (node (node (lf 1269911) (lf 1134992876326256668) (lf 1269911) (lf 1269911)) (node (lf 12175328513094859710474) (lf 105013292957716) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007157) (lf 7453232284685629177876) (lf 2007157) (lf 2007157)) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 878307492936286266) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 138550948364346) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 108864470450232) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653501) (lf 9003001990056021557284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1225005489071464462) (lf 79172353818640) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 101717107859607) (lf 105560632983604) (lf 101717107859607) (lf 101717107859607)) (node (lf 14765654176) (lf 909817293809729572) (lf 14765654176) (lf 14765654176)) (node (lf 3490073) (lf 9002920932959310135346) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 981890277923356696) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 105014367420452) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787)) (lf 3277145)) (node (node (lf 12953329809) (lf 100066832859176) (lf 12953329809) (lf 12953329809)) (node (lf 7315496973) (lf 1098983322371915796) (lf 7315496973) (lf 7315496973)) (node (lf 9298276040563618513108) (lf 9002812830075578630164) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 10939367448))) (node (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 116562057658446) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248285167640) (lf 1098983325056270396) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1007735) (lf 846770192460939306) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 756690501989793816) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 9298276005921082507318) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 13288669232) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 1062963873617641528) (lf 3260709) (lf 3260709))) (node (node (lf 86322065875085) (lf 92369446043676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 129751499767903) (lf 1581247) (lf 1581247)) (node (lf 138554371817700) (lf 7453313345080875483148) (lf 138554371817700) (lf 138554371817700)) (lf 3309933)) (node (node (lf 10773348927598900822020) (lf 8043600163634562908200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071970524325265550) (lf 1062939679261450276) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 909835986312708116) (lf 16577781943) (lf 16577781943)) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 117659421818926) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 101161445556272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 990882084149395492) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321394720907) (lf 1134986279256260624) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 837765192095268910) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 1098999263142862940) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 1062950674377408560) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980840616371656237060) (lf 13825064984) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 9298122889031309770816) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 990895281242079292) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 1099008064738984044) (lf 3440955) (lf 3440955))) (node (node (lf 270351) (lf 138548935098396) (lf 270351) (lf 270351)) (node (lf 696397) (lf 945860934504169484) (lf 696397) (lf 696397)) (node (lf 7852679251) (lf 9003074034455920082956) (lf 7852679251) (lf 7852679251)) (lf 3219847))) (node (node (node (lf 106501) (lf 107214061568046) (lf 106501) (lf 106501)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 860290894866645042) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 936852087592419364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956871) (lf 9664299024) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 963870381587218484) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 828743704423890964) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 1098993765584617520) (lf 3293453) (lf 3293453))) (node (node (lf 14429642887) (lf 117653515960344) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1135026961187029068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354878750888) (lf 6789068428839538032652) (lf 136354878750888) (lf 136354878750888)) (lf 3260747)) (node (node (lf 1564823) (lf 864776895462899740) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 860290892853379092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329169461) (lf 801722100888240148) (lf 68727329169461) (lf 68727329169461)) (lf 878307490117713936))) (node (node (node (lf 13355835527) (lf 981891934036115520) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 117660629778496) (lf 131403384971407) (lf 131403384971407)) (node (lf 135254360342678) (lf 114361558097976) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104664395965) (lf 114360349753382) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 114908697059465) (lf 7600923328666862616592) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 119852807847988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 1098968478159634468) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 9003074055346641010738) (lf 3473693) (lf 3473693))) (node (node (lf 14698373275) (lf 116553870311448) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 9127583792) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224444023324234301610) (lf 801717702841729036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755)) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 1504262754990153742) (lf 860285396368900132) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 1135041812513980628) (lf 936849887495389204) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 117658683621400))) (node (node (node (lf 9597722763) (lf 1135023667417153620) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132681310224) (lf 117661971955796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104575551798932480008470554) (lf 120959567388764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 909407) (lf 891813892698079274) (lf 909407) (lf 909407))) (node (node (lf 14161191059) (lf 85767007469592) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 9298023806540972556346) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 134149546344496) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8707854095871248138296) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 7895963154052764991516) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 666609717040283660) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 891816089708101644) (lf 7584211023) (lf 7584211023)) (lf 3408241)) (node (node (lf 1368103) (lf 981877083783921704) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 860288695038050342) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 9002920916466635718676) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 14631329882) (lf 1204359) (lf 1204359)) (node (lf 1333096279248805926) (lf 138550143057966) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 6241820755) (lf 13288333360) (lf 6241820755) (lf 6241820755)) (node (lf 16846250171) (lf 6936777502612443775012) (lf 16846250171) (lf 16846250171))) (node (node (lf 79174300680324) (lf 7084252365015470014480) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299827) (lf 1135002771930906670) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 738667313829806092) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 1062952873400696880) (lf 2105597) (lf 2105597))) (node (node (lf 954848892909928580) (lf 917528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 954876376337989708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892551) (lf 13960265864) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 1099008065410072684) (lf 3440961) (lf 3440961))) (node (node (lf 778267) (lf 8043564128240474112028) (lf 778267) (lf 778267)) (node (lf 963883583311200390) (lf 1062954524816015372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846332147) (lf 6789140490831622602772) (lf 16846332147) (lf 16846332147)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 116561319460916) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 116560447045686) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 114362028539954) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 909835987386449956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13892706443) (lf 9664593936) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 864793387331960884) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053717661) (lf 1062930885047582740) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457297) (lf 6936804531906789441586) (lf 3457297) (lf 3457297))) (node (node (lf 10330428900450345598996) (lf 864791188308672536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 9298276019115222040654) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 8117234002149041668108) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 2214830097) (lf 963856087936237596) (lf 2214830097) (lf 2214830097)) (node (lf 6241755211) (lf 909808494965243924) (lf 6241755211) (lf 6241755211)) (node (lf 112434676557187076642734132) (lf 114359141793812) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107212852920344))) (node (node (node (lf 92918464454791) (lf 1135014321366990912) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 138551351017536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167513) (lf 108864268394556) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513900345000124) (lf 6936804525309719674918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 114909770817673) (lf 9298023783451228373008) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653868811560468630) (lf 1135023662652096564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 846767998538055718) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 114362498351160) (lf 3408159) (lf 3408159))) (node (node (lf 51129237020685) (lf 116555749425176) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 105015978033212) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429734148749317144652) (lf 114358604922892) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3244381)) (node (node (lf 1368227) (lf 136350717116456) (lf 1368227) (lf 1368227)) (node (lf 131405666967751) (lf 909832139095752740) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 9002839851673342902292) (lf 7986667575) (lf 7986667575)) (lf 136352529055768))) (node (node (node (lf 11476787339) (lf 1135024766928781398) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 138552693194836) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 990902975072010314) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1098987172139008042) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 11274616856) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 963875879145537600) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 1062947377721999410) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 936859785784541244) (lf 3359023) (lf 3359023))) (node (node (lf 121506840682645) (lf 95667980976156) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288176160) (lf 765688908842614796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943791) (lf 8707709956493916209164) (lf 16040943791) (lf 16040943791)) (lf 3506545)) (node (node (lf 88859811084653856798556166) (lf 954855487496159272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668838203410) (lf 1062940778773078054) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 17249018101) (lf 9003001981259928535060) (lf 17249018101) (lf 17249018101)) (lf 1335348)))) (node (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 622644) (lf 12416524455) (lf 12416524455)) (node (lf 761941) (lf 13959422000) (lf 761941) (lf 761941)) (node (lf 68727732019261) (lf 9002812838871671652388) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1140973579) (lf 7822176171160722800656) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286629) (lf 9150449847353957941294) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718491165) (lf 909804099670196236) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105537) (lf 990902974870536240) (lf 2105537) (lf 2105537))) (node (node (lf 116558702747780) (lf 819750793317302296) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 981901273039798348) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 1062960571861532746) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 1319067) (lf 85767007666204) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 860277698713649172) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 954870335600754742) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 105565599039546) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134154714497172) (lf 990889780932476978) (lf 134154714497172) (lf 134154714497172)) (node (lf 141304224719085) (lf 8707773020082839044132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26939175854093) (lf 7084333429808762830864) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 1135009369000722484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 801730902752641060) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 8117414167024857743410) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 1116992771199516696) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1135043453861691504) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846266603) (lf 6789140486433576091660) (lf 16846266603) (lf 16846266603)) (lf 3227987)) (node (node (lf 4362346513) (lf 954848890426392604) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 990896931314827284) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028069) (lf 6936777493816350752788) (lf 139104933028069) (lf 139104933028069)) (lf 13086654488))) (node (node (node (lf 756683911430455428) (lf 119859854393420) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688745) (lf 14630469708) (lf 62125695688745) (lf 62125695688745)) (node (lf 991317) (lf 945860937725395004) (lf 991317) (lf 991317)) (node (lf 1056891) (lf 8707773021182350671910) (lf 1056891) (lf 1056891))) (node (node (lf 936836693155233928) (lf 954842293356625936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136309) (lf 9150449851752004452406) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 108863060770858) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8117477220718175928376) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280084) (lf 1135024762163740696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 13959757919) (lf 532543) (lf 532543)) (node (lf 138554371817700) (lf 1098955282677366796) (lf 138554371817700) (lf 138554371817700)) (lf 3162467)) (node (node (lf 10773132748219717271556) (lf 864783491727261736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 131405532717199) (lf 945860936114782244) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 7748479269057321205780) (lf 16712130743) (lf 16712130743)) (lf 13087506460))) (node (node (node (lf 13624500363) (lf 1135043458626453624) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 138552827412566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 115462680338514) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 114361155076144) (lf 2056383) (lf 2056383))) (node (node (lf 15944596496403) (lf 981877083783626776) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184567) (lf 1135012667535753280) (lf 136902151184567) (lf 136902151184567)) (node (lf 958565) (lf 909828288926007352) (lf 958565) (lf 958565)) (node (lf 3162419) (lf 1062963873886076988) (lf 3162419) (lf 3162419))) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118368) (lf 860288693293219852) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1076488969238724782) (lf 936859782563315724) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309941)) (node (node (lf 100616656707719) (lf 9298140890235679752232) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 860288695306485802) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315284664) (lf 936839992964333604) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 12483584058))))))
set_option maxRecDepth 524288 in
private def p26174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f4a7efc38d1fbd3efe29d8fbe9f2f071c7d54f8f87163e3a7c2c5a51f2d3dde1c58f769eaf13f47ab4f6f838a3dba7acc04b1eb13d060ed8f409ee30d847b8411983aa0462796c38b1f0912be2578f2c84ab0db412a41e983aa07a211dc1d9047508fe0ec823e847b076411e43b187160ec21d7c38b075d252e0ed894a85a30dac16842d586d60b5216bc36b05ad101e1c68406866b0da419a432f86d20cba196c369065908260eb8208840b075c102420b83ae082a120c1d904810a060ed8280850b076c142440f871a103a204c38d0811080e0eb820287370e241cd42cf86d60b3a169c36b05a52b7e1b48ade8513076c144428383b60a0a143c1db050d090e0ec8242873b0e241ce439987120e621cac38907290e5e1c4839687670e2c1d943b587160ed2206c38d08190e061b3838087070d9c1c1437f86ce0dfa7e4c1d91f9113ce2798fe0a003143c0f5435183860d427b4c1db1ed13d261b58f488ab3075c2ac47898a0e1722362c7890d893ffe077811c9ffb094c05c80b100b51b5e36b819c8a57141c2958ffb89c61722383c7890e0d1bc637b86f09ff3070c1c24ff78d7e1dfa128c68704a206ca7fac0b9016a009a7f9c4b10991102e1c6840a9fe3075428c8f95001608227f7c13b02bd05360a680ad03651b4e38f86d29fdb04fc30383ef08e13fae307832e8f0f1e243c34fe98a3214aa6c3c3b9078e361a7f3cdf708363c62205c5a508153f961c6843e9fc736ec20d8eae881703e42054fe189ca006c104433186d20cc27efc0ef08193f76009801b00b53f6e7eb8fd9809208227ebc5210a3a1a1a13ec1d304f92bc64e08af106762c1a7eac38d01de102a7e9c60f06613f461c6840a9f9f075c28c82049f9b028c125433386d20cca7e5c3690c1e0cca7e4c54d00fe09027e3c6890b5618b212cc36d04b13f161b381c306fd07b60ea850f03d9361612a8d838af615dc27a4ac983a201a411943878d3e0e1a559cab315920ee46c64ac9876e2ace6c283c31b0524ce49f893315922aac17c8ab295930b8c1748ac8926724fc499892705ca24aa7e1c04102291a9e29d86a71f7d3f060178fbc9f7f074403682329f7707547dd4fbd89f60e42393c75b0e4d1afe3ad86be9f7700fc0f646c18e521c443604fb989c2138c30d4f218a463c827dbc10702bd3ed61f480b307c53ece1b3869f03960e0a7d8c7750ee616227d7c69f03960e127d6c7930f2a1dba7d5c0b101b90d461a88fa98d320e127d3c68d06e93e960e383849f473e2c34a86869f0f07247c34f9d8d3e3e727d0c5f50bfa1a1a7cfc06d04611bfe3c686fe83d7075402081ea9f3b072c2664f9b8166036a7ccc4f50b72157a7cbc0f9081d0af61b182bc9f2b14243a04f938712013c05d839c9f23142401f87409f1f01d41d84f8d8ad2009c0a081b28def1e7c37b46cb8f2a1b2a3b6c76d0e653e2e305860909e93e260e38f878162037a04ec5450afd026604c800d0139081e0eb82069f0b01d41d94f2183ae3c82788c3670d3a0bfc1c34d7f9afe0eec1dc8d889aff3c441e38d7e9f0715241d983af003e184427a4f8186ce0e1a7bfc5070bf614aa7bec19501893dee09e84729ef315c40f8824a9eef01d41da44018c2210042444ca19a420f1c6504f758a0a15042b14f73807a3ccc0134f718c0e04fc18b4f6f896613227b6c3690c321a1a7b5c5c10cad3da62d280f905093d9e05881c701b13d9614e843101c6043256cc2f505ce2b627b1c03d02293d86076803d02fa04527afc18301353d763b286e49eb719442b24f5989ba135c1cc442f8c4210bc2da4f57839a00b40f34f558a6e155a7a9c1cd1ea30ab40f34f4f8a72155a7a6c32103651d963c087649e97188c2da4f498bd204c4169472b8e561e343904f47802a003402e4f45802a0034069805c9e8713fc019843107213d062d18619050d3cfe28082b103cd3cf62f48131089d3cee0868f398dce1af63b586bc8d571cac3c686aa9e6b17c42fb8686823f068c0d082590d020b5208cc50903d1019608f800f0231018e032800b00c515761c58f348ab3146410f82c700a20822267c55d099e156279bcf3302293cd62a6807f07653cce07580e90365095e1b682568cbb15f41f3465b8cb619cc32e4ee183b63b823b6c79f0ed91d8e3c6872a8e8307540f546f38f1a1bca352c6a50e811a9e1d386a70de91cc6395878d0ec51bbe3c786ee84a70db412946a78d4e1cc2376c78d0dd93cc60ea81ec8d6f1dd435b4569825604bc01345658ad213642b24f2f825a04a4013438586ce0e12796c60d1e57051c2444f29814609840634f2180aa082256fc34d03860e121bbc35f06ed252e07682848ba3015c02c80268b97174426d85ca927f24fc4a582f305be24da4a5c93f15be0b744a5493f85de0b6c176893e9dc303b42cd82849dbf0f141dd8ede9c2b0eec1e38ee09aeb35d46bb83c51e0535d61e383c31ae9078e0e681e28f6b38543da8f209e4f35846a0829b1af11ed63da8e35051a3b0270ace1505460a2c14f8e1e9e473c8c151829f1c2520be33c8673028a0cc23dac291054e385a3d5c7ab10a61ebc13288248f571eac41782610f693c96704829b1cf53c867908e159e4a0a5c1568e149e4b38ac1498eba9e47381c1568e909e43388475b829b1da51eae131826d0f553c7e026805103653c76209841f1be5) (q (ReplayFast.packedGroup 6 0x2fbc47c82e105ce24aa47cc8f905c6277a881c36b06ce0c12880d0f917da44045e4900117f20a747ca8ba2a20343e45f6836b06ce43fe14690fca00343e45f6836b06ce40045d1828f21fb0c145f74beb84b62faa87dc03b0a1e1d0287cc36906d60a0c140909b09b6166c0078ba30e822fe41588bc8a1ef0dac1b680490405428e2b890a2a1eb40e40f150f383b2075c12a50598b464162878c6050c5d077e01881dea1df16f42e28d82a1db15c41328588a1d719dc26650e98a86157a82ec0ab20b9439e0a786190911439634a85c10bfd438e34d85fea1c302b40578026a1bf12cc86ec69b1fd9436e8088378a11f072c84750d98bce0b5a86bc69b21ab0fac26645d78bae049c15f50d3838e432e18190caa1a3096481d867715bd433e1a18a448f37127c3cd50cda16e026a865c69d1f011e6e1a1879aa19315a422850c78ee61b3a7b9c07303b23dca229c13108a5431655983bb078e3c4a861c0f701e606ca860c55513b142fe2aa8a8aa17b155453150bb8016005404d50b9837a0d1c34682ed06e942de1b48145036542d60a28332a16715f405d83e4a09b426c3da4fb7827a12447db4533836e1a2c042904c8a6314c426b85329efb06dc35c86d11ef91b5601b809282b70fec22740bf82760d840db90b502b602fc85986d4a16b1b34859c6c5026d42c61f590938afa424a857c69f099142b62a58240a1571a7c7b750a98ee61602853c101036a057a852c6030c5d428e1328586a1430a6c677509f8072017284ec129059d3dc613b8f70a13703b414050998262114284bc265142942567fa8258890f0e341c58486a12702ec12c50918332031a39dc01702291b6636c873aa11f1a7c2654fcd9f9a031a846c2fd1f0219d433b9086a117041c0b250898da605823cdc13b0c0a1e6c0b04471827a11c2842c1f904aa094c3409084a10f07e412c9085835a0b527e0c0bb1f811ac63588728a0b70da482d508380723e0c01350818352037a83fc1470956062a83ec0ed023541ee0e48697099941e628781e8a0ef00ec83ac50d1e6141ce081815ca0e30ddc0b0906f8da21c6a836c5050ac541362aa904ca04b1a5c812500d8d2e4032835c0911f190c6609d8318828705040a1802686330d0c18c4fa9838e3ea2834c5850d76032239ac74d0e69419e33a867b0cb11da63588768a0cb1a5c3078658a0c7356c1db8d54a0c31a5c264505f874241762b983cca0b7184c19890598b3e1a1a82bc0411e614156017808aa0a70f141dd8e9ea0a3185c199504f8c1a12a432c504d814615c47bd504b82760cec0b0504986921a341bb50478cfa0cca18cc605063141162a1823ca0871a34820c3770c5e40fe3b58714a07b1c643b98584a077094c12c8577048140ae0ca902aa0731bac39450378dee1aca81ac4a9099140ce30383a108e540c630c848ca05f003c142502d807a0252815c3772022031280cc5550d16127c09e8603074218bc80c8472a0531d2c364479b8c5e1b4e369879a9efb3df40b050278a32081a812c1c5096a132a811c1c5099940860a3848aa03f148c1cd501d827a125c80dc60308e540663888798a02f3d742ad4663829e1864245458b8206057a2c2c58b0cc6161280ac1b920271a4c1bb50118d721c6a807c0b104ad403625a8feca01717143295009814a0f32803c0750135401638e8778a00707242644ff183921332363c6c70e353fb60e284c89fc70fbc2384fdb8d76031a7e6c7330d653f062be8256849715cc1254fa7884a3f8a7cfc0c70d7616227ccc6a50e490e1e1b383869f2b01047ca4f83808a011c0d9475f833a1d7a7bdc0c50b0e1aee35d877880b7005402d4f798c061e027b5c0a5018d3d9601d8f949ea713fc7094f3f816a094a794c0f90b4a0a1a128c36d04a136162858f988f470db46c247a183ae3f6a217c4f9085d1e7e12f8f788f3b12ec7f64795878e3f02353c06d0d4d1e4e1b28fcc8f1f0d7c7d3478d8a763e7a3c0c4bb1ef5047e0d2811e8efb00c479f47758a023d4a3aec38b1f051d6e0198f648ea31a547b541df839a077a1bcc35f06f109261b2824884670744119423183a208c238fc1bf1e510afe1b182be83ef073c0fb424b86ca092a15dc363057507960e681e483c307340f041e7839a079a13fc1d304fd0dd61af837486e70d7c1b9446f897611ba239c4bb08e50f3625f83cc88db12ec23646d98e3e1b6238ec71f0e391aee38f86ba833b1d740ce46d18eba1b4239cc75d0e711c463ae87508d731d7435c46c78eba1b1a004c71100111bae38886ea8d631c4435847498eb61d22357c75b0d5d1d0e3ad87428ee71dd43b947378eea1cda37cc7750df11dae3ca87928e9b1e543a6470d8f2a1c3236fc79f0dbd1aa63cf86a88e971e7c3a547338f3e1cca385c79f0e151c0e3cf87028ec31dac3be47598ed61d623a3c76b0e8d1d5e3c087568e5b1e0439646fd8f021bf2356c7810d591bee3c786fa89ab1e3426a46a18f1a1a8239ec78d0e7919c63d086708ebf1e8c33846df8f3a19c226ac75f09a91b763b084d4833b1b740ce46db8db6067236cc6df03391b5636c819c8d531b540ce40098d520022351c6a300111a8635080089ea3073427c8f50862f0d8418b431986c20c62238c4bb08e10f3e25f83ce9e3b109c78e4feb84363fc27f0c3691fd50e1e0e583869fb3075c7ec4fd386d2) (ReplayFast.packedGroup 6 0x445a3a1c247174d10be1b4842f152a2eac1498abb06221d0a54ac369034a06ac1b382ab15762b0c19d833d13422b5c25a8188885f10bc2138baa885f10bc2138742926f0cf450e477f8a1644023a1d113174910be149831106d20e3c55c43f5895e0fd42178bd1179e1d0c5e9829717d20dac1b387678bf60c223a1c369085e2f4c2578bcf16e2444c5e5831111f20db45b08a8e885f12bc5e78b7106d20d9c2178a95173d10be5b88743126e1dfc3b38be90b220a7421747678ece0da41b3911306aa2f2c30e864f0c9a2f845f283c309f62a5e29c855a926f00cc1b483670d7e1c9c49b8be906aa193c3268be117ca26661e18fbc926f0da41b3875b124f054c1a9442f89fe0da41b385b50c3a0d640c18be1085e15945f243f596e20fd45e7874317a60a2c47c82b506d60d9c555837117991d0e1b48367083e2f840c183528e030da41b5836715522aac19d899887eb2f3c47c82b516e20dac49b8b9f152e2ab45e7893716e22e7c54b892705b219e41b5868306ce0fd42ff893287eb23e415a843717be164c073827d0e021d0c22d83f4952f0da41b3828b152a2f4a493c8f9056a0dac4934937979e2dc454b88f9056a2f3409a836b06da0d9c49b891f04c2221a54bcbdb01a62d1a257cb4316962dc488c836906d60d9c140909b050600742cd8a9706aa2f7c5cf841b0cfe0da433c836706a6060c2578be10882194c8948bd708d629c254bc36909d20db41218bcb17d22f7c5cf841b11f22f4c1578a9716c3091c5e64a9786d20db41b38a93151e2a44220833d06762a5c25b899096970da41b591350506136c5a58fbb17352d2e1b4836b05020a0c26d84e906da0074121858d01c2458c5b088f9221a443c7dd8b7516f2091c218803305520dac1b68367151a2d2c548510f9f762db2886c36906d60a0c26d910d1f76088c5bf510b8d7e4572376c6ed03ed324647c836d06ce45825b0c4ff16860da41b584fb221e2fa45cd910b19212d0e2818b43225a2d848b18b43225a2db488c8b8f006a45ac47c916d841e2de28a9c015012d449e01b9126a267003c00e8094a25b0da41b58281001e007404b4b43806a458c88c88f916860b641089133177a44d45e3912d0832163c0f286e70ec2454a899c8f91686084401a82a503ca1b9c3b0916d22de44cc2cd8c84a2df10c4899858d22a716cc2f59152a2db23e401a8211054a079437486bf22322e3c8b3c0e5083645725a1c03522c644648b38b43171e2db48b58b61a26a2e6a5a1c03522322d0c8b6916f22d62d828b7d13516d145b60698679034a13328b5c2b122ca07925a1cb4301a62ee28b4c5050a51459e47c820f041a0dac1b38305181945962c7841d01ca1b8437486e70e7a1afc3b083f5021611742d94f4b883a163c7a5516386d20dac84d422f83ea08bc26a5161848e0dc4503515f83ca083c1088c0c9ef715547bd4c8596d2034c642514386d20db42a19142a2b7456c370515d826a042a89fcb75227e2e228adc763074d155e1328556a25b0a9c1588bac9f9f0b8c4554b5985c6280a47cc8f906d60db47e78221225a2d628acc36b06da3f3c10f822116a5455e3798232a2ab0ba417c8a30a2a70dac1b38932a2a3270c13089caa29f13842af514d8302045a8a5c5411e594526285864b0b8d451e39285910ec216ca8a2c00b002e046a8a1c073048545060348086a27f0da41b6913d8a9a01fc121513b8bd60c2461651398d421b840f2513789c20eca89ac36906d6443a0cec4bf01560672899c36906d60a0a898c3cb225f02f41f5512d86d60db4895c52300aa082a894c5411eed449e02e9125802a0252045c06b0dd21abc045512387a21572890c4751eed447e025839aa23b01b429d83a8a23719440c18358a2330da41b580f90b4a0a2288bc5410abd44563568086a2270da41b690f8a22329541718a3a97930da41b6904496970b94171810b1fee16ca54ac17d06a527765638261152923e64ee8bc911f208945a5510f8b360a0a885c50d1f75442619d8a1a97f30cec55f4bef86d20d9c1a941ed808207b25f6c06901152e8e0bf806493bb27745f68ba3051a0a6c5f78bf90bf64422356c6ad0dc944264ee8bed17460a348848bee97472e8c47c8227169544261b583670611441628385cca203166432585ce934f26744cd833d134d43e6039823aa003145c1cd4bf18b26039c1fa4ba397de23e410681af06d61a0c1b38933200200d4292850303ca2d2c5f886e900960e6c35f844f21f22e8c01c843721ff03bc08d50f9a20204d4213810aa0030dac1b38bef12662fd633c86830bfd277647c820d06d20dac1b382831ed2426c2cd8bf517462fe420e82b1006214040f286e70ec244142f5830912662fba47cc9dd17da43e447c4beb83ce16cc3b086e693bb40045e4836b06ce43fc47cc36b11f20d9c55589dd06da2faa87ec61d02a60d5a800c8f906d60db41b39001221a2fb488488f906d60d9c5fc8f9517464404019843122162aac2c8827d0e021bfc35f877b021616cc17c90fca21b0da41b582830502136c0078740a21743e414e8beca213442427f8bf8a21344242818bc8a21323e41b5836d06ce40068008aab13ba2fae5f58a8c91f30dac1b3830511f1441e3268354a20b0da41b582830b1a166c2d98bf8a2030da41b580e101c60a045f649df8b323f7a47cd10106ce))) (q (q (ReplayFast.packedGroup 6 0x1afc3b2810d02b21a845c9827f0866164c5c7422d845e08b41498299175d08b61178503006a10441168baf0dba038c37486bf021a054c5ab8b7118b508b61178503006a104447c836b06ce079c37486bf045a0ad412180e3021a1d9c26a424391f20da41b68278845f140c01a8bab185e0aac0f386e90d7e10440d783690d060d9c1178159187a10cc61d844f01ca090c55e845b0215090e1a1833b04f508be1b5836715261d9c616422d86d206940d5836b06ce090a07fc503006a10441b481a503560dac1b3877f045e08b46178c4303ce1ba437386bf0ec203fc121c70115522aac0c484b7067a2ad207fc0ff185e2eac1b3824302b20d0c19d8c3d04f712c45654243985e2eac20881a503560d9c087824304fa2672121c36b06ce0cf412140ff985e2eac2088369034a06ac1b38ab704f603fc4cd827d8966062207fcbab06d203fc494427b86d60d9c086810b0692090e171913b0b6d08b6281803508220da41b3822d178e319c07181e70dc21ba437586bf021a05646468243156e0d242588abe8487054c380831104863022116c8f906d20db41168baf04f3444c5d283110e862a3a116c5910a0600d447c836b06ce038c11686dd0dc21b9c37f876104fa16cc15a85eb06123112116c0e30b22140c01a822d03cd08be3bf8503006a2df45b68b831736038c0f38591045b1b8437486e70dfe1afc3b0827f0eb60d0c2da41f583e610441fa84af045a08bc13c8b7d16da07d45cd4279845e1dfc281803508220da41b385110dd21afc393839104f209ec0c184b106ad09ee33f83690cf20d9c13d865306ae054c08680e3187a0f0c62042798efe144437387610dd21afc281803506d20dac1b3830706a60d540a9861d021a038c6218c2d126617ac2db422f8a0600d4208836906ce08bc13c8aa1220e10ba13cc503006a104428886e90e4e0e4413c8aa1177e09ec1db8b4b176909e601a85110dd21afc1b4836704f230b44938a93882204d408745118a0600d48af88f884f3038c01a841111f21b8437486ff0d7e043408584d5056a09e413e44d582a62d4c5b88c4c84f3164c33c81a504f210cc2644279826a3142117c41111f22df45b68b7f01c60a6410881e522161ba2116c3f50a0600d40f98411095e09e45be8b6d01c60a640fa8b9b045a3ce411741f58b220a6407188f922da07d213cc3f503e612bc13c8b6108860da41b3911a860f1dfc281803517562f1c2c881e70dce1d842da861d0ac909e68898503006a104447c81cf035e1a0c183877f04f22eac5d28bc3178e14e42c881e70dc21ba426a87270a220e445d883b917722ed403a83d10762056c1ca4279860e1dfc281803508222a4c071827903ce1ba435f810d02a62da213cc503006a09e40f34a938efe140c01a841111f2073c6208c430efa45943748c3b0e4e0e441e183b9187a30dc61a84751f1e0f44618477f8efe2eac1588c42860f10445508307085f10bc5e18299188110be281803515260e4439486eb085e2b845d54a9384f610be14c8b42860f140c01a8411045e1ba435f8727072209ec11680e31686310213dcbbf07862f0a117c36906d60d9c0f2820d06aa1704183422d88220da41b58367021a054c1ab85c1061107d60188501045e07920f9c42f07ea12bc1168b6d084e12bc5be81f316ea038c14c8503006a23e41b4836b06da2ab455d8a9304f607c40f286e10dd607d25cbc3b9172d07ce0718299084e07ca5d6c6a90e2507ce47c836906d60db45568abb03e62a4a116c22d083e08b42138bbf154210945e34b9f837241c2116d113045a2e948898bfd0532288a117c36906ce1ba437386bf0ec2043487e85b4845b08b41178bab18860ac460588f906da091c5494b6996d23214893422d845e08b213cc59101c61ba437386bf0ec2042c23285b2845b1dfc5d688f906d20db45218a0d04f207ce11681f28eff0a6c14c8bc6845f140c01a822f0efe2eac5508bbf076e0e4439486eb15c11dfe03688f906da1dfc5cf829901c62eb454981f38a0600d40e781f103e644e25d6c36b146d2e7e1b48367220e31023bfc503006a0ee41c887290dd6079c14c8aa1168508be3bf8503006a30d41178bb496e3034c8934b6186d20d9c883477f8efe2d2c5e18c410a0600d41174b4b8c9a2a523bfc503006a2d2c5d58ae10dc21ba439e872707220f0c5df81830c9e12e42348475177a039c3bf4ae18a0600d41b5836703ce078c146820d15c22eb25a5c503006a2a845a1822f8532079c11786e09687140c01a836b06ce30f41e183910e521bac0f381e3054a08346168ae18bf60c1a550c36906ce060c32783568eff164c1fb442f87ea12bc2178c2f175e2e0c01a85030532038c36e86e90d7e1c9c3bf8c6515423ef408683b902a6316403a809b006e2d5a550c427175d1dfe01a8503185e2ebc14c86dd0dc2450c600822f083610b42188c5f18c21dfc633422f91f2073c1b4836b06da2ab455d8a9304f608ba36ec8f903ca083c608442f87ea12bc0d281ab085e2df40c2829316851a86188913f16ea038c1b5836d06ce05641a1833b1726156c5cb864b15c22a8413d81f48ab70ee429b855a83eb23e40e7836906da07d2121c8f9039e0da41b6836704f60cec54881f583ea07cc36e86a10a6a019c1214b4386d20d9c55cca1b143a0cec4bc442f87ea12bc2174a958a16) (ReplayFast.packedGroup 6 0x2d0e89f80b101b20c240d081c116860b5a815c4dd09b244fc0588bbf00e6026c0bc90b71e5e0c22789cf1304ca098c4564f13940e09b44534e3b83060262714c26d11753896861840e9a7f292c5288a4909260e8478940898cee38a404483810cfa142469f8a531c4a0dc42838655205638aa712c6770702294c33e85070caa2a2471289d50a4e44c45434e259c4219dc1c08a530d020bdc2ff8a869a7f19dc044838109b219f471d85070caa45bc52b826306e2285c2be8a65078e0ee469f8f2d1c4945be28385550c4645bc715517194aa42f650e82f3121538ee33b8089070219f471085070caa38ec7d28a570a4e453a71dc5071c6a388433b838122e2149c71d8555217a45ce17c890ca2e319dc1c0916aa2df0dc4524514f95160bbc51640898a0e0222885c105130940ce1e39164998f136426b868521ea03643e880b10afd02368a788ae811319f433b86550a12442c81980891512188c8b740899f5e19f433b86550a12442c81991710c46295c131826d142e22ec0588227011a022406c408d94ae098c50b826d1176023426c907114ca0ee4663408d8162037c044c1c1131e0d145164001811a00040445171a06645be1138ccea06719dc81986771f4a188c8b78385038e018c667516f8cee45ac7d2510b8a1219f433b8655221543360058053219945b602586dca217442c1138cc2a29f09b4524510b8cee442c5448fa593b2453c1348fa514ad442e8b684d9221629828b6cfaf22d715548b25161a2c222b4134889aa2cb292413489cca2c309ac13689caa2bf0f1c532515d93b215544e6514f93b209ac45d513b94a6295c2aa8a489c7717b452a4e29a276141c71d85091c52392415183710cee0e0450e4e3b9c7614248a1c227199944fe05882529c7719f433b86552276142471d90329eb30d1c5144e3ba27638ec13489d9068e271271dcfaf1396097c5038ccd0afa3d6471d513b8a1238ca589cb1322760bbc1768960a27728ac17c893096272c4c56382f3129144e61308a12a26328a42d582ef1da544b6126857e948f44b41a38339148d44b651f834114ad446e52a8a2b05da2462887c9cb13b20cf44e44d71877235c2886c3c707723512885c3c70772350471690711c5d441e1dd8d76a20301cc04b50f792ee098c4bf50f5833e06a406c50cf9e2a0eec6c7433389b6136433e833300e608fc04d8097049e051406a90ce9e7f15fc79f83b2a19f0cc485b82c31fef03c41424333866642d40a5809a9f873f0c7fb50af81a6426601b8096a0ff07040c2507187a63cb2834c04b0731418e2d78a28a0bf414c71d50339f6240cc544505387ae3d6280fc4d909ae407a825c1c101b141264ec89670692272a820c26714a540ce51483470696294c56f898a9f632a245228fb1067a3fe4529502b8c462a2280fc24d040e005411f4ff78cfa0cbc198824d00f608fa7e1c2c10f413ec64c590cf15113e1613590689e970abc7a547a1a1ee1e8261dc513187508be281822e9e7700b40f14b69805e2da2564c02f1591156e27d855a833b0d940ce4f398156417a600c13f20651e7e1b2879e825b04b46004ef9837241223c6c1c520fd1df634b8ff283a307443c641cd839a1df24efc43713bd32360cf81a901b9321603485390461319e23a83b498cb17a484c4c618a2614543434c5f8baa0af262dc50904513166039806f04ad31460e284c6989b0a941548cce9883139426e8528987b014c1cb4c3b8a7a141427a4c37844e018a61ac51b073130c63428681025e1144604c04f036530060ff82d497d3070405781b297cb2f9414d82991bd12f966e082b11d852f861128f6497bf23e41078b4c8fa302cc0d947cf8f9e1f4427a4bdb837206fc0de888097a70f0c1dc8ef891eb23d408289c0928b2f4c5eb8ac3020225125ebc107020624aa5e9c8ed133a04144d84bd18aea13d25e7c0a50ade0f3a5e5c1cb215d2f0e03e847d076908be01a822e977f01cc1204bbd8cee19f43294bb983860e0a5dac1b920952ec62cd85c883cb00c479d81e4975f17041ae4bab843a3f625d2c4e909b6159a5cdc073047d2e4e00e8114971f03b408a4b838a8609025bfc64f0b9d1b6636c83cc96fb00e410e8b75809201825b8c59b01da0a1a396c64d21d11ac65f686b11f790ea61dc85370e7e1a943968725075200047de4b6d89ae453a5b4c3bb072108be1c89039045d2d86274840e8a1f143c7dd4b4b86360d525a1c31b06a52b8601a90f507212b261e28390957f3fdc2da4abd86f22ad67d88718955b03b47e14aab871a3e12550c2b103c92a4e2869056951f127c04281b70d160d24136902b20e1266e30c814f066524a634686032081249e82990628eff015480f47678a320fd23a1c4e30a511c3638683168e031c0414d829d194d1c0665682b1197d1bfe7d0852e8ddf157c270853f0a7a3e848b446dd8a2e0e62351c60d09091a862a185628b2715041d945118a9a0ed226ac27d226212de03583c1010d114e79e828484fb01ac29b827c885f14e456443f5858208221abc60f0ca90c1e1f4839884ff1bbc351427d87820e9a13dc5e908a509e626c84d707a20e64121c015076508be01a81e6845b00f408e81f5803a026a0f9c20f03c5056623a8fde81ff0fd425781f3082200d428181f501fe08b45be8b6d17060a6407181e70dc21ba437286eb0dfe)) (q (ReplayFast.packedGroup 6 0x19dc8be919101620244047820123423b4416d91da86e307248c880b11396137426b8371221e42dc2b483951db1063604191610112136426b867723c20dbc0e3838523ce259c0c689d9069e2efc8e880bd09ee135c122913f04de410437d91c70dc600a40f146318cfa19dc247849b201506364e2867706de275405e84d909ee135c0c681e30dca1bf4137824523a1063636181c7070a0cdc16c80310c62275c8f4816382c606340b251e98b561a2c36686d10f0e1e647e386670bdd1b0e24f89cc8c6300c434582d905fe271c47b81b5024604dc36186cb0ed618c44e651e78cee071c1c291e583062f2a8f0c2d913aa020c8b086771396464434991e123ca0cdc8f1835d12ce06e41ba871b0da20724845864f0991422e5de8e412115478e05884dd23c547968f089d513961a4c8c882d90106458404484dd0cfa19dc8f2896703720d141ba871b0e2a1b443b591650c623e9432a86590b8a422e247908b13a118c62aa849f0c620ac40b251e58162478e0e0808f0122080418251e1a3b62752100c6851e5e42dc0d9903b02820804013516195ca0e1c8b08531138615f4572837b21ad477e0c08feca3033dbc4e851619f5e2b927d5c2b11f55410633e86770d0238e41284fab886208ba4e1c9c313aa22dc12e8a1295cb45844ea9041116d23261cc80b904a5230626c84d71f564602446c18306b9221e44688c1110a0b7c44348c185d20bcc460488d919228ac16e888c92c325845158ab105d224c24b0c96105e60b7c49e496195ca0b744b051dd80a2082265dc2131975255622c845f12a9475e26c84d71f2e46068c080dca38b38f46cd829d1c3146962538bcaa33301d404b517f9e520b5a6a3cd47077638fa8a1c037238d40ae058837b16ea40aa103c055040d38e60288e38a10b02d48cc4f938e02333a720c67d0cee45fa6fdc1a9234a094a1cec57d0d0a0e747c9801523892f0e2be83eb1f3924fe2be914282530fa48c140898252022484291dc811324fc11380890a1204a45e1893e9b23003400a806097872f0c54391d7122e0c2c22e8a7b1f3a414c6324bc3a3ae0dec4ea84d90cfa19dc17f87a100c639045e18917147228a426d84d909ae1a142bf8a13016607c48cf8dfb04ee29141a6898b0202364401c8f36a3af2754529826704b622dc50984d91c822f0e058857d0d0a19dc0e484cd0992034c530910d0aba2f0c129855903653c86024804705ad332618d82d6927f04a42848089127e141c664830314523c84543518d87d215fa664ccc90a613c868c68cce99932754283837b05fe28e448b8cc51e42333c65d842508b607c45398a7b1992284c86f8bcb07ae12c436e90d706b630c4190913ea3ab0c0c71151cd88ca2a1a892c00b224924fe094893f210b149c711ca871687119448b493f8252294c284808913aa099c12d88b7142615f466291cd0dba080479041298a1202245a191d7070e136c34091dd0a4e0884711918b23aa24fc84282d505a20c6c0948286a3af2d0c1c385091686477c293822923ae33028efcb4323bb141c33b86810bfe14c28edc9c504d228728ecc2ed1395475e8c5893303f247568da82f32361474e4e589c505da468a8cbd0bf14c5270e4e1825f04d6229a7c4c77d00c92d0e5a185090112136426b8f89186e39048cb91d18afe473e1f48f9ca397240c12f88f6a367097c5005197844e14c461b867d0cee0bfc3d0837b0afa02c48b6902b001a00e481d90d1069e366c8ce90330202465a819c9810aaa263a7c4c08916860dec28484d909ae46cc10f90331f12472c6638f89019a1364342857d227e2efc19081b3198a014c61a4f8989b2135c7c4503389b2135c6649033239715fc1eb8cc4a06740cc66451c580a640ec7a68252a3670dec29882ff2365470e00591c6a367136426b8cc51e4233241eb857f228730d41ca8015017230c481d832104a540ce2be83eaa057018434280151f06471489f4e39858e08224e1c89b04ca270a5a1c0890a12470c26c84d71c72089c8a18cc9168615fc1e983d7236646aa5a1c21f0a4e089c340857d168640ac00586dd198938e68e191910afa472c720916d1c72034c8198d42a397464426b8cc9239633148e6d13f016215f434086dd002a014c81d831b05ae0c128e5d1c91989402e80589d0a3930f5c02a8398a38f01c40b6809aa38b0c8481d51c3a2c247062939193237f11948bc51bd9106099448151bb9406099445551b985ca241c16a8131236f116448951b59216098c48151b3877238da711ce271c4633028d8d1a714a946be1eb91ad80aa1b72711d0531c4546ae52491a984c628228d3c2631429465617182e71395460e0e484d909ae3e1c8c1505fa32a4592720d05f1c814696190807b2075463633e86772319468e47b8269121546865188269138d467e342828505060c7407881b2a33b28b42aa8a1ea3370604032519980e6094a8cbc90d0aaa246a8cac55514ad464e485826d110546468c8826304d2270a8c8c9cb04be281a8c7c45d14f546362d685ab14e645fc5444f3f87a6157479f518b9456287417c89048f1742a43c55189915209b450e5187916209b45264cc7998e46160d680d89f133e248c1c0df230302cc2bf517f8962194a8bec1c71f0145ee52a826913ad45e652a917784da22e28bad097117145be50b8265117544c650082651151) (ReplayFast.packedGroup 6 0x16043b88787070e0b6417e913123763ebc0e585d5233e17bc14d85ad16d23b12046c4d909ae15fc7d783870396087c49f8d1880cf3c4c2be806709ae41a42a986ed078e0232376cf130afa0fac6bd455389ae019c789857d20d2141c113852722f23b642f68f0e879f1bb43704333802e0172033cf130afa091410684d909ee00d40f186e10de60ccc1f5808d0aa635fc2ae83b300ce02d411883cf04a5266e13688ae86673c4c2be83eb1a410636199818c8f4347541c346ad88ca220a1e7c57d049a07ec61a8e74866719dc04c8ff90386060c264418d831a294c45b8261142622dc041857d14d6294c05281bf0ad603043598733079d06368e08029811245840c68333038e475c26c84d7005246340e391d7198e414c0678677070a45f48158039122e47345148677070a136c17f919f08c229cc2e18be48053071c8eb83e90052083c0e391d7198e414c0678677070a45f426c84d70cfa15fc815800d0d5a266c3d082ff1232116463289129337243481d834f1236155472e46ad89b2071c6638677070a45f426b857f205600348eb83b30072033c5d18677070a136c33e87a1233e434481d834f0a0e1ab44cd8da3053636a24cdc101053240cc72946ada33a287c6a683bb1cbd00a60e391d7198e136427b84d7231a19dc0e3838522fa0dbc05e8245205609bc01486fb0dc6078a199c18d22c202241998a5313aa096c10a8a130afa02c453587010392037435689168f1f06e41a4878e8d5b414c53086770d0206f4230845b099229cc53d848f0966129c258844b13162a0454483ed027a0e841a4878f0d5a11ba199c33304d202241079161031a468c8c8857d01621c04525916509b219f433b81c901ba414c230845b0992293452784a7096231941d78a5114ae1e841d085551cbd1c060e480d88667474c8b081c9234645944e586930cee15ac0de870106660dd438c84610ee613244e8858109624302380c67708c24602361c46113a11ab63a687148667272c1998966899746444ea4333868a476a15dc02d22821ab40f14201827a4224852418da2c2022426d84d909ae19dc0c6820f040245f40e383850576473c2bf86c314520ccc4cd800b001e00f4380834f050e132a380ca2906b6275c10482ff1c451b0e15d8677038e0e148be84d909ae1b0c1a78bbf133644fc0058bb48d8715f415d8677038e0e1419b917d09b2135c1ad83331e5a1b0c380899b001600f44eb8bb584122e8e17f853093af44fc654831b0532334a4cdc09b238e01cc820913e8e0315f4516919d1442287c66d90192082053c51346c38afa260c819898119b6347c82083a1029e262215dc677038e0e1426c84d7011e05b40c182bb231a423a318c101026d132e283837183ba1c0465c829919f10cce33b81c7070a45f401b809b238e01cc8208ffc8577071c33b917d0162410486842018112063410a916109b2080415d8a5304b6284c2be8a611e5a072433b822d0666034c2664333877233fa15dc2010112063410a916109b209a48c8857d14960aec8b28f2d0c6212a452883a11dba034c67f42bba2c202240c68215040209a482f822d9dce034c682420181120634107916109b219f433b820114a6096c509857d14d608b48f1898b06ba29847968a290576193c25484b1150229cc5d183a1020e37bc6d38cb505361e841608dc2857745840e48677099108b633e8677045a4584100818d14a6096c50980b103920224107821501061a1433e8a890666262c0dc83490f1e1c5c38d87070da2298424f8bb502c229140c98139066206cc13a82c3057628e2199c201031a294c12d8a130afa458405881c909ba1364342808f012229847968333096605bc53981b30ad2245c22b8a7a866702440e486770996034c1b883331f610dc66888d0b077a343a100c089031a083c8b084d904d246442be8a4b0402478c4bf837122ca3cb48ed8631095212c45288a4d17460e840838cb501a637aa318c67d0cee141c329437192fe0cdc8c8857d1496072426b8a5706b245942aa901914a2053c8208e6101a6336a100c67d0cee08047d2822d8a0e1952100d1610112063413481c9041e0854100897f04d246442be8a4b09b218c41a18a3f045a034c83891650aaa336c68f901f0742266c528422d89b2460c1168e610c460dc2318c39d01a645ac688439d839243aa100c68b232215f405884dd09b21a142b5808f012208048b28f2d234215542c087710e0e175c5278569036605bc0a38d3e86e3141c731422d8cfa19dc7e1418d8106458426c867713aa06348be89cb232215f44e7837122ca3cb48068967037218c41ce833723b61b0c32784a90962422c4e989d1045a1b2409e83a1020e1d2c6f7841908dd1b0e8ed916512ce18c433e86770ca617148e989d1045a041c6e9439d92ce272c33e86770caa476c2e285bf068a2744116917b020e0bbc6e44371a2c2275433b818d22fa07248c8857d139e02c426e84db09b2135c342867d13b20dc44b39049073a0d648b28f2d0aaa40644e9814f091a122c0d990c3094e27447e8812f0262468c10491a1020644fc8ca8f731ba90e764ea86c3232215f44e791650aaa406478189d3094e274423091a286e327640e4867722fa46442be80b11396137426b8685011e02441009165234215541b889d702da06cc8ee856923460e748ca8ed893af)))) (q (q (ReplayFast.packedGroup 6 0x3c4c4e18bc3080645d453e84030cee3c4c1c391311f5e0cdc16c81cb237a3dbc53f84c9036a040424784b1094e45bc8f4815f027a284413288b497a315e45e84a7d8806270c7898bc314f929fe4bb8265112529f62018a7d237a118c8ba4a7d941a09944584403880600a453e89171032206c6c1857d0af6397c3408fc294fb100c7114a6993160d2454444039cc215f4014867714fa2f0c20190df196a072426484b1094e368c2be8bc321be19dc0e484c90962129c340857b0aee37ec6d3845b130e293c53f834914d1369e7e18fa509e932d653e84031cc22f0c2bb857b0afa00a43408da71f86464c22d8ffc880729f4730802920a6100c65a8e41922211544894cb58aee15ec2be8681203e2f961c7890c880715dc2bd857d0d02118422d8e7514ce296c5378fb11c82100c2cc900d075e29c4871806517ca0e841138cb4a0a7398453e8bc32326398453e8bc308c2461a820d1071df540ce00980210135390633b81c9099237ec05885770af615f433e86811f4a360c7d885a50806166425c90e3044e087c06c913f030605bc1988bbe99bf0d2c4bf4bc38396432a53ec57d005219dc5e18dfb039229f42648e151ede12c42538cdf08ca368e48588e912360d248194cdf8aee158c2bd857d0cee29b440f8ed114c639048cb8f6f151629544c683492032127c54184a708023c0c0a7835894fb2f0c0e485770af615f401486770d023ebc19b84c919be38547b784b1094e40cc22d846514fa368c7685033921e243481588e89c8343bc7204bc39786464c5e191bea057246c80c8914a03f3b5c7e18910a01707e418082709ffb293c13688b29b4f369c1368801100613d27e1c3fd1f63113c225812f07313e961c6838908953e4e8aa91109f1b076c1c685a509e93b6617e908d023f07e408f4ed78f721eec27a4ed1903a207c27a4e75901a203c27a4e7180160054731c16f01353986014857b0a59397e22d8a7a9cbb00dc0304a7988b6293a534ca6914ba261c53f901914f1388e03389169c2b385448c845f12213856230846514e937ee0ec81d7227d37ae5f289051222041c4744dc38c9e172a6d3c7a90f4e13d26d1c3fd089524fe228893f089535ee03b823e9a9b2cc42d68ad09a7f300439ac7351e71348e0f88da29a2b1b4c0af4d0f8b5e28aa66fd069072a0e64005804f1862471c06c4cdba17a0be41778904914f0e6402780d8913729241308a0884cf240c130890a84bb097413388ad04b6229a133c89b04bb4544133825d140d334e09882d6998f421481d49bf998e26fc4d24cc78202040c56a49bf820a26fa654c29b1a592f965f2910b12f12f96080810314452ed61b88f929747040447a4b43833e1222014c50500512856258844293af40342b2493f82561032460c12318bd1e163b587848f432f948e247718952122a37ecf13116e1bee89c8a528997132c8c88a5304b6284a376c90b1206098c48b46e39bf606ca27bd08521a2026a267c035072109ce799813284df1a1434082d7064a06ca116c3e91fe1019e2308a728053019c014822d150d00a626f8527005108b60338b42825303d40d940678252137c014822700cd063622d8a7c80cf137c014852700cd022617682e31431019e26f80290252019c33b917d045a0634131822109ae022450a857d227e41a476b80d30aba0234531408989be019c01481290442135c044857d227e41a476b80d30aba1194486808d9c2a35b41dc8d668113098c26f8067039219dc8be802900b2015c106808909ba136427b84d70d0a15fc8da83cb01660fa44608ee708ba2e6c507808d00ea3e3404d422d84e6137c01481290442019c05e820d011213dc2678245045a09ba267c4df00ce072433b917d09b2135c2bf8a0707d2230472c8b9b048e39c2139c67709be019c8be9170831b063448c82ed23150636110868105f246e2094c18d09be019c05e8029041a022426c84f709ae04a42bf824504e608b637d86e3006a078a0c6c22d09be019c26780b1031a1c02267c4df00ce136426b81290afd08b626f822d00ce331c0d18700845b133c26f808903ba00a4114820d09b241c4116824d048a135c8e484f7006a078c37086f319be074468a422d89b2133c83884d709be02240ee80290452472429385070cee019c8be91b123561bb411685ed1a4d1bb61dc8d14899f137c8c18066811b3b74738853700da02320c6c4d9011200a4033918320e20354066821f0a0e083427b857d227e42145df84cf031a00d40f186e90e4e346c68a86ad884a154e1dc8fbc8293053c0a4840c899f136410f913f177e42142be918301aa033468c818da19a1b72046c0350772456c0f14067811200a40c6808d0afa019c45b8a1304c21e84529408d87d60232138c13105a902360448029031a019c2938a870a0e136426b857f048a083427b808d044e41a46bd8f3b0dca1bf476b827105f2245a046c08900520634033820d09ee348401a81e30dd21b9439387651a4632847de9063099d019e0338553011a149c10684f7006a078c37487270dda24fc2be91750ee215f48ba83d30d5a099450483b9193d24fe1f586ec8ee3117c3ca46ed89ee083401a81e30dd21c9c04685071942348c2128fbc811b019c0468553844e0e1a046c52700ce083426d84f70ad600d40f186e90e4e328c690808d0afa0f6c1e991750d1e) (q (ReplayFast.packedGroup 6 0x3ec449f91db881a005c1cc51d7883e3aca884c3952212475628f8686a3a7318429451bfa37e14c2463c5190451230e46388c2a3a31dfc12c857d2211472634d84c89feb43cc0138ff5009209628e2c1bf06ed470634785888f0b1e143155189a31228a28dfc229237b146429451bb916229341368a72a117139c84551b988aa21b28dac4e3009d2a965528eb3086236e249bca1b126e28b202fc04b00bd46462a483aea2ff09a42b78588821f04c46328f3d040e45fa084c69b0999000e08780030211454628b852c8dff1414270853f0dfd11ce1d0856f0d16155424986030b021ddc388873908e606560ca83cc9e9713e47a5453384ca14ca28ec5470a3941c60bf9190a01706ec8a84a0b8bc2282a3b8c60d0ee123062ef900a85d30ba4460452389fa3cea138c5e904e1081e291820693e3151483846d9897e1b62377c5050ddd254e01b80d312a50f5e1eb8c3492a7409404d42fb9d1e0f1c6a842f793e20bdc4a98afc85ef0bdc17d89409ad30f146b4495385ea254a8d8c00f002e01828d5c425084e36ea8c5ca49231626028d1c01100320182896c04b186940162128427082637d2363c6c706e53e6e0d384889c5b1284391c7570e4535067168d40954b10b42158dba84b7096c1348aa49c8307241f48f9a942702c406c49e9a00a20f228ec51d2259278e5098e408df71bec48848fb91f627a417189e2a3434014809518388560e42802d0052305467e52689850676290a716c3bb1c59276e4ed89eb04c627da722c4131c8927c647d89f105f227a28cbcdd7083237427a9c5031ea54656218841b1dd9464601e84351ffd07d600781f48b6b163c2da518d8a2644e6282852ca02b29f484080df0fa2013a618c5751eee0f8242ac395186a215480a847918610f761ee809c9a4b104c2128d249e37104c2128f1aa02b30d442a8017081916962d29138956b1a4c55a9014a3170cec52051878ee61b6a204d0c308114616008801f01352156340851b1f624422172c2e510a937ce20c8df2907b1a4c1bc42e585ca0be441e51838d26160a8c0d0052025345607c843e8c5f3454317517b871a004c0129179822a10f242ac8550fad317e2a283d3075d0c5e62f8193062d4316256865295672acc1e290c4a2eb12ac7f6470d8b9210fa2c5c49d0b1502fe080812305d209dc09d80bf118219ac3868704a2e31554878516f834213228b5c4b10cad458619f83411365408625590208da70d2c3694165820205928adc2ab1be145562588658a2a306f40da88969d6f372475b82991c4145068998f62a27303e420649dd8952194a3d9c03700b91eb63d982630f59230e46188bc918f277413682651521230e463826311850b9641e82e50f81215642a82e310854446285855e825303c40944e1d839202cc1f480dc9b8b1a4c1ba4d9f8d220dd25d1cd9f053a387259cc59b05090f8605983e08d4f0c4435348f5974623d24aec29b1b8925564aa845b08ca118459c495592aa256422a895ca21f141c730510b803a0a1a884c51b072943260d091849d770a5475d50859da6372414e8eb697472e8c08389589f1b3e9486449ad86720d141a389ac94fb068453e4b0d8b363e32581cb0308b22c320b2c345210a41bc0b251078a0a3982736c6850cfa19dc6308e6109b215fa72bce57048e39b287bc545076501be038806f03651b8e342824d049e1b8a18ec0f5063a0a02027c04f0731398e0388e62a1df036405884caa1d701ec0d94b0d88aa2c1a581cb0d08be2c0a866c16701354306278840ca103067c84050bd81de04527c6cf8d087d429608086d29fe707247f94a1183422842369c603092e04f43694a8d85d22a32847c6cb02b929be2588bca907b1f14174883c9427118437d49cf868a3eda37dc45b14dd15e616e8a30880700f404d40298806273c50990890cee245c84786fb005208b48698a530cee29ac0e484c914c212c42538a2915122a0485c8f390e721c6a014c6fb139e423c48b8403142642240148677099645f48528a6b0af214b2852c2ff1472048c0e383650cee15ac25f80ab21be1324530898b094e06d48528a808df7273c2019089138622dc5e186faa14b0e8409e86d8a11f273c48b89cf00cd4236289852ca11700641cc489b913622ba842c1b9068a0dd2829c1d703aa08a2600c247141119c627184e90afd181e25f8c010c0e19c27feca4b14920e8452846d382be1b4c7e34fc38342113a73ac38d071209ec409497d92fa44244bc497d868a0ce44be4a7f8b921ed253ec1ad01bd28460d680dc84cf099c44140bf867e02fa505c3fd089d273e20189cf141646d23c5c68f0b5615543c585ee9417100c53e89cf2112434c8e549cf94fa100c33b9089139e072450890df2356132426690f70962129c1f48e751416368c1a590192115284620189cf08c2369a505d0851495273e8448a7d080619dc86989cf1ffa437c2308a7e939f071c1c2833721a6118453f90530992133425884a707d23f0c4e790191422097c4e949cf939e097c505508b9422098c5285089805239822b0c53d0ac142161318a0aa0bf075c0ed82d0a0a7273412f8a08a03f3ca479e4ffd92ce097c4bb4fc393b2097c50b46718e9a19c273aca5704c6285a730c5130a51388e13189769b4f28341318a4c9b4728741318a00996b14f42b14a7f941a097c4e84a7d8806) (ReplayFast.packedGroup 6 0xd449484ea387160e345528ea31d663abc235886aa523137401084eb00260e2c04b928b8ace4a2a946c02100260254946528f8d72031a351c38b071a1a8a946c4dd09d6158c1c5928b9566201a944c4ab090d36061d0808508263602943c57d07120e2c05d83e6a50b17747d2510d833e1322243c147090d197605d865c905f20bc7fc485b8776216a783c5a1080d351e8868d4697f30d244d349ad934e26b45fc4e3380c614c4929916c9b2b378c71982b11e0d0a5614a82ad20210a5614a8da1052e365214ac295055e387a23fc68708fe49fa941c6450c721a1a940c1c71e2149fe2ce840ca23f147c2f4911ea4fb497c6bf527b9412273412f8a6098f30f1c1dd8c789a8b00d40178d44a4f3147c2ee911ea4ef18cc2af527583920422939c53d0a7e1a1a938cd8309ea150c12b48f3937e23cc0838930a047177c8724edd82fe3142563c3b91db9252634d9022927b24f44a482e305ba2b1a937c3ff24db04ac92a526b8b7216fc27a5269839203728c7d18f122d252649882db12912a6616e8a98a2ef29548bb8a8695df0d2c57752678cee403a56ec3ff087d2ac62ee85e906150d5e34c8356927b2ac449e82ed15b9499621384251bf1498e11f823b0a960cc254ec5df05ad096e12d8a9d04be2c1203bc54300ed49860358086a4bf02cc05683b2a4bb0c445024077970608f403b8258a4b7192c8885259884a3aaa92bc0b104b149562ee844ea4a71a6c11645838c523eb42c14cd38bd2334a928ce81053236ea927c4750b494906219924088f7152423d83b4a49b0f448d6524b8a223f041d8524980f20f541d85247895601928c8c47b23214916024822100c1490e1e88398a483166423a840ca47f0a6c15682b11b7d4046808829905563b02808cde50526371a238c1f904b10fbe1f7866908e126a680880c28403125c10049a7934e26b48b089a8a47b14142af4ac988562b2291dc47513bd48d682c82889ef71a2c7bd52258a16158a7a4c44318ce10fa1cec1310bd23d2416b81f90619063e1ad8384819301d41ce8fb48187030c0c780c89f9b1a3409e8497173d2f3e0df826d014a3f345e751dda35a31928b8c29d1c2515ee3459170868302c489f8257036615ec8ee431786820c5a5dcc69d1771483e11d90eb80ee43aa8fbc21119c5465e23b84069a9b2bf423289409a1f46548cb47c9a3ee343c6a647c78f921f1c01350c18a820ed27bbc5250a4e13d2139c2730365133627384df0a51050e628814302fe071490784cd0cea19e4912923b2469050e9078c51096607142668675244a48d47d286790cee3e7408490250286284486084ed09e23ddc49f8fb522d9050e2b28fa5089e1144025814303661f4405680cb01620ec46bf8a4914c2282452d82630b9646aa860c0cb011e05bc7c1906a828703dc8608142a47705ac508844f247613c47ef523b9f4a113c0d980ef21c1362e20984251b1542fe85f8a86a47313ac26e855ea2e729248b98a62a46f138426c8528a44b024470e81c5241e314425984cd0cea024491a9237001e41a4271840d244948de5088450a46b07140848c510966255282bcc65040e09c213fc5df05a507de13f81f6a0530f448b64fb794720b8c48b478386da2822302cf330b1f00e408d441d8a12415a1fbc0e5083a163c1fb43cf879e078a18bc2df04ee175430286890b560c5c3c185ee862f1c0c38583168313051c0e284ab031111c624884708f3b12447db90290f3948ce2ee844a8b77170c2dd84f4a4633264652829b192d48be28b8394a45b1a5c25484c49f7b00dc7de522b838e0dfa914c5070a51489e0e484c68e87136c3a152259422113a81fd03f06ed2ee617f8bb88917487427a83ad0915488e25e89b68c33053c818840b0c320cc20b2c2ed02c9488628b911e972700345c94fc3821217747e146ab8d2e1aaa90fc1a9091940c60a79030a43b184430a84f487cb02cc1f2521b80fa0ed2011c0110046045a90cc5150bc213d290bc3a502ae1cbc90ac75909450eae34d84c480db12fc25d806d0a760eaa909c4e10ac5484634b84c4a41f12ac62843a5897e12ec1d2520d82fe40b27efc4351fbd056621a8158a41312ec90443f1897612f42c783f0a4171d1437581cc9f7b01d40134f99897612f420c858f1f323ef2904c62109413e667cc83f0874712fc25d853707450e9603583a4a40f055c25143f3897612f407283f2a40b0e943b18754a407012c0305007807a05fc80352018d320e020f9c50303e547fe2dc85bf17a11b3e1b585df0d0d1b362e98681057e07bc12c451180fe14420cccf1f041503060dd8101010a058c36686cf0d8a1adc09b8199018147f62328904a15b22a404289788bcb17942284323864642b2297c4e109b214ba8fdd05905052fae2808beaa3f347e4437887f0b5a20ea8fccd0f10da16ac41b4d0f8b52343a8fac55d23ea0eca4d1c49f0926268a2cec5a10b3a1a1a8fbcb25159a16ac59151f5816a095a8f9c2230231165e28c82088b2b165c2ca8686a3e3087c7f451ef8c1e0cd2125c0ab049547b62ed85d909e91aee349871f0d7643b286dc1bf21b5043e2f4810e8d5712c426244b7896e1aac13e50dba1b6031a8f5c26d107947a634e917ca3cf1a5432951e38892014c1cd4abf8bba11423adc4ff0eb6164455f46b1878e1ac28edc4e109d2476a8f0c4d709b6))) (q (q (ReplayFast.packedGroup 6 0x1bd43eb887910ca1c143f581b5027a067441881710f1e0ba443f4705a50a1f5c259846110d91bd60438fa507120e3422681a10716069c33d848d004a004c17486f50e0a12e408d81848e0b12cc23287b68deb3e9433a8389071a11340d085d304f64a1417281210dc60af438187130e12069c1c5867b091a06b434086f507120e2c1f380250036008400987c710be21640da813d0e0a067441342e989620ba237acfa50cea0e241c6844d0342174c13d928505ca048437182bd0e061c4c38487390e2206b434081a70cf6123c1c4838b07ce0e3424687050dea1cd43c78faf01891cd64338f3910f51c160b8878f10451bd64198829105a0e847bc46e387120e34942827b0f82119442142e585b20b92174d28505d21a8e230845f0fad0ba6942886d08ca1f32043c48f07120e2c1c683370e6a1b8c043827b1f4a1134942867b034e1ea424686a30c9e10fc41f886d0f9a21ac17487090da240343f3813d214d1a8e27784dd071a172421f883f10da1f34435886f23f20ba430186890c5a1dac38240878e6a021c434845b0f99021e01280130d46021a0afc1b9027a057a043c08709de13747f2864f0bf6172229dc6030d1a18b21f0c1011a4508ce3f681010f55021e37187350f7613bc012828706360c3c1c487bf07c2021c119853b0f8a35941528d328a770e241c58de7054a3b52119ce6f054a36b2043c01b00260e241c58d9b1c6e380c6a1803300d60eec29d82330dea1abc04380bd00ba33123dfc4ef004a0a1c18d830f0f7e0e241c58f0b1afa38f473b87c580d60eec01685030a761f841c847bf87120e2c3e28501054e3b546b287bf1cdd1f868ab87208f8b0e241c58e371c06350c27f87bf96d21c843798fbe8f771b8c1c487bb0f5e10e43df82a71d711efe1c48ec28f770e243d587af054a3ae23d7c3891c311eae1c48dc08dc71b8c3d4c18108811e5e2ef90e28dc71e5c39a86e28f2f13bc26e864f0b924a1441c874188b61efa39ac411004a004c1c68735229a401239ac41109de13745bf46e39fca20da351c18102290f8621c83e083c3140c0f0457b8bbe0b42279c14506590b961c182e4890f140c570446b97f226b2220c025002604521fac1010f8d0f86012801322990dfe34e83808643086c10442b38a06078a128c67b0ce617fa0c7c67b0ca903160c788570882063c42b80c50042004c8068094818b1ebc0c78857018a094425a832084a305c43d5838b04a103160c788570566213c0b887ab07160e340628d5508d63562128c9271091031606281710f56356a062c18f10ae0acc42781710f5620943d780a3091e12d425887e5109a06dc09e80c50d6a1b2c1284321909202143f2418f831e1f9419084b307e90c860c787e52512213c42484930c3a0e2442992390aaa3c320c7c84902e220941c4838b071a063c1a1884720620dfc42588530a660c843d7437f909e212424f8171104a0e8439a8f78831f21244298171104a0e241c585330f5e063c425832187d20f820c7c171104a15542b8868b093e0e2c1c69019109e40c4423857b21521e5a0b8c171031e121c40181c709e63b64371900f0d4602c41b6874106fe0c843d4474189e602c4371874104b11ea601281c700363e0433a87bb036513ce05886e304b2004c5ba84f28dc7006c00990331ece01840e38677070a1ea43718681004a006c76c87bb9f4a04ca3d4d0330162094c33b917d09ca3d9c5d58e7525021eec22e881e8d47071c01084eb06b609049338384890f05c40c78025004213ac009838d090e3ea41a78241201e1ea435184ad0c9e04740148fa7101d1ea67d4834f004202c481d869922fa071c1b6802509ca05440d98e390e830874279d0331ecd121e0c784418d2e072426484b107eb213423087c4856712a43514251a0e61f120b8c18f1006070405884ef004a137401084eb071a0d440b8848721a2094414284f30fc2432c12085c9201e19dc8448ff925160aca128c171090e0d4427784dd004213ac1c68ed925021724128834d0482403c9459089056711048fc8ea284a302c401090d10382006c27584e5070a0dfc33b83f5201e1f84120417185663b640e080b10036008427584e521a205c48078241069a1f841fa837e82e3070434086770cfa45f47fc82c702e20942159c0b109de009401084eb09ca0a1486887e10482403c33b917d1ff22eac0c18f66831f200c946818f0f521d0415947e1869a20ba3a0c4ef09ba12cc25a85cf24720e34411881b101e4a5478d470da47e4042159c4ef05660094142870d070e137400987410fc200942728fdd022a3dfc5da470d89de009426e8013071a0e1c18187eb0f6e045423187e709621c323d4c18f10064a343d487ba8fc70b2410447a98f521ff422e8e748f531ea476c87e310861f7e0e190ca8f531fe47ee87f105e213740098f3109de00943ef87fd103e0bfc5dc8cc103020d346578287053233c20c7c8031b021ea40db88071046054c27784dd09d613941c5838d03961a7c5e18faf031e3b5c768833720621fe48528816900f1ea44058085100d202e3f8880b04d6206a405d2871016029441181b7103615bc7bd88069b034a340a987a9250e00840098095096212a41c5838d1016205c4078d81100d4a36401929125194a2e26e84eb071605f494552958aaa201a949c4ef09ba0e342e4843aa523) (ReplayFast.packedGroup 6 0xb43ba46df89fe2b22354c1bf23d51a8e03983228c3f146c42a40bf867e02fa2c5c4e316190f9661883e4862b06d42c54165837a059215cc33922c10ade0dc89ce812709d465e401f856e024c40c86a3062a187c15c84df003e13b481283e90ac620141d98bd31d2d0c5615c84b501250ade04982b906a20ada189c5c706260984132885086271eb42e342b78c3e1bc439b85c706ca076c0eb81d90f4e206440080a30ae209940df86932026399c7268c130e260c4c18a86a9056e1b7c09086f50ff51a8e04982b90b8e098c1a888008d2309841bc461f81260ae41a881db03b20ae47f087ff0e0a2002049c0930fb904ee26f84e70a59024e04987a7230a3874404880503b6076415c8fe10ffe171c26f84ed0ac61c2440a8125892a34fa049cfaf024a1cdc04987fb02461ee2049c801027604942e382610d4606dc05180bd06ca076c00f81d70022024c3fd8805010a35846a58b85056a187a092c8010d4606dc0ed81d719a61cd40928691097a2042092c811024a1ee239bc2b903b607647f087fe8e6b0ae40ed81d91fc204ec3ff46918b8e0984051836503b6075c3548713238a0dcc34882d90af62072384c697209d1a8e7d786a306762002351c1db03b20ae47f08faf0d462112371c71b06e5187e5d6837289e3125c85342b99f5e076c0ec873510420ae43718349065a05143ee42b98e6a208415c861f09e2137c3fb85c90e6e1c2230fc7f7068e1cdc2fd870885731cd4410868d0b8e0d940ed81d70f7206f43af857b0ff62064171857104c620f43a089e91c96303c73c87130c3e0ae436f475f8fee13c40ed81d509be29fa3a0c5c703ae076472b8e828e13171c0eb81d90e111cde37885c703b607540eb81d91e4a0a6c70082471bf91cd67d788008e133a6472d82471ce51bc62e381db03ae07647348e7b048e3942371c6e31001085e0178bec83e307c43cf86f1042d0ade18a82b705721d7a382c3390fed1c0e8f783528deb174c16b46e3867a1ffa351c7dd06761ffa303c6731fd9171e3fa85339bf643cc0eb909303b2094c0d1867721a913be2a8858489d71b2c38a837289cb3c14718829b1d7d13763068656891b07243be446f8826109c6e844558a3208847ec44418ade09ea1fac07520590f86216841b1dd50e361a389ba87173c9474c438985362faa198c34315950ba66aa83c71d410b965ed837284f71a4c55e4275a3ee3342125c71f206e1e4a119c67d0cad074e2ef82d4832b3b7c6b541719d620ee474f411d9b0e433a073cbd31df60edc78140a9816211c2053c26b1f3d009639c87110742065480d401b83de092a009c3431fdd00261c4838d002611340d080091f4a19d42644013801213bc26e84eb09ca006c3e78013201a4374949887508c621a2009c009004a004c1c69179003600240128013071a21a408b8f1c8037002400d917b0465006e004801b201a4a4c054401ba1ba0026004801b014d02a622c91b8801300240a982e8814f0b94004d0330011021e21284131dd9002600484dd00263cc2010c69304c61622004c00900371164043869b046612cc25884a72472006c22d87d50f6e1f643e98555023a0e843e59287045a1ef429987a48037009400d80210026116c3e3408788b61f5a004c8130012009400d802100261f1c942846510c10026409928509de13741c68009010e48e405387b70faa1f6425985550f9a171c78d40a7a50a029c23283e0814f48e427784dd071a104423185c710fe09ec43e4087a01a12c43db84610fcd00264099285010e09d40e9846101ce204c043827503a611841c4838d089a04843719285091e029c05481b506c60e2c1d08d4500121d3c39b905d08ca21fc418887d20320d240b841d382a60e247d2868107160e3422681ad07ce069c33d848d0dc60d8c2e99285091e009400987d70fa61f2c3ea868f0ade181c3e18331066e40643ec84b10c9e1f3408b900481cf12c4232886c81530e241c6844d034e0e2c7d2867b091a4a142328878814f0e247d2868107160e3422681ad07ce4a142328864801304f40e9878108de19a40738bf10db21d1405380a900110ba694282e907c211943db84b30f990f8643684b30fd50ba694286a2833b0eec77e40c58692429c83790b8810f067404380c50fd20b96259886909de137427584e508c21f3a13dc5551e35031604380c50467116c22a87cc823b0e241c58f08818b12cc22d87b6810f021c2f58c40810f0674043811d10ea1a6c06288690962129c42e887710e208cc13d8863203221ca13dd287045a20ac3d8853310e508ce1a58838818b054c27780250036137427584e50026104437a823302e203144158fb306060bfc3e781170fe6082441c8841050a0f82119c34510710476043827b0466047406283450ff104760a984ef004a004c7d98741023a0b9414282ff23710b963d582ab0f5d08ce13d8153010e12c417280c51f6608cc1a58740846713bc012801310fe0bfc3ec883b022a0a14119427b810e009400d8021002609ec17483bb0e06110421c883507ea0e246ec470382a61bd442d827a8deb0094009838d0822109c209811d1bbd11061c6843f02a61102174c3891add0b961a4882284f70e241c58ef4833b021c1c4838b071a09ec7d2844d250a174c33a867b0d0204840d381a1035a12341f382e50dc60af438487030e26)) (q (ReplayFast.packedGroup 6 0x140607e850099ab348c66f8a5698130c5c484481f84ea330207dc59901f51cde1dc881e84eb09d439b821519a920fe18f828280fb01f41d84213907e084c6044cd9811e02440134ccb99b2083c6654d4b845e3822699cd3312151c361ae870d06a9351617a82e1120d0d0e1a18a3e9a8716548824d39869225e269ac67d0cb134ce48d834911d1348e1a38345131d347677f83c71ae51c0e381835c822f00e48d881169397272c47b82e3138d334647c8fd698b730f410390d9072931064868a5d08ba298a61dc1a7010218a2618c40b2009304e1b58629004e06cc07a82d693cb27ac17189e490c33e0c4304c0f9ad23b92604ce0d1c9e08447444bf986d206ca5f8cf33218610fa5f6c3b31afd2fae2a5868697bf1b748e1882097a70f1c6b84bd1847621e49074bbd9b660ac474c41338bba04ca5dcc135195525764ae8c9a975b06b42ac825895330c6c14184e9177d247e1148c5b1f75155e2ab891f05e62a6248fc91f1245111e2238686975731847bf4ba3a28642025c2c17d14fd2dfe27f850309f639224d6c5070c6e474a19ac3350c2626b22e4c5070b2a1722396c4271bed191e2a190e90e5a1eec32385fe968f49cc2b14b0d8a0a45a45b686470c76474a038c03d00e12b8612682289597495c564c6810cee17fa562c6130c2e1f1a2f2c5170bc9114634181af08a12af67a6920e8f7b023c3de491f85be247a557c06f013521e600a88788da704043694aa18b3a3f420d8c1a5036203624abc23b047a003426c8f3091e726fc47989568c933c7c1014151953a01bc0a8463d8c7a192254ec0d5019a06ca2f1c5e30d0d2a3633d831f05a51efe00a87be94ff07d47b142099fae08222f0cf690bc118c62168630939f18c42188fe68f7f002c3df49bb89d209024d6c61709e9257609a8c94925f430c7e846498c921a1a493c3bb1bd9226669c83b91a69225621684311de122062158dd287331f3c1cc45e38bce178c27a487f8a921a1a2fcc5f30bf21a1a43ec07704a921ee2a184f490f3007409948778c76191c34348758a123eea439c0df036240522b3d2732506159a438d0f520fd21be8178f308fc715746bf45218a421f8a436c135196121ae10d8118833307bc47c81b30c520662434c6950ca9219e31481b28f7f005c3df4865806e4912431c17b02de06ca430c1330365217e76982b11b9121760768838907720ec780485b8f761e9242ccfa90ac903760e380dc90af0e0434e852890ab0aa471a48538a0a484c29446278a8641b22c8c6210c4e3a62280c5010b2121464288853110a041c44048538206041444a4851911623140808898909f15bc55a484d9b4628a2425c2a50552384a424c2a51c19155e5158a8d123914de29b85568a030ac492840318a0200c45504847958a24bc1718aae908b00b493048438bba3ec2420c5bb104920fe7138e89041e3962109c213042a37fa41dc2b11bb920e682c82848907120c3ba481d80d6207241bc2ab055a36ea41ac505222d1fa65f490ba81b71eb406d470d838242da1d6c70d0fd2366211ac3ad0c2a487c1f3414b846a052c8238256906714148a8483186363ca2417c697206911e6223847708f220b634387f107ad133e28184ce9057059c0d946318c62105c2158df48c6337cc6fb44eb83720bb431842b783720d1427582b6905334741e28c9e904f167471248258f7617fa411c1671e6d20863f88398809301241109026903f3d747aa481d9eae00b488a481b89c6136c296481789c6173240ac0490ecf087c3b34813803a090239dc00b0e750c8628c8320902300e408a480f8a3214b23adc29d0eb5202e0f085032072133a403c4e909b6158a401c00b22a51fde5d182b112b9016e006805a82cb1a3424f808502c907ae28481ea8bc31784095844c803300643fb44f18d16155485144e78bba17fa26fc13d09e1006600c84cc862734f46a7829b1abd0066273831309be0064008805d03b607543fc44e789ce04ea3ffce911c0e0a6c73c44df89be04ea273c01900220c0c02e905289bf137c2738529003207540eb801100ba17ec11447fd8aaa27a23fcccbd0feb42846704731952e1cc488e47f39b7636bc14d8d928b9f141c2e747f180a630223f6c0851ef91fae3d3818680ff01fc2a6823e8fd338d414e8e168fcf42ec06c41498c9e16640a48fd28fcb43942e08fa10f5e2ef20f5c22303d517862258c650bc20a12038c07121991f8625384c90342056a3ecc1bb1fb647023ebc51903ae141c3eac5f71e6a16542a584f48fa71464110852c8f9f146c8ea4009801249c23e6c00924d51f2e00490948f8f00247bb45bb801216ea3e2c0091f79122e004848a8f87002490e47c1801248623dfc0091fe91ef6004906a8f7700248f647b7801247fa3d8c00917a11ebe0048c3a8f5b002487047ab80123dca3d4c0091b051e9e00490828f4700243d147a580123e8a3cfc0091b091e4e0048f8a8c5300247974569801215a22e8c0090ba1009e004802689eb002427a4025892615bc2aa868b0c0600943cc86288b43168423b840e8b2345c470243898b220e223bac1ab0d0d1d7e0ed81d71539162e26d858a8d2306fc34840218ae20082235c36f08d50a5619b82948e830d247e640c987d2032239bc20f23ed1cd630690c483e700d40f942b3806a0aca382c5a1232d1bd65ef8b468de3) (ReplayFast.packedGroup 6 0x27841348ad484b72054161825b050e09bc89f425b858230c492b825a8b87016c03180cf000214c48d187f308aa206c44c85fb0b8647a42f148998fe6018c02d91b110360a1429880d70efa36b422a8be107d2364434d9003094e0ec42f580011c66249c93d811d1a8e22646a4820f1389249e3f9806308aa000447dc02924ad1fce031805b2362468c29880cf000238cc9408c65103635842e187f2913310fc7b487a08fe71f4c2f1cd71099515ee6ef85ba832b3b7c0ca83b71acd06362bd818d123115ee22c8465122512b644c83c7124d0c7e285927324ed00066c88000863b21fc1d741c3902248ac0c081c28003000401c91b1023614c486f881085e3289422d8904800300046be831f0a62018c18e91e905e1000603185311afa12b418e85df20be1a6c8018d850a0e423429685e30c6a000218ec5310bf612b2130c285050220e418e867106360982256c57b1afa0c7c298806300b646ac3f991e9095a35123f9d1ab0af635f418f853100c6016c18283670d3a24441f490030fe60ba423d90f71f411fce8d585eb08b62c745f0916d0fe63da4919457b8a62177c87191ab00c614c49408d7d063e016c16c8d8507d20ecc1748b21162e253c49c8af4896f06f413d44838906348a207cdb5051e39f21feca1d120a0bd44e2431f8a62468c2078d8507fa17042dd80018a0e42343e9853100c617ec8f485f71b0a0004174854908f62bbc79a4001a362468c00085e30af63d047dc831f1bce299450f8a49068e3a0a1fec43f1b0a2f8420791b1082237ec29885eb00c63d2417487f311f644648d8805b01ae033c05e83fd050e0a1463281311bce06cc02583d7096e0ca47d047f39bf61fca000d0fb23622ce41708e1b0001276e21f84431e9211d45b048fb8b163582207d1b1234614c42828d85231a14b43dd8e0109c6103c22185e5035e4a0c5b6484b9672166c078c0f501e22fe414147e39096381c6d882b11d211d7e794843a8d6321fc1da429d9b623a4414e8e788a9315241e183c51ab9152675883c71ab514be3588e6485e30bc44e582fa85e30b847128a5a85d70bc4175890a85d323ec17440dd883e109c6dc405b9ba2016c1b380dd00c615244ed852f1c4d152602d80631f2e49ec3af452f8a8a15247d0852e8ebf018c02d8dff22da3a6a06ec06300b603740568dff1c31016e02d875f1c6628443f18d5894232b943af405b9ba21d7c298927500b6380c2c9475f9eca284469c8e0d0ebe2df42838e3096fb3aac92c82a7045d28462828e308ebf3d947448c1d0ebe35cc69c475f9c1a140c744830d060a177c0318a110ebe32346ab802f0bf63aac92c83910e521bac6c891b116fa07346db4e31a2a23a6a713d1e90a5e276a3f5c64d2401070e1b3881103861fac7e24e25884e36c270dce071b620a6473c4e198b263742701ce3321660972700c5c1222137ce1b380291be521fe2a2887e8fd705a43f54dff81660372202c40524a937f6014900f09952df61b58b7c9bf700cc0178d2a9097212c6c982a71b7537b61578e129b07476447b47bf80521efc2654849909236da5becb7d1b060b5a6e8c06324d23e7405884cb00c649d47ce830d1c3a37ec6e8916d1bd937ee0318ff10d2e15926fbc455060a2b2a6fac7a510ee007a6c1c0391b062e3a5decbbd1c1137ce43b8fa89a2b03b468a4ded85ee3a126f3ca1f139a0bc44864ddf8a96151c2fc493b86d6177c93947f39ea624ec280c5010fe537466ab8e9d07823aa26e0c5dd1b45352601a8425071235241e38e529b5b361491e4da39ac23f44802825a9b3719a48214d1f87a244dc83446578d2a195a2f1c36b0bc51f8e01484cb201e42cc3f149dba4fa037247dc3b90776357240ec029201d045e87b847b0d0d00066a8802f1d1e13ec03180bd2362347c703841103ce20743748e870d5e00040a981171b6223ec21881571d22490474649cb93b6272a6b7c0351add361e29891e900c5361627084d90a59351603180bd1aa200bc74284b79aa23a3c8b69029079612dc74349db9a8a28c4173890a84b7096c4ed493b845e0e4470991471c0924e60de844084d722bc4e6826b14c112b649c893b15b60b9c488440f887e110c20784ad2479360e0e087a691f736c420d8e8a85c30b8447d4d81884a475a6bec5051aca14b26b9c6ff20d935c63d482589adf00bc69e4d698a1618fc5a34d6589ae484a6b0c443087e129c2074d59a2ca2982618c411186100262998008829310cc0a447cba1e61f2a668c69322fd1d6e218875a8d6300bc358458b89d2162a3d1c5330f4520fe2d1883e846b15d411a414b816a052a2c1c31b09b613648858240868307bc66841f78d16160a0e7c1cf03ed09861b6834084970984125479d867e1e7237fc53d0dfd2b6615582ad1bad2b1e5638ee68e5b107c212872c81f7166c07d42e195b20b82369c1b50da5304e7908c129aab0ab414b8e1a9a73355c1e38ea89a3f08bc7034b0785e62c1a4acc2ef05da25624f2c59d089d24e64f288fc85c32504170893895df309c1e38b7892770bd4170893a956f0f1c6824829877e20a20b1d06f02c51a2634485ab0bdd0cc61988ab685730ae45774ca38ad2113a40ec3c11039327e6758c9f0772328a675c3c70776347a665cccb19d5348e861927e99b7336c88d4cdfa3ba09c2523ca2d1a72287249bca47126d))))) (q (q (q (ReplayFast.packedGroup 6 0x20455f4d9da01a01926cbc1a71fa535ee1a0820a91d723ac51549cb9d5a106475947b59b2635ec3da836920b1074e4e581d28fd31fa440148238356208a6c9d04d0f7d333e8928cce9ae314cc6b84d918872370a1abc34f06ad10160958404849f151c127487b83b221ea5efc51717bd054606a8150935b190c4d6419983ae0662411c19f1045361e52b8e291511360e3df8b8f0f6935ee3df894b0f6935e650b88bb04ca2a22040c1a7035a020243ec25910fa06a47e94d73822604440134d6d92ee09944c54961a26228a2443c55712c20994443499b9492266c5304d5d810a22c25dcc02910fa1bf24dec4251c89204e409868690f300a412a86fc8b87170c43c90c081eb0a1414180f51f95137634b84a909b9093e1278d7a8b87170c4de90c095b30a5c702491d83f209c242ac91d14551efe3df8bb915b221546cc4ad985460a846d047bf8f7e2b6471582af1b2d32966ae8ca497730a9414f82a71bc90b465dc9084859f0b441678d6b8cea45ba223c435088d359e84786b49abb35746dd82a11d31357615182a91b65247617982f9123923ae4ce82f911d532967418e91055e36c264bc2b1197924ae22b892a992b325c64a82b11949356e34b879322d5355611380009a93334c4aa4333801e0cca6a3c4a7076935161b482809a83012c1eb4ccf803244cc3e2421d843a000265fc04b0f65316e34b9002934f2324895488592622214132891c91e3334c62d48c99f8223221cbd1d1017202ec1cb48c9934e46b426b88c8907720ec478463f8c6618fc8e94cbb880e4012223c59d088d30c67e0900f04ae0fac0d1810895d7424c92b83ea8cbb3f04288865c81d33d8c8a080e901d62a72551c77f1e7a44aa4d8cac315d60cfc4d849a79f8246b43d191b504a5164e75383c51aad11ae2b8856f154501e603c859286630b0c1628c310eea06ca15cc331134e11ac15c433188d60cc44d34c8d9dc23da421e419d9a823c9c1dd819d05363af22bfc57f0d0d08ce33b823298d7400c1f54c3b9d8e0eec6b1419d833a35e22bfc3410afd304e28a9282888f3f7c23b84471825020604085688b47426c4a585a3216930c60d98329050d30763068f06865f0cbc19686732219304e2ce8fd492d725ac24e849b13e525ae4ba849912d5248620f8920907b40f441e4921884a104c78c44e5924213925fccccf052e32fa54fc08501852a4669883bb1bb52706203867107f920ee41d89c08dff1bfc91e49219aaa391c1498ecc8b87150490d40f181e20a121d6c3ad0b86390c1578d9c85e72a4454f82f312410b7e16f82dd05e628ea409c54b064e204c91a4bb997720aa41488dbe97732ee46f24beb802e40025dcc28f1d812e8e3c98654816f1fc40d98821016e009a55ecd7b15792df62318a6284870e541cb84e104852dd66a883c51d192d86499827103192b46486846514c52b0647482e312f529764418fcf1159289674c8e970c423a52508cef707723bfa16fc90712320b7c482489d84520baa44ac89d11220d244524881912a22046eb49e5a2262fac5df49cf956e326a4e5c1ad187526f603c81b2933f267c1e283c71ddd267e6b683c31ad524e630783528f830a5c1578dbc8b7b16f42e284f4812b01bc04a451d8bca13d43e089e48903341c1588cae87fb167420342eb9afa0e1c17585310d3624e4801848107d207241fe8d85070e338c13084cb1ab2456480791f50a3a02340058e631e3d24e6298838715ca338c4e585df0c8e141c87144818a620e1c93a8480924f45744ea479d915e29744c08a5f14b6287c52081b70f3923ee5dc8ce28a3b165c28e85df11df1f5c8714899876e3a82413cd610ce2209a41dc45d1379207e8d6883a8fab04a4142475f83b21f521fecac90a0e423213acf230ebe0ff474c40938126207c13a8cba90bf318427a483b84e20e5461e851f05a9191e296851719cd16de2a3854b1e6916c60ec864689a316dc26885b0902b06f441e48118bee17c43d285950b9d1fbe1488e048f7f217c71043fd854e3822143c129050d0bae1fe82eb1b051d7e7918e828c630a147b4926c8bc74674514448195ca33a21efc87f076612041ef81b28b870ab48ad43ad907638ba082c107020a23ba1c6c38d1582267c1a48ad0852b0a541d6438d871a2bfc1a589ae871b0d141c6400180023974025806301a631ac031800101a6034472e8f830b8614c434e8ba30709170e0008e5d0096018c3df80d31d35008e00f817d0045098647d84ca84b70dac094909c8387135c7fd416b9bda364a06bc5c70fde097c40c405ba396245a000c00106ce096c01c805b00c6468c6c891b116ea033c06b81c30f4e204408d816b02d205141c286750d3a0c2c6098b710ebd0186799811a8003000412d80390f7e018212dc00100b6018c06b85c307d246c4298881b0d36096c1b38d871f5e2f2c94085fb04c218c480285e3081918c62fd8be11c66244431887a108b62b4a318cbcb0bea0d9c40d9233127e178e23b80291f41096e12d845500b6018c40d91a3019e000431885070bc518c612d830500c6206c29891b10002438c6fb8dc084b7018c02d85312362170c06b80cf04b60002137c631139d096e2ef836b0d36206c801825b21c6141c2e7852d0c6a318212dc36b103638cc632892f17c217ec6d1900504de096c3d047f38d361a5c2e5426f9586) (q (ReplayFast.packedGroup 6 0x1df44f14207870e1bb422d8a7b04c6283a04ec69b070e07241cf807d0eba027436782730dda1db453c84cd188e278c79a82068edb2afc09588430bba490487142738d361b3c0e48c151e6a1a1c2ee89e3040f09cc10344cd8eda0b8c48b8903099a243a3b6ca39146a280c266c0210eda41720e9cde7149224345308a0914b220140de8573004209ec3bb82e30e7228cc82e839f03a5050e22d8af6819349d406492691c3a45b40008227070e088491b925f20da13346bf9172819349d40a18001019245b403a8221044e0e1c91b906d19b613367428ac71bd9050e00080590286026a12dc25b07d245b42988227070e45cc742425b81a60ba429884cd246e096c06983e9075e2b442a487e1894e385212dd25f00ae49a43e281c9044e088412d838712663a223d0c6771a6918ee03182ea8ad3141442d916889e7145c921447d8bfa14c21d9c4a707f61f84264867b16850e3634382c523f50b26025909e840b0b24102429593ae02620aec1b7010a0572127c0af0fcd081e2538bf1104d045e10388f0808701ec02185270bea17f45a3404380f649d4021807b0a4e17f42fa8525043e07ac18090d3052a007c5d183b321ea432408b81c120962fa450980ad060e2afc178838d241e498c127905b12950e362d18d1a822f2e4c5238e412006045c1c68bd31bd90ece074817f21b90a5603d8043052a060486e4295808601ec869873b06ba0d4c3078fa100520f5c673428782fa03a203dc853008601ec86490f5050e071c17e87d1036602b414a83511f5e48dc0c0834d07662acc5198a1f14c6299418b8a40852b01ec87a90c9050e071c0d980af015a1f440218065246e1b741d98ad1156610d4226818c850f01ec86490f506120a545f48286852b0c24021807b0e760a1e72086dd18ca063211fc4b10cb501ee11f8a7d2102010c03d801f14fe1fa40478d731c2908fe03d801f008600f406680d501d2208c0d9808f0c523ebc184407b970a010e03d85270bea17f45a3807b0bfa17d418085270a4a010c00f821f04462e8c11f90c921ea21c486981c91c82284c06c88211ba22afc1c682f100520a1c4098294847f007c29290d303920f7493a84c9019a08fc048808f0312437c0b78863104215a420490051bca339a11fd275019a07241ee801f0a4e14945d190d3148e42ec36e823f08fa0a5425ac84d19cd08fe92b802919c901ee4298223008601ec86490f510e2087c0e48e411f5e06cc5099237015a497c11f8287071a196c1d6c4b11c290e36523838d1aa63a5c1e08e92850f37b442686ed0fee36f40808d951a620f046ed407b80863ebc25b92370086087c11181c907ba0a1c5cd80b124ae01ec591428787ba1d0c89f8e6d050e33a41d6884c850f44fc18481c905b2033414384c1066212d225bc4431c2912d614a84f3109a328a143c0d5019a331c1438295109a12da021c043096a071c869877d1c2912d602184b50a0a2c3431d8cb51f4112d602187a1043e43d40e48e410d2e036405680af096a0d4c307865309520ec441c8a00896b12d40c340438f42088c44681c721a6036426680430f5a063456e8e14911b1e8437790c921ea087c386835d034602b405780b3030e1b7425583b119ce20e664f8dec8f43087c111888d21a60bf41be923710720d3c5df913f0e860d3c141835103ea071c1ee8bdf1cda2854417927f200a1e8451148399fe2071c1ee8bdf21a62c343a180cd01e21e8441c488d843e2232591c02919cd22360e483dd17be2c8c446907b0d2e20bc0668ce7005237946919004911b0d54446835d028a489c86e8091011e2a74266862906112c8e50a888d088528061ee85e78dba339a28dcb2308ca253a1eec1c901660fa406f43958cc6146c1ee407b861201ec50085e7072901ee1848a0100f630f416b407b858601ea500ccd3026201ee03d81b2896f280450e8a29120a15c425b4dff9316126c5394dfb9302296c2488a5e8d4719f4351900e94af285c52b8263151129a65348a529b7b213452387f71f9625f619f8345147d1fde3fb897e8c4b25f46de8ab88b2318942c88eb49bef3ac43118eb29bdb00a492b8de7949246a45304c9999320f1c67b4de580522934539925704c628326e8c87f24bd37062988d85027614148c68dad0f764a0a56acad515ae15545664da78cee19f432a4cd589fa405c29149e58c1e205e34b86548f9f173c31a8f3487371f3c1cd47f79c46262a3bacda714e50cae3ba832b13c919763fb8ecf1c920a646fc465783ae015401344d789ae205a192c01f0f26195a03dc07b064a26ec143447d825211f21cbc3970cb9103e2078e1a97f32fe414982ad19f1291e66a8a469b7f400468b484fa002339a41cc5e31a311f561e1848688fb1f54338883880fb11f403e438d871a29245308981109e29626deca3f067e25fa5e9cbd32081209e413843e863f19ec339831e9b7333dc666829b1a4d346e68d8cc49b6b3c5471f829b1d8935168738fc9048218542424d1b99ea0a6c68d4d3f86ce43d47b38648994728a44bc8a1d140215c40dc827a87ff00741ff8ca28bc331942f04471805211c437e4cab83f2424a64bccab192e33ba513ca2711712f6e01486fd06da1a1a513d097150d20e66a288389437288450f8a01144e34fc50d44178856105c75748ed97b623b26d1c4271b6d14ae2fd852a8103) (ReplayFast.packedGroup 6 0x26485d81c91fe2400c06980cd02121b74225845103e21a1a084c029186a339a040c13b026e385434d89e3021231ac1f584c30102073c55f8d410c3e284c33841cf8bba042434d8c6b09861a1433e81a7105a112c01481cf23c20c7465a82e8839f130c41784750aca0ba2040c9e31c2a04dc09d81090d3631ac26185dd010206b40d7868703e2073c22541f188ee348a0e7c12f0db902064f18e15026e04ec084869b18d6130c012808106ce0db41b4838f122229348cf8a0d14e606d40104081957e422c92a85dd08f212e4941808082131a6c2ee810907563f0c0d081a5157e073c343919108ee35fc94184b8839f00a48968ce8810317748f0844923b60ebc040851c82770e3c09d413f8c12182c3e3413b826e38544f192530132009434d85dd122222c40da8085027604fc0f881cf0d0e0d9c8dd8b78839f00642ee860d0c12182c49f839307a21f340e741f180321edc2ba83d3039f139c8368c37193d04fe9298f9d2376355a09dc02524a622c404c8a77093e021453985650aaa2a3c7c28d891b1a29344e884c3219504de70a869b13c6177480681c5129245d409d846114ee073c0f89253026e29cc2b288b10aaa06ec09f88b1101a2b144e8806319d63e1209fd00d14ee29cc2aa856524a619fc33e869b148604fc2ce90590b2a3cf42738a37186e33dc13b8a22827f1a6c8ba8a71148604fc1b0900d14ee07145399253116219fc33e84bb1292177449f861b07b2152c691925502423f0450680a3230e13c20f8c67f0cfa1a6c8ba81c5201a17740f88fb91f621674691804f127d07c62ee869b22ea478440686130c2e24fc28b84f4839f118453b81cf14ce29c42398a72839f29dc34d85dd24a629cc2b288b10aaa1a2c0dd81cf0d0e15ac014857d0b0e28343bb80a3251d073e1b391bb184d04ee1c78910826f19fc33e924907a2348c225412b87d6131a012c02511d102862ef9086813f09a417a83788057028c2b882650fb10096012845b130d00964c58465131a177434d80250056224c9298983013e0d9c86986870142434c0e491e901623ebc17f825900021a8c69f40a192ce25dc055825f014225ec17381f081430bfc82b409f88ca263401588931302262c9298983039225fc0de809f12ee1fdc05082d919be2b02050c69306f208e438d898f0e7220bc09d409fa4a61a6c80185dd004a0db4343809f235a2afc225812b0b3a11dc20684330ab2438a04fc02524ad00ae4c58465131a177434d8025017a00ac0848f9d098a3f0c0d181a512fe123c1f6868704da2f3c3008477130626241f1839f08da1d3c3a986b70e3a1c7c40a897705b22b0448e863a8057262c103897f04da1a4c01589770ae2028c12590db03de0b641388ac08057262c103897f0d2609b4232898d0376260405e824504b6263c2b2855504e60834460897b1582048c86d837913d2027c05087170e3619b42b686c50e0e1ae415e8137057e030c071802b039d09ce0318cec84b70094232898d0d3617741b68687040e25fc05e912f01322604305825b18ca23041e8806320da327a12dc465131a262c349826d037625ec560812306f2118438b89850d8a12c42e0813701fa110a103c465131a44bc4c080bd0396096c86580bb00c618ec17f820712f226044c5898f0aca155440d85fb023203c46dc425b931606ec4bb8d6d0146031c35c877709e2263c103ca6f040d08e62b787fc82773ce44c44025804a263423288e8804b23a4103898b0cee00940e4822d20061df409d8982804b009456482d911d2262c014856b112630dc0dd827b12fe072c7ce830321ae02648c683d3193e2602012c51311d2262c01486770ad61f742d385bb0b8215dc2ba8979131e25dc4c1868b004a16248018bcb0ef2224c4bf871d05da1a42012c4a7131200944c0420788c2261209dc4a71302263c239898881d3000417540db82fe03a2067c001047201ec0e3813b0a621a741c2825b040e000403d81c70222033c0be80da840f14c40e383671e6e0454059926f245e081a12dc5310bea00041b388330dfe37cc67340cf800201ec0e38367019e044418587ad0d3a0364143838484732f2c8cd8fae822740347c4407b807200f4020800b038e0d9c86490f50fa201ec08982ff0bf61b7455f881b05e2252c68d4207838e1df44938d188227044c03d830b1796019421a8f3d031901ee08983670072434c03d806503a710e45e541139f5e0df48ef40cf8222044c0e383670f5a0364411808f10cd03261408283003a26ea010c2632302008204ecfb704c62d62040cc79172e2e2202cc4871c0d015e0008221044e0e1c06480d300ae48dc836825b1bda01645b0899e80b348dc83683e919b602343f083ae80af020406480010a4e1a8411383e922da149404e855d03b21a6c06780d3070e0724110805700b231ac0e984e90a96151c6b886cf040e2fd45e88239004e2fc44f142078b6e278c86f84b1175e291c62a41d383b21a6c2938525044a089c3dd87c71082438c2cd81d306da0da411e41d38ebe181401482e9081e287a04ec1d91086177455f90e3035e16642db84f481031a6c00085270a4a03241f4916d019e034c11383870442015c02c913f18d602740e982710102171c40487fb0f72200440c857305c606f4131827a83a70e1c1f4913f03a609cc376820714f109ce0e482e90aca))) (q (q (ReplayFast.packedGroup 6 0x62466741ab8952317a0d2cf751522004c658805708d9058e0a982ed0202058c172410d8ca2480207fc2390049039657a8b090aaa2c1204ec8e311be155446c408b8bf6443a03bc21b1f2101a628e900b11d9004e0098069182215dc6088083081612bc07f8c2f05760274622406980d223e40f783690d0a022c03b810d095e06942ba80e50ace06c20d2cb79081606ba086c083077606c42ba8f751831022e1b4836d0116020c20590f9095e03fc072c8f906d20dac15d80e517f60a2c60540e5857603945fe809d17fd039647c836906da3244123925d1859022e034857715dd01a603488f903de0d9c6f680e480d301a400988f906d206940d5836b06da30445fd913d18324114889823d0476309c5bc853509d2007427d82891816043415a8c0d0116061410b802481170da41b381eb07da2f340458cd506920d0a086c36906d60d9c5178a3106760cf4185406980d20fe4086406980d2004c47c81a503560db407f8083030a0094600821680d3004c1b3840b06220fb41fc8bcd16f20acc03486e90d5e41540a9856e87f30fe447c431191f2004c18883f9848e1e0a188d16311f20da41b58c1118160aec145c311181a0ad41458aa8842f13f45d340e586da0d9c44d401381ca004c1b68367042e03fc04181b10df9085e07285770576039404184af17c22d4c5a8809d86ce0db437688f906d60ad404e8a3081cb004c07281af0106085c57740e580260394086cbe1169903965d380e509aa302a072c36906ce446489a8c2107f230a407284ff1e861c943b0855b021a43f42da455b85620aa45e682bb181913565e68299084e08ba15dc223220506be5bc887501fd004e205858716f2004c61381af042f0f141dd8c251832194441a41af8b0e0db40d281af0026309c26a8bfb08162de420e8bcd0a060fb401781e30dd21abc10b815317dd004e2c3841d179a140c1f6840b16f200bc0f186e50eca03f41b4836d06ce0f1c0098bfb227a306404590fd0ab5004e281802f03c61ba43938795078e1b943b286af0dc21bcc15d8013042d161e2058577836215d633f86790d060d9c5ed41b180ae06c22b3c40b01fd004e0db83c71e9e32142178217152e12743458013218e43b2192c6950a4e17d417a8d550a4a0c945ab8cb50acd15ce1e88f2c8adf0da48c58c1089fb0554608433188ea317c19841e789fa1d1437581e68adb104404040038dd21afc0018153224d114e936845287ef482c1fb44838356120a248d16310b9036e20580da813f06f404f4137892204da1ffc00f07fd15a620587aa82bb1a5c0ae455f82e6102c41543df8d020f7a2aec507102115162a28f3e8a8f123c4144483833e120a29cc1c10f7914de283875e8a5f0c0481145238b82479a1e6c1c9094e47220aec60d13b90296052813d0742057436487330e960f3433487808a3b06d40db81b9111113c6021830489d701cc4a944d58a862f2455e44d3837a0d1436384ea899b034c236448b87a241a2200c401091509f613e8cb887973e8417543a7841a000213ecdf11bd200041128da11b7608846d481f30dc21d8c02b8019178e012c6a0902922da145c3d98def079634ec035827d07760e9c6fc85350a0a15a42af44c7806e466225cc28d000911e61e8914a88e71414883852918262db2236c7b3224e0114023886288a30ac44054447944a16446fb441787862262207d0670f421e92205c679034a13240bf8a7e87f330a420c8c2087db083400086f4821b00cc08686c107210f3e285863e87271784205432d828a168c196438380860c321b1c69906c50df6683829b19e10d8e0e38382839f41640e7435f836a06e4485434186c60d7c51842058cf619d41a0820486c301bc03982c30b45090e1fd84a721cd08c601487ca83a3146404940078bf614c2002cec91d020df472a83611c3e001437081f2800b0fb4763839306c2387c0e88ecf09fa0df472a820f0de61cf4761912307a239ac01a8539190a08c46b18005000e3e3c1e784690486134c22283f91d9611d4766841f0fa90fb61f68d631d8633e40698cbe87db074476783611c3e0df472a820f005a148c37086e90ec61abc26a439386c2387c0e88ecf09fa0df472a820f0726358c1e385230dd21b94357876507da3b1c29b884487db0df472a82471cd6448c76143e389fa1cdc0f9439386fa39541238e6b00e642bc67c41d186fa07441b0839318863b0c419822900860a520e8c3611c3e0df472a81f30dc21bcc1c980d3006e4404735824703a23b0c8148ec687270e4c7ba8c3a87270df472a83611c3e083c6218cf9090e107c21384131d9a3b0c6e38ecb1a821304223437d99f20de6110800086c32f8467c416b977a20dc0b543318d62007493f431d84da26a4354430b80d6156c3b4905485e71f0475d8dd685df215417982ef05da248a17cc91105f2256458342f994560be456142f5803e1a5429285271745063e33a818e85e3190431a859510bd0b9e49f8cba8057233454d8afd15f600ac4a042879412298413288ae850312f425d8b26827f04fc3294273903a379a134c7230721096e20b89ca84973a3c2978d5084671a0434282331ad21e82045c02d01163cea11ccd5d14b5081e40187b2839f0cc4078403b80ae00ec112805e8277407c6694137827a3f8a099c6cf026502064f18e150bba1a6c09b813b0102) (ReplayFast.packedGroup 6 0x1a6634c8b8c8d631a645c346af818e1a4434c8295062a2d0234cc4ff084a1902348cf7518d20c545ae468789760efc9034685826a1d1c233468396ee1874874467f8e4a055c90a467989762d745b283bf242d19c625d86df078a10ac716464187760e943958b688b1b2e341e28c80898f493c61c41598b1a05621dec69b09cd0a567ba8295077a035406385650efa12fc21283e914cd0ef663a80c7077a10ac20c8431190231fc8388bba877b189c602806d0e5e1d643528761018e159430e83f118fe0ef46408f5b20e231745dd82af09a217ac23943bd89760edc25043a3a32213041cc40c796d6031c6498c73062b145c4199169044e49e4871423b87720e8a063cb6b04762e741e380c6847708ec63e8315191e0ef40634315899a321a11dcc8701a6131a063c0a1185500ae4a084bd15ee12ec57c866f15f600ac57f8697047500ae25f8af3097a2bdc25d8af9032e066c0508641119a00ac2be8941018e1f6435a8afd0d961a6c2ee917507663db44d78af523160c52320c4bf15e60fa493a8d4c805712f457b84bb15f22504015869b04770ecc11d43e3959214f43e6856081cf24dc07343db87c60ff41ed83ea8c7f327c0508ce68c7b2a7c35c87770b09094e26a86dc847b123c62d411f85da278204fc23d023e274453986931222027c38c877319a2299c9298e14823f08f4506863d023e0dbc6f28029201e2444232824d14e9047e02b811f19c617ec10f910f24ad047e02b8253023e284a129c2d90a3a07e42878252823f0b6408f851c8c7b08f4506836f0c7e147416c863c8c7f18fc320864981020282320c05719c518fe02b80428c7b07e456582f88a3b28dc171891086232acc05042538162495c1888252847b2834526823d1c2913de345879a847b08f40e380b121a6000406c869d070a1a8c7888209870a13dc8e3851d041108f60e380b121a6000406c869d070a3e443518f1123d218fc005820924ae094c66380290c4e2a641a7823d0a0218f231fc061007200f406c463d95aa33b230fc057008614c212bc02904ae1bf230dc65b1272194a198c29900090c8e30d83228027004c19844cd80261332278c01309e10186009806086c3004c1b0438380260e0a207c013081d0f3e00983ce88db004c2364473802611ca30dc01321d507c600981f085e3004c17840438026010a1c6c01307190e6e009839a839f004c0e7461780263702309c0131381182e00987ce8af7004c2bd45c38026170a04ac013012915fe009857e87fb004c1fe46058026350a300c01310c502de00980b687bf004c1ef455d802615722fcc013154114de00985368b6f004c2db45e180261ac22e4c01317e104a600981288a73004c29c431f80260c7a2ddc0131bbd16d6009892e8b47004c43f459d802637d22cac0131a45164600988768b0f004c430457780262f7a2bac0130c7915be00989ac82a3004c0a84567802617222adc013155d155e0098a9c8733004c1cc42098026082229ac0130bf114ae00986488a3b004c78f44fd8026208226ac0130fe112be00987d688ff004c3f2440b802649ca204c01308fd0fe6009927e87db004c94143e3802610221e5c01323a501be009806e86db004c2ca436b802644221b4c0130ddd0d9e00990c286a3004c3d3414d802605321a4c0131f050d0e0098fa0867b004c3d2432580263cd215dc0131e650ad600986868367004c0d9415b82b60fec7cd428b80260bac0ec85cb0b6e17dc3e385950a1e2b845cd424d802609343eb4287854e09f2063c1bb018d03d607a8fe0842f494c10b42738f52403a123c013079508f60098bab0c6e14aa082c30304e62432050c24701422434082823d060609ce531846314de296a11ec2bb0141041650f823d14c629941438a3301420c5c1848a41020a009434f8ade820b0a1c050823d061229941398104847b02840148247047a0c0c4cd821f24ad0a1e0508247047a0bf40fc8ded133502860148247047a2b44050890d1466048c5688029048e08f4145828714c20ad401280b121a6495c80781b514920b8c6e287170e0e1b3400988ee8623015c570430b83722502172c5c106490ad619b8faf056a0aee123899b043e37b215ac337050e0a2c915802514920d1450f428b95a2437c486828988c2296a143c387133509ae2938840848f091c2f58530848f09ac0098a63047a015c6ac869d23d2071c7b385f5070a1a8c0148686847b0a1c6f3823d004a49ec1a887df14ca298c50f8faf069a290418b8a3305fa0e1a11ed27b1bce434c11e824714ca09ce4868a63143e1b4c8d28a5e848f071c3be423d9bce243493d8a5b21a62df2082c15300ca040c3e4823c8207054c081894f020a24b2081c10102062b3211ec5cb04f908ee2308af4842f0c0466f41eb802631820d8c3c3045d0696212842704f90626009850724b6192c2b08b6d0a7e3cd48b4407f80fe0de4658407f996201fc1138e331bb101fe6ec8cb11b4a36cc6e481b11b3207ac0d281891bc64884719851704e2085c1238dab0476215c789807f07c6376a11dc527110d085e6588e331b92085c2938556842f145c42b8db3034a1bf20f5d09322da37620d8cbe1196106be10d8fe8834b015c6584189831236cc0d2862710b209ca0d2c1891b6622bc530826d1f5e29220c4ccb1034a37841e283b71a62376c6ee80d32252)) (q (ReplayFast.packedGroup 6 0x2f2c0508b2905022bdc87382690ce63cac11d4269979612f457b80a10cde3fb411dd22323162ad20eac64b15290736023818703aa0f4c260836d087207320eac047087248ec0ea823b097e48cc5338a6d08c6243a0eac1d5030d08ee25f84bd16660e3c58c421180da0f1c1e28c8a839b173c88281ab0c15061e0c38bbb16be31b402b82c8830f01b401784bb039a320c1e38187190210b433f8998830f109c023818718fe10cc03681cd19060f1c27d84bb0c8231d423a8b1e839b011c0c38c7f0b3201b425e8211086607348a48c750bd617ec1dd83a5189e1cbc2138684842301b425d858d190210b40ab84a30eb21c94267830e839b1504633801d2481061e036804708360fcc35287250f2a320c28581870c9612841dd911718e9061e20d83f30e7e1d5c03684bb0b1a481c640417b97c601ac5ec41778a0e15040bd91170bee1e7c31981ea82b719cc0ad414787a2012c1d1411b963e11844a841118956051c0e2818681a30f2405040a78a824894023406d970e029c0368b94814f04445c380a716de2e3402384bf097610e40688b730082019408d817705760f642558b3481a3029c5b78047087204445c3803501a22d02088c0a716de011c208841f08262e545c8924713bd01b620f8b4100da00ec01a8b72814f029c0888b8a82f715041e7923c822305ec5c640a780660444208804702b22e6405381891729029e1db80a6822300cc0888b9508462d045c3806d808e141c5c6902900762e2c5b983b702b2133c0368b988223109c0198b4101a22e1a065c50b0ac2032a068cb8d1a8203445cc81591716122c1e8851f2322130415a40d1808e192c065c5cb247a031e29f8324814f02845bd4047818e10940534045808e01142af40a7814e0d2400c80d1052a031c0e68c8b16ca032c5e0841d17c600d40ac8c7700ea0fd40be816702e6196c63183510c460ab40888ad681970a540688c8b019600cc0ac8c7700ea347c63741cd814e032c14a80c7039a00cc1348b67006e31c4814803b240631ec5f3820d076e11420e6c0a701960a5406381cd178a2d9c20e8be710ca35545fb8c5318e20844153902910160edc63d41cd818e032c1c882690eaa00d43b1823b039a2d1420e8b48839b07345ec902917a9073620e803b1765029e06380d10196029c14a8b99172a2d041e1842b24121d543b1823b03990d2606883a901960a541a443a9814e015c5a0426989fe09a21c8c3c324110d260698b4f06920282134c3c304d248221a4cb6507862d9a0cbcb5b07a2145c03e84fc81a30344065819716ba2d6c0f3c3d103ab13cc03e84c309a9065e14a8b67077202845a740d18196133406580a7052a031c5cc80d116de00cc2188159171605ee0cb8b4082b308ec395855281a3029c0688b73014e2d0405380c7084a05ec5c88295173213e46aa8b810bda0a9c0ea87210e4a1d8c3b0823b0b6605645c541d5814e031c01a8425052a2e640658553039b2e2c0cbd029170d05ee01a80a7052a2e64063841907e2079c1538b811aaa2d02068c0a717c22d02065c0c7019610a45dd80a7171a032c0e680c7082a41c463f40cb839a123c0638295190613e40538b8d0976065c33280d117ba00d40bd8c7f01960e4439087290ec61bac11d8f5118ea317423a8183014226e45cf8f9d0055032e0bd8c7f019611b45af40cb877231d489084ed09c211d47c783e50166478c30080cb16bd05ee01a84bb07e20fdc0f38bbb05360ab461c8f6118b903465af80a7171a00fc0ea81cd018e0a5464184f9097610745dd83a918fe03440a9817b02de060c1a48c5d0c461d6c61c80f9004e1f140398c75180a0ee439840d183aa1284065c3b918ea01d466780cb01a200041b385d0875300fc25d83f10e7a0ea43bd8c751e9601d47af8c5c839b031c14a8c8319020efc1e192090eb21c942678f4317ba10745dd40a7814e031c14a8c83039a32043108670839b029c063829519060734187c42117b90736212802f09f20f1c1c887290dd6020c34c8c75061e31fc0e68f5717760a6c21a84c688432d7c01d8c6c861f00bc34340a7818e1abc01783c71f32108435880c70d5e13e41e38641014e0c3c2178bb7005e13e41e383910e521bac3208b5d18d200e402b803b00be2f6410682b2885f12ec23a83fb163e0f4421a8bb2861f00bc27c83c707221c943ac86830e521bac39086f30d7e3d5c378829b18c630fc7948831061e10bc60340a7818e1abc358802f09f20f1c1c887250eb21a0c39486eb039a1afc06386af0d621344311802f09f20f1c1c887250eb21a0c32080a70142306a053c66f097606440cd866508ea0fec58f84c309660fa44dc8b2b11b6029c4f780a10cde19ac25d8665156a1624015876f21961dac5968fc7159d134601784f9078e0e4439486eb039a1c943ac86830976134435f8475163e12c459746bf97c62d9435bc03b18dd134601784f9078e0e4439486eb039a19045ec87250ec21afc26885ed0d6d1afe15486b7a3e6312a35ac4bf097a2c7458b83d12466146a358c425018d1a1e1e38f988843028461143bf8842031a035c06b097e12ec1df92050d0d1abe14a80c709fe10943208c7b0d2331c48148b668d070f2490443fb897e12ec25e8b1916360fec58b44a18142307a036c4bb0e421c943b1875900da1a0c2504295818e0a5434886af0d61) (ReplayFast.packedGroup 6 0x282078c0d900b614c206ccae500020bac2658dfd00522eb406c85fd0bea03c419585571f0d03c65728001039243ba06ccae500020bac13085191efe0e0a059cbed014102be7d7819b06f60834000869d0992206c06c811900b617ec67785eb084a02bc0ed8f691296114c21f86fa815f02cc05785e681b308340008faf0336016c2fd8cef1f3a109406c837b0d3a13242f5811906f6206c0b780f103b5036610680011f5e066c08c805b0bf633bc212837b0d3a17ac0e784c903b60f7406c857719cd076e0008e3b1ade33841c48cbc839b46342c8419b841a03a20cbc2ad15b100be2f885a3005d016e0e5869d070a3e040cb805b041a0004014824713863f045d68322832f016c106800107b906460c88149090106466608c4d194d035e6bf80a080b70e1c8f9869d1f3a3ebc17f820d01ae00a40008191068617d42fd883f07d6495c02d846108b6065c5da807b039a097c539819b14f507365068a0f03373dbc1ff8114832f46cc51441919f3a08341f5869d1f5e0dec17f8029000234fc0668191056a1a8c101852b02da093a0c8c67b040a14840058208831b06fc0dd890a83130b6c483418789de0bd20bdc627201d05de0e48177013e17246b04177882216d4802416f8cee0724264802907d2144c02b8ce7114e00a4673810909fa05bc127415985d2151469c405fa466166449f4037806e017a0abc5a30ae5055633d85dd073505261528286828f0f1c243413f89fe460a097c5a50291046e080834500fd044634b915481f30b14166822881df193c31b864d01de148c08d86430d9e166c2df81db0f52044407c8f2907260e5420641118c9e18dc32680ef0a46403408d80651e7a044208dc64f0c6e193407785231ed2166c7fb92551dc2044678e86fa81df03bc2cd864f022232342e641118b8a3852077c18d0bd2443c05b40d5848a171c3d440cb9c1e0a7c746400380061b5a063c0030db502de32186370569029e1928604813b0224482405d8d2a04fa023ceab1b6e11447064045881641b2017c50706da13d2015ca8b0047119448d4003800600ac0178b48800700ac5a78023005601145aa82a5026a000c0238427097a08540ef86e90e92119c2f5809c808b000c28b80470a0e17ec294402b8006012c015803700ae0172001c023084e00ac6368b5b01a621945f98045014e31240318225182e2f54152800303e5029e6aa8b5a808b2d6c01181351aaa3122011c02b008e01142cc80a7007a10dc7ea80b7004601bc063844918ae05f47ff4023805600f402384370b323f54011801901de451401340c78056011c21b85991faa00f425f807500e641f4037844920e230cc6378c0318d20edc35340b7838a3ffa011c0ef007a3ffc011816702e633643d6812f0365029e0158bbb014e2d145d98cbf005501160158045176602dc65f8045168902de0228bbb0056029e0698b44813b141c029c5170a51011605381dd00a6031c022405380ae00ac01e804716be2d6c28380d5019a145c15d85290a5a17ec11491af1546316432b4045806a00ac0238019008a2d7c5ad851700a613cc1eb8b5d02b22d9c04e8ba500d9014e00a8052808b427c025804518d9014e00c902d00a6005c01e816702e602da022c02b1e8a1b54022909e818f00ac209841f18fe2d8c64480571e8a4832053c047014e07b45ee40a7814e2d2401580d3014e0b245ea40a783da011a04ec3cf0c660c92036c7af0a0e45a406384f480d7141c65a8d6500770c7c1929168805f00ac2878046805700bc0c3802b0986029c0368047032e051c5d984270076129c254847501961ad41e38c70807700bc0c3802b0986065c0a3806d008e09a41e3818918e100ae01780a7030e00ac5d99029168900ae036806b078e061c01d83e9005500ee01d80a7097e2c5c1fd843c805701b403583c7007600bc0c384bb07d60f4c1e8802b052a027428d8b1f0d3617742028408805701b403583c7179600ac05080a7097a0a045948111023626da04ecbcb0056028425d819b0cca31940ad895115c6236c17190da80d700bc0c380470d22150491e817718b6006201dc0a700d500be053802f007601ae213841f178100ee036802f039a02741d287630e42029c267806b17422ecc01d8b4480d701ac0bd86b70cf1027601781cd014e01b425d8c77176e08ec0ab84a30eb21c942678bd918d200ec33c402f842212a4253848f014e01b404e83bb014200bc2138ba8805f01b41dd80a1005e011c2d3866f0cd6056459281f71641027610884a9094e029c0888187091e01b402385a70cd612fc0c8819b0cca2edc11d830f18f60f1c05089b5162e2c940aa83e90c5a02749478798861f084425484a70196011a108c06d042209a60c3866f097e12ec0c8819b0cca028458d83e916563e7c46d423b814e109c5db4211878e0eec023818918f5046e036866f02aa2ad2053c0a7008e12ec08d8439086e2f2c0e6802b014208444a8828116563cf41a482e315c5084625e8663090a056c33982691651073603683bb078a31da08dc0a700da011c08d83bb078e0f1463d8c770c96032a08dc11b248e029c03286072041046e25d811a814f029c0e680470fe63fb403240a7839a029c1088187008e10dc187823a869319bc0c8827a861f12fc25d829507a22c6c0adc3b30cea056a14ac44b1ad6113211dc66f097a)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0ae85111f6a46b4046804319f9023604f8029201e016c0bd810b02ba144405480f71266028492b821d09d60232085c02900b6495c0fe9228816316ec3e6409f81ee027c02d802901520c2402b809f016200a402d80a91f26495c0fe81fb04be3e1a058c057016203de02383868163027c07b8083021624642ea8029201e08ac02d925703f607bc05880a90a6624cc09a8539236d04d6485891b004a34cc1af878f0e2e1c6c38987070da21c2c2eb82bf0632244c0c9890902c2127424b89110486245207bc0b10e01027e02d90d3013e192434d90df079a08b40128d3301ed027e02d802924ae07f48078533013e04d402b80df8392495c0fe81fb201e02c41228a130ad214dc06f413580ae15ec021409f848a118404f410b8052016c054810b1476434c51881350112241a09ac02924ae04d40e0900d091a03ea0e0c02900b602a450c802900b602a451e92570162403c0858a3b026a434c51883470382169c86980511fd61c3434d87b48383434c02884af0e1a3b4a09ac21f00b5042e014805b0152119448340e3946209b451c40cf8d1a40fc29d40cb81963a52023d1f3008d022e2aa868b0b56033c3c585810cce022a067c5ab0cda19a43c2868881173eb4315404781c6011c17f80af21a6271406788f70116009408085fb04f9038e0e380470d3a0e1417f80af21a6271406788f700b600042d38501107e473c0458025049e04041cc8cb28117437c36140479f5e1a7c30f856f0116159a01bcfaf14a500ce03f8eb7054a0a3c70b403183ae36dc6748031026a00041138e888063080c70680311d56141c67481d71b6e00cc6d181c11d12212401b86bd0216459c0718ea51cfe3da474d911f244211243e982d4806f1b9c0f281e0806333a41d3803103ae36dc10184290b4e011c6748e9b00ae089c01b8d390c2e164a018c2031c1a075c6db84291d1217b409a8ce9042600c43748e9b0e924884222846684270e9c674420397c233a202ac0550ecd075e674805703ad0796106880f0425075e67482c91d3507066aa8ce880a7142402940c7818e1be41244187842a33920bbc085004904360438177021a24cc0ba8651003e201c3d783ed0bba061c28690771e621a8400580f51fd62ee44274187810e05dc08689330c96194400f88070f5e05d4806893d00d219143da91890a0a061c350877901ea1c7450e8ab9202505de28286450ac624ec23941758c8a192c0ba84e70962278a0bac087201a19441b186450c9641b429e840b09621374116893300ca0be40bd85e90c2640120a0c065128a00ea043c6450c72021c28283ca810f12c43288fb3201a192c26e83bd028202644038407010e03fc8dd8d508283192c31c8651003e201c3d7869507da177426e86cf0392170c7da836b00ae33f207dcdeb00ca00ea07bc917121a40ac48740e185460a8413e409b840645a2036c06d0a0e005c28c8455003a003c0eb85290be207cc7c6824c80db005c19084551982146400b84550b2e0834036820b048a00ec070850301360ac40f2815319fa340411785190efe493456e809f2266327c1de916881373ba42438edb134e493477183b90c4e3bca04ad1fd145501b628c8017041601b422a803b00a2465444080f7012a130c6804095836602ec0278cfc80db104401d805100da03ec0a08dea80db075c2838519002e082c3d48095082201442378e250a0e14640eb852903e601b42fb802f064a2afc3828310812b005c28384110a32082c02881d7012a1ea429481f308de17dc1928abf0f860ff204ac09b00a2003c07d819f0282025204dc0170a32082c00e800f00a202c40ba81c102ee180404d41c18a0e146400b820b08aa01440eb90f501f60904139417780760f8405881c106cd05d600b8519041605dc0ba81c1838207d20bbc01708aa146410580b1082200ec8258dea82eb02c41b38d0e8253117456940dfa1c617742ec817680a305d4110855900a206b40d085190252037c12fc30719f904a60ba82210ab204a46718387231109368008cfc825309342ac81a1059614640d68129050a167c26d884b21c614a2126c175049a1564110825f19f9098601484af04ad097e28380510a3214a480091e31e7a07ca126c55902ea086c110824786fa3302120c24d0a5108ee428894504da23ca0bac0010ab20baa0b4c16902ea06ca108c145126d056e253815a841326fc032807e840b1a5439a4203918e14c20fbc99d132226940df8020808b0da442986950bea01120f9d12b049a269a0f6c2ab055a09f20efccdb0329076e15384b8833702848c58e9481e31dfc11440d19262155449a403b81a2375401d8cae81a332bc0788d2f1b9e133406840f1878e03c2091c327048103466578db1024634bc6e9803b01a23752091cdd31b9e048c6d880a1076e373423c8dca8247374c6ea83c301e100ee6e78dcb0a2e0c546a0803a81e302846d840d980ca09f202dc0d90a62016c00082eb05fe271c4e280f1139209dc47b812305b21a7401481cb1f5e132419b848f0336274c7b8870f0e161c1c3c882bd0cc2174c2ba89d9124e43c20cdc4ab105e0d6a078c0d90a62016c00082eb138a23dc34e80f100522b7c01281b50202072c7d784c9066e0d3c4ec868b0336274c7b684a70be6274403285af04f9066e4ec848f027a180c493862e81e303c44ea4119810a) (ReplayFast.packedGroup 6 0x11e1c380bd008e2a1a05eca29006e2a2401284630da629cc058c15b1501011e1818046806f00dc5144047815e275201bc025036a002401b8a6f091a294c45b82ed03fa0dcc38d81610d72424201bc697004a04040da800914e601940588a3905ba03ec01b8209008e294c184835306e60adc2ee860f0e362a0491682b50e7212a40a7877107a615ac62d839f14d6402445b4047808e02f201bc33703fa00da058ca730d2e00942f480b1066e07f419f8a53148a3ecc30782ff056a2a1c11985ad095203640978f3c816301940128101016203dc05ec009116e02640738d2a8163082409885e900ca29cc34b802502020024529835305da183c15b82b5150212a40a7877121ce02c445b8a610132039c6ff8d36816307240a6817a801300a402d8009017a28a409b82fd122e294c0b38a7b0bd204740fe811f0d2e0ad4058860f0dfa0d4c246820882cf245c05e845d150d04de1c381370dfa070405e91cc826f02f4543800900b624748c740bf8932298205ec05b0012245c18085df178600a484386fd042e397a004c05b017a047c80680091f5e294c05f8917145207f41728208817f00247d783090179002608f900d004a02f451c805b0012294c5e1834f122e2a1c5148a45017e011c45b4009866e047c80680250d2e02f416c802906de06e451483530c1e0ad4004848f096212a45398a81020e057c36486cb0e961c541ba8d9f0cbe2a1c09b85dd14f5002608f836f017a0c240148697056a14d42ed85d923ce472480185050346002437e411f951228a404f8916817b245c08e838714a628e417180fb08b629ec2328a87077a170451480bd1511047648b900d1512027c51440e782ee2982070d0ad143d034e07082d0812f42fc531408594e629dc2aa8a5a80c7018c24790dd0a61018e0698063010a25d4249809712e102160698063093e125404289fe81a7018c4b5896d093e27e2042c085012f239c234845b01a50216031849f120211a422d809680c708f42478bcb00c6126c073889f010a27ac4fb88fd023e0c72073c063091e126c24a80e70d5600641f585310c1a077c3be8751039a067c2ed85050801039e4fa88a3010a228c4fe80e714de27b2073c8ff063a14c416c82e32046279a031c06311ce11844b640638a62123c8e481a114de25a424688910756170447387db00c6116c4b783bd0bba2afc50582d90bca11fc3c9827912e6047418e40d392de056c4b8409793fe056c4fd40738386145428980b680df01bc0bf8bca80df40342b2803d01a6025c0bf90dd0612403401e80d3233205f40b9807300de064c197813101ce3102069c1fb1dba05f400f816702e600f4047855701a60334021862900c217ec0e9830883f705fc86e8bcb0619009e01381fb0f9507f61a2802483ef00d465e41f18cb6111c2a48a64832f065c79240a9838202a2007c543001d07be1a584de825f10cc09741558ce60552070c0e105e507960d4848283bf170410241d781de2ec20e3c1b5061506be28481ae83830234376419d88220b9a0c9c17306c104ce09982b482f719dc1ef40a5892a02920b0c2ed09a5055633e81f0826b141c178411d8106151a08ac1771171042e6cd91a08207040c01240eb804a0194075410380ca042a075c1030075037e1aa900d06a5036e2aa84f681af107c2098eac80f31594006900d022a403402d86fd01ae07e404c88071296462400e80eb1fa62e0c12b8fc100f2019402d80d703f2201c4a580eb1fa64034012897d014207f454980db09b2037c32585c10612077a06fc01f1ab5036e00f85bd0339035e014800d0f9603b443e40b5a026008438d8713141a1c2c4de80b503b622f205ac7ed03ee26544c98f71132d01ee3ff81db0fde384a01cc3c5090d004612c82c70365003e2a680d6801b00e4008800b00b600a4006800f01b602a48c4807b0a4e149404f8d870b8201043c98695016a0d0c27382dd049901ee006807b01b7003c006808d109a0234376809f091a295a020c5df0a4e0cf2007c00f001a46ec020917708c602a2020c00f001a019480680a92312036c6c3400f801e016c01c804300ca40342fd85ca801f016c01c80410452003400581350dfa07e4007811d1b7e345c0f983bc801f016c01c8041001a002c0088229026a1bf428c8029001e058405d8fc1023a149c34d826101be0ef441281550bf208d41cb4161801a0fac09ac08d0dda11843ba411d801a01ee8bb8465015100361c38039007a003403d8faf17963d6c8cd84a70142492c64f407b80b60c0c03d896103963ebc5e58a27007a00347ad919b1b221df42538d79014216ac08e92370769048e292855c8233186c1ae410b820601fa071c0a119c5037e29b85fe81b337ac06c409f81b6187470a8465013e0e1c7d7869f17960b6402383371ede123c45c80250182028204fca8722ee295404f91a681b702f486f8648817b0094080834b00b618745e1869b06ba01fc5c98065017a037c7f883cd200608b42b280db07622f4c05040df869622b4176878f0e361b4426f88b50766116c45940bd97261cec30e835d004a02f4816909f0232327205ac0e3115502c6046805b00520c2423881f9073a17a405a8255056a152c09140a9a326245a046c09f0052016c046805724ae07f4807853301be02c4021408d813e016c07b8029201e495c054817b1266)) (q (ReplayFast.packedGroup 6 0x14940148d11028e321466e8537084a344a046cd0d002a14c40468cfb043e33941f58faf21261bf2046c07d198614c4106803505b2023468982a703c21ba43938d090a2e02c42948d111a1a09e43568d0a811b141c8df407d80fa3394111821b1a1a00547d7841d017e42c4133407d8a1214b428b8d0880ef12c430d4075808a1faa038c51d12222b6c16e8ac280bf0d9406340579f0245ca027c2850c622faa023c01500ae345c02b80150a2e07244394043808a026a01ec54914b500ce8d58a5a805f01bc53f40218422291a00ec0870141005e2ee805e802b005491b8017004207241f480570e0243d492f825300e1005600b802107d2015c00a8d7d00b600f46c28e85003a010a00ac02107d2015c292801501421c040278ce6802b005c01785250042015c8298015193d00be0198564802b015c1f480210e02013c6738009015a07248e4869b02de011c07b801501b200bc23a882f0eea04e40b840718c7e00cc91e4043802e03dc17b869b07d20b8440f80210392015c0b786cf0a62472430b91910c7d00ce0ba8c5a803b1c0492f82e8802f015c0218047039203dc1f48033002e05bc1a18305021e319408b832904a5005e0e480332392011c07b805700e205bc00383430bea11dc2d08aab002e03cc81382d709e100568c8807d0762317c92481b3002a00740994071806601c41e683e91b0a0ebc01990df008a0b64023802101ee0fa402b8c9f121a00940e3807508b62ca203ac46b014209ec0a14071839200cc8e4804500420fa402b807114b605bc1a19191193d01c60228021000e01d46c583c71e35011e01081c900ae284a019c0f706190086010805b004200cc23e81c909920fa402b8ce704a639c436e40418aaa042a01ed22f01ce0ef2019c02100ae0baa010c3e900ae05bc0198021011a2bac8d68ce6806706340e4856510a604348e4402180ae063448f816f00ae063482980f707d201dc28c8021001600f4048820b008e1a6c29380410d9e2b143e182b9017a0d641658033143e28b44d18a1a808f14640108091007a01dc0c680f707d248a402387bf006e009466d8a21143a05341af8440808f48dc5cd851924520084005820b0122063407b83e906ba1a5c0ae8071017a2a34023857e80e3069c16587028043072407b80210a4e01c42ad8cdb00a101c601085070a4e146406681c9011e06640388e63096d008628c807702de015c0c69053019a072407b83e9237e1a6c010808f0332398c8e440218a32020c0fa90bb0ab604cc3c98ac50f860ae401b802506be04940108a17140a036c504418d80ae010e003804282ff0d34196417b8a2a144c2c88b6c82e705348c44171811a295a0b3c271109d058614e82a9052236ba092ca07149229445258125147d056605091aa810f326c0a783bb078e3414043883519fd05460f38cfc829f303c0ca800f02a2053c1f54151832a267c2a0925f001e1c020a7c3d119f90536046884c827315542b28f1a826f01bc7b140d181a2243209ac1d724022ec2088c387126501ce29285f7000e07642db826a80731fb437140078bf6141c294851323e248dc039801f026e01140e184d7026a104409c9093000e08341118bcb18b6044404c80fd007104e62fd923700e6007c28385290a26070c09a869718b60fac26240738bf6141c0398528826f17ec2838529201a070a07cca111f1e3472024c0e300d60122073c50722a101d6230890c8093341468083c30772340c67f81d50a0e338c0508ab7193627c403a847b064a143c8df40478a6207fc024886b01f217a43bf884f049a331407381db008e019417788eb16260be4659826317ad02060408a5a826306dc1b9871b0d722a7a08fc06511e600ea08ec65f0cd2162201cc6fd1aa6382401c8e9481fb18943078a4681e3072c7c040e7998a339c67e8cf5051a230a05ad22101e102ce20b8170801f015c1038d55001e00a428983870166015c1bc8159016a15f41f58030801f02cc02b838706f23d1c84c80fd07d6047412a800f01cd04761f586fd1a7202d207ec057070e0de484986fd1e8e02cc05a854905d2047469c84c309820f5407e411da46e351c70a40fd80ae3d1c2a482e908f60ad40f5848f05f60ccc1c380190d9e177401780810b0e297486f89db027205dc0c680c3004a03f46b340e795d600c205ac0371492282435d88ae816735f411385650d2e02cc08684c4816735f402b8019044e02cc42985650a0a35942ce927900d60ef411086a104aa010434b900d070e21e44038f750ac608941f583e70352068c3b891c90efa0f6c2478f5b010e414413a828300d228a4312879d016a2872059c5050a260f8c730400f801e02ca025c63b0c2218543e3402d97c239240738d8f005a015c1d38f1716fe078c3748f0f0e4e012c2798f1516d2427c93240e780ae1ecc0258f0e81b3129c1ee83b0817f21b467d40bd83ea0542058c51722d1019e28a9168808f19d47f94037922e397c48b8047006e1a7c7b78066808f00dc02390df2399011e5298037201a2a245398f59006e4034544868d037a00241bb87150ed6011c2318a870d3645d454090630a75011e01b900d017e2a2201bc025036a00dc544804714a629a403380b100123be438d87110e82125c494901d07822982023c037151200945148387008e0bfc54385ab0da62a048d285cb01b1) (ReplayFast.packedGroup 6 0x27664b809197c235543f1408f8016012a03bc00f19dd017e0ea80a9013e05ca002c1dd032e0e2c14980048097003c6764033814200ca024cbf9001100f6396803c8087384470486231c2500fe01f800b1a0900fe021804b1a0600fc20e8cc100be002403b81b1055a012468340778096107c681404b808600fc8038cff0772038a01fc043007e012a033c31b0192255c2c181e91db2037a02fc0e30786055c681403f807e038c1dc819919fd012e66080491a0e00ec0c884311f5606c41dc8d0319fe054468040438aa2273c071403584b600f200cc2ed06de054c00c803501f5006634d82ed02a607f40dc836f0016017c1ae80670236010c2d380190be2012a021c15306de002c02f835d02360bb434d8067008617fc564841d0bbe1ed200cd1c9033e10dc24480070031012e0a98b93080635d42f0831114be299402580ce80cf04040a981fd091e129c033813d02be031436581330e2a1aa401b4067950a02fc0b28a5e8087054c34d8045006a017c1ae811b2392068c0218b9308060d7402281f08097125c24a8a648087054c5c9835d00b600a40ca804b0392010c12c8491006e07546a2821909ca09b424b80be80bf1a6c0018076806b1a6c0a9804500ca046c1ae800302ba186c2478035014215b40b8403582a607f416c8163038615b415b8a5e802f005c001800b05e9005e001800b047e000c00588690c1e09447d791f305b2403402d8065201a46ac0b589a102862b0c55d833b0262352a001c6950b8216fc033800300d600d43d08659038e048c306851700b6005c60e80d6806b017c2dc85bf0be202dc06a800300ce170480680650069017e0038386806b037423086ec8007000c31a808d030e0c92001c635064a000c325864f0b7216fc2e0900d02de12a407c81028007019c23089050b7216fc00180d502de15ac3408067201a027403480a3068a041c19f84a90122115c05a805f01ee00d4079808f02160d9409e83a1015604bc22781210db1017e0338107068a16fc2dc800302de1a04327805f014a04bc0588b00816b000c340864f0b7240348c580b515ed02960338107068a16fc2dc800302de1a0432780a500be2c2c05ac12f0163113c2298d968123250c048890d014a251a051d00d004902763278fae8007193c31a853500061a541c040038b8218d434a82b50bba1b3c001853500ce403407d8847013a24aa001d00d03fa000a02fc33f15da029457440038b7e18d434a82b5031a1774367864f00ce16e42e0900d0c4a03d4115854d046e18640ca8025140e0d0408780691462293c52880a3024e04f4001805f0e9a0fba02cc0591361019e2e0808080b30ce41a289aa8093001c024402d805a349a026c2fb00b1010e0e0805a8017002c021800b00d6019c02290e3077a176c89c800f016a346c022806b077a002c87185db227202d400782290a0a06342a085d910f6177c34d8ac904a20454618884d1af601341f3808d0061002e022838700d60114058886b01a6141487183bd0bb2176c43d87a3109a2f8483a800b109d02c6282916902f63ebc35081af01a62f84282874301621e8c25a40d38a0a01ac0338045083a034c0bd838722d2037c7ad85b12392067c0d4412b83b6091a033c06702561434437812b0a1a13a42b1412b80ce04ac142859f09c62ce402290e322d104ae095806701da011408a8f6900d601b468a900500e104ae0da804511390456022838680cf011403385df00d6438a033c04522d2019c91b851905aa068491e847320c101be08a8a628087003c021404b801a42f2023d00d01310046023805b0096011c0ca804b0256026403786770cea011c0b68179061200440fc80df035a33240e6412b8d3601be04c81831fd9012e8f28098808f003c04c806f0306001c5528179008a110c628812b14b602cc1e88ce680330064023804a804f006401341238032048a08ac047022907560238d8681c3011c07041d3808e08ea0e6c04710f10726023825680bb006402e40ff808e03fa0b1c04702c501a60238068838f0064207412b808e04aa0e1c047047107060238470836b011c19941b3808e22120d4c0190669069e02388948333011c8cc4195808e1bf20c9c0190f8d063600c87ba830f00643db4175808e45da0b8c047237505be00c87b082af011c71d4099808e02620a6c0471115050e02388c4827f011c4504139808e2242099c0471175049602388a8822f011c441410f808e22b2086c0471171042e02388ca81ef011c45f40f3808e233a073c047111d036e023889e81b3011c47040cd808e2342063c04711b902fe02388b4817b011c45240ad808e239204dc047112d02460238888811f011c469408d808e0faa03ec047115d01e602388d680ab011c4514035808e235200cc0470031007e52380fd0cb100560fb813e801333947d78d0d002a007c0048f131192342200fc079011a007c01a8d13000e141c2fb85b71a12145c3e68841051500d6686807d011a01e40478d11198600d42f5809119f617f42fa8d0902ae10946858389077233cc2438055041e335a048c0351a1a061c15986e90e4e342421291230aa6342a047cfaf002a011431383eb00d63f041de825d016a342203ccc9d1f5e01f46868015011e0114035807903224622047c07d1986016c10682b30dc21bcc6868015011a3ebc0048f13048a))) (q (q (ReplayFast.packedGroup 6 0x10e2988a49071e010c06690df0135010e2988a49071e00dc02d8003001e36b402190df01ca012a021ca49000626cc2aa85851a3234843bb808d0d720f4467580c2807b155431e40398af2242a01ac2a500fd00ce3f1801680571efc00b4027921a00dc013802b1216004c48c402b8066045c136808e804f000c019802b004e045c0128a8f123500ce2aa8003123500ae4858bcb0056000c3478117004e05dc2538faf004a246c48a8337036e0802015c0031236244400185650bd6045c0138177013212642d48d8d1b1e370c7d740278006159448d85550096000c48d811704ca02a402d8faf0fbe240c76c834d1232005c6048906803f0d1c00b401d802614c200bc017143a004c04a401786de002c00b8003148e0d742f180e1013235da00bd1fd1456049401b826d0006002c86f8017024a00dc13680030016012c23080d0802f2b54025401383961a7c7c08303008a016c00180910095000e013801d0986044c00e86970026000c31a802a802700d400f80330076005c00e80270016015c34b90050bfe004c02384ad008500d60198017003e0074013800b0952130c02b8697201a19ec34080a7200a0ff42ca83f9077a49240fa84ad00a500ce00b801f004e007400584a90986015c34b8007200a00cc340818f0bea0ff42ca8011156217a492484ad020a0c22019c01d0952015c0138017000e401400f800b09861a5c019803902b100ce32a8da70c1205540f2819d07b2094a00bc01f004e007400580570d2e403452d8035002e00cc01c8fae8067001c1ab827d0cf61a040c7838d002247cc07f8a23195234a200bc027003a002c00f805714b600d400b848f201a0c2401e8337007217a4019403d806a009c00e800b003e015c52d8017061a087c1848007201a279403f813b12222bc402c8128802f005c2fa8039802215d40d584ac806b007c02b803b006a0be403880030f2d00d600e800f00ae40347d9891102ae03fc4ae401f80ae40346f5401d8016007402b8697201a1c248328faf003e00d46fd819a806b02646ba401d801600d400e900d00ae0194008800700b600f201ac01d043e1a5c806803500062f2c08c4035803a2f2c18480570d2e403430d80ef1a91007603080570d2e007400183bd0072020200ec06100ba015c34b8067003a00e45e582f8803b1a5c02e801d04e200d2033c05d003a03bc34b80f1059e24ca02ec057201a03ac04c814e806b03c4499401d806a000c030801d00761a5c2d3833700ae403407880690282074c08f83730d261c5c38c87870ee601748e0866d0bdd017647a8a2a803b1a5c00e80f1000624ca00ec69722de007201ac697201a0e1c30d401d81d2019c16980ef00ae05742d2805d00ae403404c801d0069019e2ef85e900ae2552030cd9d00af015c033800314de05d423280a880af019c00184b1201a14c404c8057070e01d42a4810480af026466d806f15a100e63298c1d04dd00ce17c803700d2015c581883b04da00e2013d00d001e002c01380991941009e01386ab201a01940194027804e484202bc0d9029a11740634053a01a1a5c02b80ea80870e1c8b94031a01a001c0338064803b07e400e8a2b08ca06ca00ec21f003a07e41c38194803b1d0c10f801d05be010a00ec21b0a3248a4110801d2256346a00ec221043e00c400e4043850a252c036403183f2087c088401ba01a010c0298061006201dc0568b3f162a006c18e846101062cec59884b300dd006e59f80ad05b20b8c2988ae700362cdc65586bb154d006e05681bb08b63dac59e86b3123a09c437b801b154d021622d8b0e80ef1194018406f8a9201145ba4031808600c4046900d00a62534030914f008640344b180e7121a014c4a681bf00c2259413d883d0ae2117c22c8551124a256c4af8fc10966056c28880b280c301bc0078061007e118486f8053201a2c241768ad680df403486f8be512b5018686f8043201a0114025808508c2246a029c043201a0e1c022804b012242ac0218387008a012c80685cb010a178c04b85ad00ed010e8068043070e1a7c48d805b06062a2c7b7846314ed010e80681d48057141c1e5402780060eb2002c005004a0d2c013816b0033006403240279f5e075407e88168043052c0134005800a010c1a3900d1f5e07143c68195004224dc0c2818b02960034259913b249641f40308db501763ff2002d00d000a3ebc0ea4005809605ac00c80531c2600ac0024053a01a0ab48af8d3c808705ac02580430c46001400c802b81da163c677401980ce006402d80a100a63ebc1c38303066e0b640378037011600aa037c69f006e025c5458919021a1a2c0dd8bcb1ede129c012806f04022a0a029c01900ce017a011c08903110066033800b0096027489d80370046025c86f809906ba014c0128019121a15540bb81328047019c01184651219008e005804b006e1554011409d80ce3ebc0e583870d3e004404e8a650266002c17485490966129c0bb8d392492317c0e791f306250276033800b00960e1c04880970b5601da048c2ff060602bc4934067a01a1a5c258800b1796186a029cd5f1aa60abc14b82ad1a56353c5568d3c809f01dc048804f0a02028c0b0404f813a02440518ca500ce142400591ab19d223ec673851700a614b41288ac9009e162c488404f8326013c2a783d1103d028e28482230c8d) (ReplayFast.packedGroup 5 0x140ee80070a0100260078009053e00fa00cc005001e07740954015802a0014007803f054a32b200ac28d053200ea002c01f000e0054002805b0032005a002c01f002e001400a821f004203b400c800d0461008600b800f0059007e00782eb03ba005400b8005001e08a40fc80211dc22ce400f806c804300ac13a8d9301da003401480208033003c67282ad19dd001600c8031000e03b400b8045002a077402181370009010e00a800f001100c600b8019002a003c003802d83da002200cc01503ba005c0188017003200540ee900d1f8a00b40ca82750b361e245b885cf032605140399050803300540ee8017003200c602d805904e9006600b801503ba00641bf8031005609d40068d828063141c09a4019802a002c1068017003200b40ca804300ca077420884390faa032a016c00f003e00fa00cc1dd002a005c0ca8274802b00b400a8ee121360c6c0188019030205fc0298308806300b400a909b06363da4770800b0032054c0be818102fe10ec490817100e2092a00cc02d002a3b8400c4015805a002c0ee8047000e0b04018800f00b6012c026815302fa060400e85491b02332c67780150c421c943ac84a4809b011c01680070033006400b404781d200c6016800f03ba00c480680471db232ac0fc8229058605a45a580b902120952023c02d006205f40c0820d0016011c00382fd032a36042a48486808f00c41c3802d030205f480681530016011c5a590dd032a336c6c0824a806300b402682fd00620d72026c02d00ca0154208802d03ba08340058f61171e0034026838719b5015601680650a5e0e1c1ae402d805a001c02a4059801e077400e81d100af141c2964055870e00b4023c0ef06ba166c3c485cf0bee3dba016c02d0022003c0ee8191002d00ce0078046805b00cc0228017009e016c106800f03ba069401681471929011e10a803e8067003c01980a1008e021a019c1dd006501061e380a0807b0ac41984035813e009a00fc29f0069007600e88f7007a06f4298805b00aa437c02b801f00820a2200fc03d003e015e00d805580aa016c47b803d037a000c01b805920261c6c02e897500ae27ca02ec03d11ee06f402d8059139a010601b806300810166001904880af018c3f6405591ee14c402a90df08c2036a02ac8f7007a000c05e81a7027200dc0de805b20261c6c368801703de118402a80db02b6116c09f40539796011434d90dd0231011e0a4801680870654025402d805a32dc1588ccc807b00dc524805b00060e3c0218047007a18f454f894d16120f0c1dc86b30d721d2c3bb811d0f022c440ad8084808f000c03c8a49006e155402d8dad0095)) (q (ReplayFast.packedGroup 4 0x4099800900950006008800700020012003c017000e00d40064007800e000c00a8013002e006c48d80251796299424780c0801b00440058037001a003c003804b05fa005c2aa8bcb14c628cc013831708c6290452d834d094e00943698a5e802b0b640084013866e003a008c387000d003e7d78006801b004c00340098aaa01f2002c05b23e60012003c017000e00247ca805b20f2013a004c00700b60032003c0070006017a003c00723e6089c0024007800e00245f0803e800f005c66d800f0bbe04b40038be10436059a003c007000a48841108270801f008c01c400d800200160028cbc8013001470340079c1600160058009003a005c0038009000a003c0ee80330126004403d4007802e00540508005001e07740068007005e36e41e39230802b001400781dd002e001c3fc40118a32015a006c007000a003c1b84009802e00340048015002e00340ee800f045200440358b85000a003c00c828d19c2326405040198a0e00140078051237a33f413f81f2802b003400a80168023006400b400d802e001400781dd001a001c024400d802201140ee8007002e00140078db9003e083400b800700420034002800f03ba48c40a3841121fe3492010c005001e1fd200fc011002e007c022800503ba001c01e865d04fa0a6c0208d2c803f) (ReplayFast.packedGroup 0 0x6005c0008133022e027c001800b006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26174 : (runProg 6 (evenMask 217) (s26174,get4 s26174 0) p26174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4270 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R (R (R Z5313 u22 22) u86 86) u90 90),Z960,Z960⟩,⟨Z2115,Z6306,Z2115,Z2115⟩,⟨Z3124,Z7191,Z3124,Z3124⟩⟩,⟨⟨Z244,(R Z4733 u76 76),Z244,Z244⟩,⟨(R Z1282 u90 90),(R (R (R Z5409 u22 22) u86 86) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R Z6639 u40 40),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z7500 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R Z4936 u76 76),Z471,Z471⟩,⟨Z1429,Z5726,Z1429,Z1429⟩,⟨(R u49 Z2550 49),(R (R Z6822 u4 4) u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R Z7717 u40 40),Z3560,Z3560⟩⟩,⟨⟨Z716,(R (R (R Z5079 u22 22) u86 86) u102 102),Z716,Z716⟩,⟨(R Z1654 u88 88),Z6055,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7010,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4310 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1006 116),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u44 Z2148 44),(R Z6378 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3194,Z7227,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z305 15),Z4778,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,Z5463,Z1300,Z1300⟩,⟨(R Z2369 u48 48),(R (R Z6724 u4 4) u40 40),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3317,(R Z7544 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4955 u76 76),Z512,Z512⟩,⟨Z1481,(R (R Z5799 u102 102) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2635 113),(R (R Z6867 u4 4) u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),(R Z5108 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z6103,Z1873,Z1873⟩,⟨(R u113 Z2955 113),Z7052,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4448,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2187 u98 98),Z6442,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3215,(R Z7276 u40 40),Z3215,Z3215⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4813 u90 90),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1369,(R (R Z5533 u90 90) u102 102),Z1369,Z1369⟩,⟨(R u112 Z2494 112),(R Z6752 u4 4),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3420,Z7587,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5003 u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z5955 u4 4),Z1507,Z1507⟩,⟨(R u113 Z2732 113),Z6906,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩,⟨⟨(R u79 Z786 79),Z5176,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,Z6155,Z1934,Z1934⟩,⟨Z3003,(R Z7098 u35 35),Z3003,Z3003⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4616 u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1190,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z1190,Z1190⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6518,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3233 63),(R Z7381 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,Z4887,Z406,Z406⟩,⟨Z1399,Z5607,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R (R Z6793 u4 4) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩,⟨⟨Z695,(R (R Z5054 u76 76) u120 120),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6006 u4 4),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6960,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3774⟩,⟨⟨(R Z886 u22 22),(R Z5228 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2025 u111 111),Z6218,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3056 127),Z7124,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4282 u22 22) u86 86),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z967,(R (R (R Z5318 u22 22) u86 86) u102 102),Z967,Z967⟩,⟨Z2131,Z6346,Z2131,Z2131⟩,⟨(R u127 Z3151 127),(R Z7204 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4740 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1287,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1287,Z1287⟩,⟨(R Z2344 u111 111),Z6659,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3265 63),(R (R Z7505 u40 40) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z482,(R (R (R Z4940 u22 22) u76 76) u86 86),Z482,Z482⟩,⟨(R (R Z1443 u76 76) u90 90),Z5737,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6830 u4 4) u35 35),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3578,(R Z7774 u35 35),Z3578,Z3578⟩⟩,⟨⟨Z720,(R (R Z5083 u22 22) u86 86),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6070,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7020 u40 40),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3861⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨(R Z1017 u88 88),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2152 44),(R Z6398 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3198,Z7236,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,(R Z5509 u90 90),Z1304,Z1304⟩,⟨(R u112 Z2377 112),(R Z6732 u4 4),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R (R Z7550 u40 40) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4967 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5804 u102 102) u120 120),Z1492,Z1492⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6884,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3641⟩,⟨⟨(R u79 Z748 79),Z5127,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u33 33),(R Z6115 u88 88),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2977,Z7067,Z2977,Z2977⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4520 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1153,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1153,Z1153⟩,⟨Z2230,(R Z6459 u35 35),Z2230,Z2230⟩,⟨Z3219,Z7292,Z3219,Z3219⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4836,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1376,(R Z5540 u90 90),Z1376,Z1376⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z6757 u4 4) u40 40),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3451,(R Z7617 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5009 u76 76) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5963 u4 4),Z1516,Z1516⟩,⟨(R u113 Z2743 113),Z6919,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3730⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5196 u22 22) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1944,Z6170,Z1944,Z1944⟩,⟨(R Z3013 u90 90),Z7107,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R (R Z5391 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2295,(R Z6571 u35 35),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z7412,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5655,Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R (R (R Z6799 u4 4) u40 40) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7672 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z703,Z5062,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6026 u4 4),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6975 u40 40),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3817⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5259 u102 102),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u112 Z2065 112),Z6230,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3063 127),(R Z7144 u35 35),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4290 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R (R Z5322 u22 22) u86 86),Z972,Z972⟩,⟨Z2136,(R Z6358 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3162 127),(R Z7213 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z284,Z4751,Z284,Z284⟩,⟨Z1292,(R Z5420 u90 90),Z1292,Z1292⟩,⟨Z2355,Z6710,Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R Z7511 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z492,(R (R (R Z4945 u22 22) u76 76) u86 86),Z492,Z492⟩,⟨Z1452,Z5746,Z1452,Z1452⟩,⟨Z2594,(R Z6837 u4 4),Z2594,Z2594⟩,⟨Z3613,(R Z7801 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),(R Z5088 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6079,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2921 49),Z7037,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4364,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u34 Z2156 34),(R Z6414 u35 35),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3203,Z7244,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4792 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1308,(R (R Z5518 u90 90) u120 120),Z1308,Z1308⟩,⟨(R u112 Z2386 112),(R Z6737 u4 4),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,(R Z7562 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5816 u102 102),Z1496,Z1496⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6890,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3668⟩,⟨⟨(R u79 Z754 79),Z5141,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z6134 u35 35),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2988,(R Z7083 u88 88),Z2988,Z2988⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4542 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R (R Z5368 u22 22) u86 86),Z1174,Z1174⟩,⟨(R (R Z2240 u108 108) u111 111),Z6470,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3223,Z7321,Z3223,Z3223⟩⟩,⟨⟨Z390,Z4852,Z390,Z390⟩,⟨Z1389,(R (R Z5558 u90 90) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R (R Z6765 u4 4) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,Z7641,Z3456,Z3456⟩⟩,⟨⟨Z669,(R (R Z5024 u76 76) u102 102),Z669,Z669⟩,⟨Z1542,(R Z5978 u4 4),Z1542,Z1542⟩,⟨Z2753,(R Z6947 u88 88),Z2753,Z2753⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5201 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,Z6186,Z2004,Z2004⟩,⟨(R Z3017 u90 90),Z7112,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1204 u22 22),(R (R Z5398 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2318,(R Z6595 u35 35),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7427 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4914 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5691,Z1408,Z1408⟩,⟨(R u113 Z2538 113),(R Z6806 u4 4),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3508,Z7684,Z3508,Z3508⟩⟩,⟨⟨Z707,Z5068,Z707,Z707⟩,⟨Z1617,Z6034,Z1617,Z1617⟩,⟨(R u63 Z2815 63),Z6984,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩,⟨⟨Z922,(R Z5283 u102 102),Z922,Z922⟩,⟨(R Z2104 u33 33),(R Z6258 u35 35),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u116 Z3099 116),(R Z7157 u40 40),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R (R Z4192 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R (R (R Z5327 u22 22) u86 86) u90 90),Z998,Z998⟩,⟨(R u34 Z2144 34),(R Z6370 u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3166 127),(R Z7218 u35 35),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4761,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1296,Z5441,Z1296,Z1296⟩,⟨Z2365,(R Z6718 u4 4),Z2365,Z2365⟩,⟨(R u127 Z3294 127),(R Z7521 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R Z5790 u102 102),Z1471,Z1471⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6854 u4 4) u35 35),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3617,Z7839,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z735 15),(R Z5102 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),Z6095,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2946 113),Z7042,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4400 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1069,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1069,Z1069⟩,⟨Z2181,(R Z6423 u40 40),Z2181,Z2181⟩,⟨Z3211,(R (R Z7258 u35 35) u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4797 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5523 u90 90) u102 102),Z1356,Z1356⟩,⟨(R Z2399 u102 102),(R Z6747 u4 4),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3397,(R Z7569 u35 35),Z3397,Z3397⟩⟩,⟨⟨Z618,(R (R Z4982 u76 76) u102 102),Z618,Z618⟩,⟨Z1501,Z5841,Z1501,Z1501⟩,⟨(R u49 Z2707 49),Z6899,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨(R u15 Z761 15),(R Z5160 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1930 34),(R Z6142 u40 40),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2992,(R Z7091 u88 88),Z2992,Z2992⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z179,(R Z4592 u102 102),Z179,Z179⟩,⟨(R Z1180 u88 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6502,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3227,(R Z7336 u40 40),Z3227,Z3227⟩⟩,⟨⟨(R Z400 u88 88),(R Z4869 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5599 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6775 u4 4),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R Z7658 u35 35),Z3463,Z3463⟩⟩,⟨⟨Z690,(R Z5040 u76 76),Z690,Z690⟩,⟨(R Z1550 u86 86),(R (R Z5994 u4 4) u35 35),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2777 u22 22),(R Z6953 u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5207 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2010,Z6203,Z2010,Z2010⟩,⟨(R u127 Z3045 127),(R Z7119 u35 35),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z5403 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2328,Z6622,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R Z7489 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4923 u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5720 u102 102),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6817 u4 4),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,Z7708,Z3540,Z3540⟩⟩,⟨⟨Z711,(R (R (R Z5074 u22 22) u86 86) u90 90),Z711,Z711⟩,⟨Z1631,(R Z6046 u88 88),Z1631,Z1631⟩,⟨(R u127 Z2849 127),Z6991,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩,⟨⟨Z948,Z5297,Z948,Z948⟩,⟨(R Z2109 u33 33),Z6290,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3110,Z7172,Z3110,Z3110⟩,(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4272 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R (R Z5314 u22 22) u86 86),Z964,Z964⟩,⟨Z2121,(R Z6315 u35 35),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z7193 u35 35),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,(R (R (R Z4735 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨(R Z1283 u90 90),(R (R Z5410 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2340,(R Z6647 u40 40),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z7501 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z472,(R (R (R Z4937 u22 22) u76 76) u86 86),Z472,Z472⟩,⟨Z1438,Z5732,Z1438,Z1438⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6825 u4 4),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3572,Z7728,Z3572,Z3572⟩⟩,⟨⟨Z717,(R (R Z5080 u22 22) u86 86),Z717,Z717⟩,⟨Z1655,Z6058,Z1655,Z1655⟩,⟨(R Z2881 u52 52),Z7012,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4312 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1011 116),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u44 Z2149 44),(R Z6379 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3195,(R Z7229 u35 35),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z308 15),Z4779,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R Z5473 u102 102),Z1301,Z1301⟩,⟨(R Z2370 u48 48),(R Z6729 u4 4),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3319,(R Z7545 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),(R Z4964 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R Z5800 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2636 113),(R (R Z6868 u4 4) u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩,⟨⟨(R u79 Z744 79),(R Z5110 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u33 33),Z6106,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2956 113),Z7055,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4464,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1075,(R (R Z5356 u22 22) u86 86),Z1075,Z1075⟩,⟨(R (R Z2188 u98 98) u108 108),Z6446,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3216,(R Z7277 u40 40),Z3216,Z3216⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R Z4815 u90 90),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1370,(R Z5535 u90 90),Z1370,Z1370⟩,⟨(R u112 Z2495 112),(R Z6753 u4 4),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3433,(R Z7604 u35 35),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z646 79),(R Z5004 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5958 u4 4),Z1510,Z1510⟩,⟨(R u113 Z2733 113),(R Z6908 u35 35),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3704⟩,⟨⟨(R u79 Z787 79),(R (R Z5193 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u34 Z1941 34),Z6162,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z3005,Z7099,Z3005,Z3005⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4628,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1191,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1191,Z1191⟩,⟨(R u44 Z2258 44),Z6519,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3234 63),(R Z7382 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4888,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z5620 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R (R Z6794 u4 4) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z7666,Z3489,Z3489⟩⟩,⟨⟨Z696,(R (R Z5055 u76 76) u120 120),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6007 u4 4),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6970,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3810⟩,⟨⟨(R Z887 u22 22),(R Z5238 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2027 u111 111),Z6219,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3057 127),Z7126,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4284 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5319 u22 22) u86 86),Z969,Z969⟩,⟨Z2133,(R Z6350 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3152 127),(R (R Z7206 u35 35) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4744 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1289,(R (R Z5417 u22 22) u86 86),Z1289,Z1289⟩,⟨(R Z2345 u111 111),Z6695,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3266 63),(R Z7506 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z483,(R (R (R Z4941 u22 22) u76 76) u86 86),Z483,Z483⟩,⟨(R (R Z1444 u76 76) u90 90),Z5738,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6831 u4 4),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z7775 u35 35),Z3589,Z3589⟩⟩,⟨⟨Z721,(R (R (R Z5085 u22 22) u86 86) u120 120),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7026,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1023,Z1023⟩,⟨(R u34 Z2153 34),(R Z6399 u88 88),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3199,Z7237,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4786 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1305,(R Z5510 u90 90),Z1305,Z1305⟩,⟨(R u112 Z2378 112),(R (R Z6734 u4 4) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R (R Z7551 u40 40) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4968 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R (R Z5808 u102 102) u120 120),Z1493,Z1493⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6887 u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3661⟩,⟨⟨(R u79 Z749 79),Z5131,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1897 u33 33),Z6118,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2978,Z7071,Z2978,Z2978⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5365 u22 22) u86 86),Z1154,Z1154⟩,⟨(R (R Z2236 u108 108) u111 111),Z6463,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3220,(R Z7308 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z380,Z4838,Z380,Z380⟩,⟨Z1381,(R Z5541 u90 90),Z1381,Z1381⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6760 u4 4),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3452,Z7622,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),(R Z5010 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5966 u4 4),Z1519,Z1519⟩,⟨(R u113 Z2744 113),Z6921,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5197 u22 22) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨(R Z3014 u90 90),(R Z7109 u35 35),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4656,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1201,Z1201⟩,⟨Z2300,(R (R Z6574 u35 35) u40 40),Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z7422,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4907 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,Z5656,Z1405,Z1405⟩,⟨(R u113 Z2535 113),(R (R Z6802 u4 4) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7674,Z3496,Z3496⟩⟩,⟨⟨Z704,(R Z5064 u102 102),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6027 u4 4),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,Z6978,Z2806,Z2806⟩,Z3823⟩,⟨⟨(R Z914 u90 90),Z5261,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6238 u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3071,(R Z7145 u40 40),Z3071,Z3071⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4292 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,(R (R (R Z5324 u22 22) u86 86) u120 120),Z975,Z975⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z6359 u88 88),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u127 Z3163 127),(R Z7214 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4752 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1293,(R Z5424 u90 90),Z1293,Z1293⟩,⟨Z2356,Z6711,Z2356,Z2356⟩,⟨(R u63 Z3273 63),(R Z7514 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z503,(R (R (R Z4946 u22 22) u76 76) u86 86),Z503,Z503⟩,⟨Z1464,(R Z5750 u120 120),Z1464,Z1464⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6838 u4 4),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3614,Z7813,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z731 15),Z5089,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z6086,Z1808,Z1808⟩,⟨(R u49 Z2932 49),(R Z7039 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4368,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1048 u22 22),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2168,(R Z6415 u35 35),Z2168,Z2168⟩,⟨Z3208,Z7246,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4793 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5519 u90 90),Z1341,Z1341⟩,⟨(R u112 Z2387 112),(R (R Z6739 u4 4) u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z7563 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4977 u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,Z5817,Z1497,Z1497⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6892 u35 35),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3680⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5147,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1920 u102 102),(R Z6135 u35 35),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2989,(R Z7084 u88 88),Z2989,Z2989⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4544 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5370 u22 22) u86 86) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2241 u111 111),Z6487,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3224,Z7330,Z3224,Z3224⟩⟩,⟨⟨Z392,Z4853,Z392,Z392⟩,⟨Z1390,(R Z5566 u90 90),Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z6766 u4 4),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7642,Z3458,Z3458⟩⟩,⟨⟨Z671,(R (R Z5027 u76 76) u102 102),Z671,Z671⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5982 u4 4),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2756,(R Z6948 u88 88),Z2756,Z2756⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5203 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2006,Z6190,Z2006,Z2006⟩,⟨Z3018,Z7114,Z3018,Z3018⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4684 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1205 u22 22),(R (R (R Z5400 u22 22) u86 86) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2319,(R Z6599 u35 35),Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7443,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4918 u76 76) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R Z5717 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2539 113),(R Z6807 u4 4),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,Z7687,Z3517,Z3517⟩⟩,⟨⟨Z708,(R Z5070 u120 120),Z708,Z708⟩,⟨Z1627,Z6035,Z1627,Z1627⟩,⟨(R u63 Z2826 63),(R Z6985 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨Z934,(R Z5284 u102 102),Z934,Z934⟩,⟨(R Z2105 u33 33),(R Z6259 u35 35),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3101,Z7159,Z3101,Z3101⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1000 116),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u34 Z2145 34),(R Z6371 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3175,Z7223,Z3175,Z3175⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4768 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1297,(R Z5455 u102 102),Z1297,Z1297⟩,⟨Z2366,(R Z6719 u4 4),Z2366,Z2366⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R (R Z7532 u35 35) u40 40) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R Z5791 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2632 113),(R (R Z6855 u4 4) u35 35),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7842,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z739 15),(R Z5103 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1815 u100 100),Z6098,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2947 113),(R Z7044 u35 35),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4420 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R Z5350 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6426,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3212,(R Z7263 u35 35),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4798 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,(R Z5525 u90 90),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6748 u4 4),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,Z7577,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z621 15),(R Z4984 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5852,Z1503,Z1503⟩,⟨(R u49 Z2719 49),Z6900,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩,⟨⟨(R u15 Z763 15),(R Z5164 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1931 34),(R Z6143 u40 40),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2994,(R Z7094 u88 88),Z2994,Z2994⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4596 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1187,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1187,Z1187⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6506 u40 40),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3228,Z7352,Z3228,Z3228⟩⟩,⟨⟨Z401,(R Z4871 u102 102),Z401,Z401⟩,⟨Z1395,Z5601,Z1395,Z1395⟩,⟨(R u113 Z2527 113),(R Z6777 u4 4),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R Z7659 u35 35),Z3464,Z3464⟩⟩,⟨⟨Z692,(R Z5041 u76 76),Z692,Z692⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5995 u4 4) u35 35),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2778 u22 22),(R Z6955 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5215,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2013,(R Z6206 u40 40),Z2013,Z2013⟩,⟨(R u127 Z3049 127),Z7120,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1248,Z1248⟩,⟨Z2329,Z6623,Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R Z7490 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,(R (R Z4928 u76 76) u102 102),Z455,Z455⟩,⟨Z1414,(R (R Z5722 u102 102) u120 120),Z1414,Z1414⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6818 u4 4),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3546,Z7710,Z3546,Z3546⟩⟩,⟨⟨Z712,(R (R Z5075 u22 22) u86 86),Z712,Z712⟩,⟨Z1644,(R Z6047 u88 88),Z1644,Z1644⟩,⟨(R u127 Z2850 127),(R (R Z7002 u35 35) u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩,⟨⟨Z949,Z5302,Z949,Z949⟩,⟨Z2110,(R Z6294 u88 88),Z2110,Z2110⟩,⟨(R u116 Z3112 116),Z7175,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,(R (R Z5315 u22 22) u86 86),Z965,Z965⟩,⟨Z2122,(R Z6323 u40 40),Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z7202 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z262,(R (R Z4737 u76 76) u90 90),Z262,Z262⟩,⟨(R Z1285 u90 90),(R (R Z5411 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2342 u111 111),(R Z6650 u40 40),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z7503 u35 35) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z475,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z475,Z475⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5735 u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6827 u4 4),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3574,Z7729,Z3574,Z3574⟩⟩,⟨⟨Z718,(R (R Z5081 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1656 u88 88),Z6059,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2882 u40 40) u52 52),Z7014,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1012 116),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z6386 u88 88),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z3196,Z7230,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z309 15),Z4783,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,(R Z5491 u120 120),Z1302,Z1302⟩,⟨(R Z2374 u48 48),(R Z6730 u4 4),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3324,(R (R Z7546 u40 40) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z519 15),(R Z4965 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5801 u102 102),Z1490,Z1490⟩,⟨(R u116 Z2682 116),(R Z6873 u4 4),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3637⟩,⟨⟨(R u79 Z745 79),(R (R Z5112 u90 90) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u33 33),Z6110,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2958 113),Z7057,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4470,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1129,Z1129⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨Z3217,Z7282,Z3217,Z3217⟩⟩,⟨⟨(R Z377 u40 40),(R Z4819 u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1371,(R Z5536 u90 90),Z1371,Z1371⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R (R Z6755 u4 4) u35 35),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3434,Z7610,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),(R Z5005 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R Z5959 u4 4),Z1512,Z1512⟩,⟨(R u113 Z2738 113),Z6909,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3706⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u34 Z1942 34),Z6163,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z3008,Z7105,Z3008,Z3008⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4644,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1192,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1192,Z1192⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6526,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3235 63),(R Z7399 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4903,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5650 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R Z6795 u4 4) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z7669 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z697,(R Z5056 u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6015 u4 4),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6973 u35 35),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3813⟩,⟨⟨Z888,Z5240,Z888,Z888⟩,⟨(R Z2028 u111 111),Z6226,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3061 127),Z7127,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4286 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5320 u22 22) u86 86),Z970,Z970⟩,⟨Z2134,(R Z6354 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3153 127),(R (R Z7208 u40 40) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4749 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1290,(R Z5418 u90 90),Z1290,Z1290⟩,⟨(R Z2347 u111 111),Z6698,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3268 63),(R Z7508 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z484,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z484,Z484⟩,⟨(R (R Z1446 u76 76) u90 90),Z5741,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2574 113),(R (R Z6832 u4 4) u40 40),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3591,(R Z7792 u35 35),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5086 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6075 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2912,Z7032,Z2912,Z2912⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1037,Z1037⟩,⟨(R u34 Z2154 34),Z6402,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3200,Z7240,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4788 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1306,(R Z5514 u90 90),Z1306,Z1306⟩,⟨Z2380,(R Z6735 u4 4),Z2380,Z2380⟩,⟨Z3375,(R Z7553 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5809 u102 102),Z1494,Z1494⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6888,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3665⟩,⟨⟨(R u79 Z751 79),Z5137,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z6122,Z1911,Z1911⟩,⟨Z2981,(R Z7073 u35 35),Z2981,Z2981⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z5366 u22 22) u86 86),Z1168,Z1168⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6466 u40 40),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3221,(R Z7309 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z383,(R Z4850 u102 102),Z383,Z383⟩,⟨Z1382,(R (R Z5552 u90 90) u102 102),Z1382,Z1382⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6762 u4 4),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3454,Z7629,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z659 79),(R Z5011 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,(R (R Z5974 u4 4) u88 88),Z1529,Z1529⟩,⟨(R u113 Z2745 113),Z6930,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6178 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3015 u90 90),Z7110,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4668,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1202,(R (R Z5395 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2316,(R (R Z6575 u35 35) u40 40),Z2316,Z2316⟩,⟨(R u63 Z3241 63),Z7423,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4910 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5658,Z1406,Z1406⟩,⟨(R u113 Z2536 113),(R (R Z6804 u4 4) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7677,Z3498,Z3498⟩⟩,⟨⟨Z705,Z5066,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6030,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2811 63),Z6980,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3826⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5263,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u44 Z3087 44),Z7150,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4294 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,(R (R Z5325 u22 22) u86 86),Z981,Z981⟩,⟨(R u44 Z2139 44),(R (R Z6366 u35 35) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3164 127),Z7215,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4754 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1294,(R (R Z5428 u90 90) u120 120),Z1294,Z1294⟩,⟨Z2357,(R Z6713 u4 4),Z2357,Z2357⟩,⟨(R u127 Z3291 127),(R Z7518 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1465,Z5752,Z1465,Z1465⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6848 u4 4) u35 35),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3615,Z7817,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),Z5090,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z6087,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2940 113),Z7040,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4388 u90 90) u102 102),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1063,(R (R Z5344 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2169,Z6418,Z2169,Z2169⟩,⟨Z3209,Z7247,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4794 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5520 u90 90),Z1343,Z1343⟩,⟨(R u112 Z2390 112),(R Z6740 u4 4),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,(R Z7566 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4978 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨Z2700,Z6893,Z2700,Z2700⟩,Z3682⟩,⟨⟨(R u15 Z759 15),(R Z5158 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z6138,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2990,(R (R Z7086 u35 35) u88 88),Z2990,Z2990⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4548,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R (R Z5371 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6498 u35 35),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3225,Z7331,Z3225,Z3225⟩⟩,⟨⟨Z394,Z4854,Z394,Z394⟩,⟨Z1392,(R (R Z5569 u90 90) u120 120),Z1392,Z1392⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6767 u4 4),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3460,(R Z7652 u35 35),Z3460,Z3460⟩⟩,⟨⟨Z688,(R Z5036 u76 76),Z688,Z688⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5983 u4 4),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2767,(R Z6951 u88 88),Z2767,Z2767⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5205 u22 22) u86 86) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2007,(R Z6199 u35 35),Z2007,Z2007⟩,⟨(R u63 Z3025 63),Z7116,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5401 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2326,(R Z6603 u40 40),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7454 u35 35) u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4919 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z5718 u102 102),Z1411,Z1411⟩,⟨(R u113 Z2540 113),(R (R Z6809 u4 4) u35 35),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7697 u35 35),Z3524,Z3524⟩⟩,⟨⟨Z709,Z5072,Z709,Z709⟩,⟨Z1629,Z6042,Z1629,Z1629⟩,⟨(R u127 Z2846 127),Z6988,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨Z935,Z5293,Z935,Z935⟩,⟨(R Z2107 u33 33),Z6270,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u116 Z3106 116),Z7162,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4306 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1004,Z1004⟩,⟨Z2146,(R (R Z6374 u40 40) u88 88),Z2146,Z2146⟩,⟨Z3177,Z7225,Z3177,Z3177⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4773,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1298,Z5457,Z1298,Z1298⟩,⟨Z2367,(R Z6720 u4 4),Z2367,Z2367⟩,⟨(R u127 Z3297 127),(R (R Z7539 u40 40) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4952 u76 76) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R Z5796 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2633 113),(R Z6859 u4 4),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),(R Z5104 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6099,Z1817,Z1817⟩,⟨(R u113 Z2952 113),(R Z7046 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R (R Z5351 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6434,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3213,(R Z7264 u35 35),Z3213,Z3213⟩⟩,⟨⟨Z353,(R Z4799 u90 90),Z353,Z353⟩,⟨Z1364,(R Z5526 u90 90),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6750 u4 4) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,Z7580,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4988 u76 76) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5862,Z1504,Z1504⟩,⟨(R u113 Z2727 113),(R Z6903 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨(R u15 Z764 15),Z5172,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z6146,Z1932,Z1932⟩,⟨Z2997,Z7095,Z2997,Z2997⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4600 u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1188,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1188,Z1188⟩,⟨(R u44 Z2252 44),(R Z6507 u40 40),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3229,(R Z7368 u35 35),Z3229,Z3229⟩⟩,⟨⟨(R Z403 u88 88),Z4883,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1397,(R Z5605 u120 120),Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6782 u4 4),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z7660 u40 40),Z3465,Z3465⟩⟩,⟨⟨Z693,(R Z5045 u76 76),Z693,Z693⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5999 u4 4),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2779 u22 22),(R Z6957 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3763⟩,⟨⟨Z864,(R Z5222 u90 90),Z864,Z864⟩,⟨Z2015,(R Z6207 u40 40),Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z7121 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4724 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5406 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2330,Z6627,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R (R Z7492 u35 35) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,(R Z4930 u76 76),Z459,Z459⟩,⟨Z1425,(R Z5723 u102 102),Z1425,Z1425⟩,⟨(R u49 Z2548 49),(R (R Z6820 u4 4) u35 35),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,Z7711,Z3547,Z3547⟩⟩,⟨⟨Z714,(R (R Z5076 u22 22) u86 86),Z714,Z714⟩,⟨Z1645,Z6050,Z1645,Z1645⟩,⟨(R u127 Z2852 127),(R Z7008 u35 35),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨Z950,(R Z5304 u120 120),Z950,Z950⟩,⟨Z2112,Z6298,Z2112,Z2112⟩,⟨(R u116 Z3115 116),Z7177,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R Z4264 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R (R Z5316 u22 22) u86 86),Z966,Z966⟩,⟨Z2130,Z6335,Z2130,Z2130⟩,⟨(R u63 Z3140 63),(R Z7203 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4738 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1286 u90 90),(R (R (R Z5415 u22 22) u86 86) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2343 u111 111),(R Z6651 u40 40),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7504 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z478,(R (R (R Z4939 u22 22) u76 76) u86 86),Z478,Z478⟩,⟨(R Z1442 u90 90),Z5736,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6828 u4 4),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3575,Z7732,Z3575,Z3575⟩⟩,⟨⟨Z719,(R (R Z5082 u22 22) u86 86),Z719,Z719⟩,⟨(R Z1657 u88 88),(R Z6067 u35 35),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2883 u40 40),Z7015,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1016 116),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z6394 u88 88),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z3197,(R Z7231 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4784 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1303,Z5508,Z1303,Z1303⟩,⟨(R u112 Z2375 112),(R Z6731 u4 4),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R (R Z7548 u40 40) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4966 u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z5802 u102 102),Z1491,Z1491⟩,⟨(R u116 Z2688 116),(R Z6883 u4 4),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3639⟩,⟨⟨(R u79 Z747 79),(R Z5114 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u33 33),(R Z6114 u88 88),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2965,Z7060,Z2965,Z2965⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,(R (R Z5362 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2229,(R Z6458 u35 35),Z2229,Z2229⟩,⟨Z3218,Z7289,Z3218,Z3218⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R Z4823 u90 90) u120 120),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1375,(R (R Z5539 u90 90) u120 120),Z1375,Z1375⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6756 u4 4),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),(R Z5007 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R Z5962 u4 4),Z1513,Z1513⟩,⟨(R u113 Z2739 113),Z6915,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729⟩,⟨⟨(R u79 Z792 79),(R (R Z5195 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1943 34),Z6166,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z3012,Z7106,Z3012,Z3012⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨Z194,Z4648,Z194,Z194⟩,⟨Z1199,(R (R Z5390 u22 22) u86 86),Z1199,Z1199⟩,⟨(R (R u44 Z2265 44) u48 48),Z6530,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u63 Z3237 63),(R Z7400 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4904 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,Z5652,Z1402,Z1402⟩,⟨(R u113 Z2533 113),(R (R (R Z6797 u4 4) u35 35) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7671 u40 40),Z3493,Z3493⟩⟩,⟨⟨Z702,(R (R Z5057 u22 22) u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6023 u4 4),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6974,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3816⟩,⟨⟨(R Z889 u22 22),Z5242,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2029 u111 111),Z6227,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),(R Z7137 u35 35),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4288 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5321 u22 22) u86 86),Z971,Z971⟩,⟨Z2135,(R Z6355 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z7211 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z275,(R Z4750 u76 76),Z275,Z275⟩,⟨Z1291,(R Z5419 u90 90),Z1291,Z1291⟩,⟨Z2348,Z6699,Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R Z7510 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z485,(R (R (R Z4944 u22 22) u76 76) u86 86),Z485,Z485⟩,⟨Z1447,Z5742,Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R Z6835 u4 4),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3593,(R Z7796 u35 35),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5087 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 (R u34 Z1723 34) 36),Z6078,(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u49 Z2920 49),Z7036,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4360 u120 120),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1038,(R (R Z5340 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨Z3201,(R Z7241 u40 40),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R Z5515 u90 90),Z1307,Z1307⟩,⟨Z2384,(R Z6736 u4 4),Z2384,Z2384⟩,⟨Z3378,(R Z7556 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4973 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z5810 u102 102),Z1495,Z1495⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6889,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3666⟩,⟨⟨(R u79 Z752 79),(R Z5139 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),Z6126,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2984,(R Z7082 u88 88),Z2984,Z2984⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R (R Z5367 u22 22) u86 86),Z1171,Z1171⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6467 u40 40),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3222,(R (R Z7313 u40 40) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z386,Z4851,Z386,Z386⟩,⟨Z1388,(R (R Z5554 u90 90) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2510 49),(R Z6763 u4 4),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3455,Z7632,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5022 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,(R (R Z5975 u4 4) u88 88),Z1530,Z1530⟩,⟨Z2750,(R Z6946 u88 88),Z2750,Z2750⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5200 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u35 35) u40 40),Z6182,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R Z3016 u90 90),(R Z7111 u40 40),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1203 u22 22),(R (R Z5397 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2317,(R Z6587 u35 35),Z2317,Z2317⟩,⟨(R u63 Z3244 63),(R Z7425 u35 35),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4912 u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5662,Z1407,Z1407⟩,⟨(R u113 Z2537 113),(R (R Z6805 u4 4) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7683,Z3500,Z3500⟩⟩,⟨⟨Z706,Z5067,Z706,Z706⟩,⟨Z1606,Z6031,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z6983 u35 35),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3827⟩,⟨⟨Z917,(R Z5280 u102 102),Z917,Z917⟩,⟨Z2084,Z6246,Z2084,Z2084⟩,⟨(R Z3093 u52 52),Z7151,(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4296 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z995 u4 4) u52 52),(R (R Z5326 u22 22) u86 86),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R u34 Z2141 34),(R (R Z6367 u35 35) u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3165 127),Z7216,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4757,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1295,(R Z5430 u90 90),Z1295,Z1295⟩,⟨Z2358,(R Z6714 u4 4),Z2358,Z2358⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7520 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,(R Z5789 u102 102),Z1470,Z1470⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R (R Z6849 u4 4) u35 35) u40 40),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3616,(R Z7832 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z734 15),Z5097,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),Z6094,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2943 113),Z7041,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4396 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R (R Z5345 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2172,(R Z6422 u40 40),Z2172,Z2172⟩,⟨Z3210,(R Z7257 u35 35),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,(R Z5521 u90 90),Z1355,Z1355⟩,⟨Z2393,(R Z6746 u4 4),Z2393,Z2393⟩,⟨Z3395,Z7567,Z3395,Z3395⟩⟩,⟨⟨(R Z586 u4 4),(R Z4980 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨(R u49 Z2706 49),Z6897,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨(R u15 Z760 15),(R Z5159 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1929 34),Z6139,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2991,(R (R Z7088 u40 40) u88 88),Z2991,Z2991⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z173,Z4552,Z173,Z173⟩,⟨(R Z1179 u88 88),(R (R Z5372 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2246 44),(R Z6499 u35 35),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3226,Z7332,Z3226,Z3226⟩⟩,⟨⟨Z397,Z4858,Z397,Z397⟩,⟨Z1393,(R Z5571 u90 90),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6768 u4 4),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7653 u35 35) u40 40),Z3462,Z3462⟩⟩,⟨⟨Z689,(R (R Z5039 u76 76) u120 120),Z689,Z689⟩,⟨(R Z1549 u90 90),(R Z5986 u4 4),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2776 u22 22),(R (R Z6952 u40 40) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5206 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,Z6202,Z2009,Z2009⟩,⟨(R u63 Z3037 63),Z7117,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5402 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2327,Z6615,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7460 u35 35),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R Z5719 u102 102),Z1412,Z1412⟩,⟨Z2541,(R Z6816 u4 4),Z2541,Z2541⟩,⟨Z3536,(R Z7705 u40 40),Z3536,Z3536⟩⟩,⟨⟨Z710,(R (R Z5073 u22 22) u86 86),Z710,Z710⟩,⟨Z1630,Z6043,Z1630,Z1630⟩,⟨(R u127 Z2847 127),Z6990,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩,⟨⟨Z940,(R Z5295 u120 120),Z940,Z940⟩,⟨(R Z2108 u33 33),Z6287,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u116 Z3108 116),Z7169,(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4308 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1005 116),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R (R Z6375 u40 40) u88 88),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z3186,Z7226,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z302 15),Z4777,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1299,Z5462,Z1299,Z1299⟩,⟨Z2368,(R Z6723 u4 4),Z2368,Z2368⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7542 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4953 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R Z5797 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2634 113),(R Z6861 u4 4),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R (R Z5106 u90 90) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u113 Z2953 113),Z7051,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z5352 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6435,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3214,Z7270,Z3214,Z3214⟩⟩,⟨⟨Z356,Z4802,Z356,Z356⟩,⟨Z1366,(R Z5531 u90 90),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6751 u4 4),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,Z7584,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R Z4989 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z5872 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2731 113),Z6905,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩,⟨⟨(R u15 Z766 15),(R Z5175 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,Z6154,Z1933,Z1933⟩,⟨Z3002,Z7096,Z3002,Z3002⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4604 u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1189,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1189,Z1189⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6510,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3232 63),Z7375,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4886 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1398,Z5606,Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R (R Z6784 u4 4) u35 35),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z7663,Z3467,Z3467⟩⟩,⟨⟨Z694,(R Z5046 u76 76),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6003 u4 4) u40 40),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6958 u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3765⟩,⟨⟨(R Z885 u22 22),(R Z5224 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2019,Z6210,Z2019,Z2019⟩,⟨(R u127 Z3051 127),Z7122,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R (R Z5407 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2338,(R Z6631 u40 40),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R Z7494 u40 40) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z460,(R Z4932 u76 76),Z460,Z460⟩,⟨Z1427,(R Z5724 u102 102),Z1427,Z1427⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6821 u4 4),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3553,(R Z7716 u40 40),Z3553,Z3553⟩⟩,⟨⟨Z715,(R (R Z5077 u22 22) u86 86),Z715,Z715⟩,⟨(R Z1653 u88 88),Z6054,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2855 u120 120),(R Z7009 u40 40),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3848⟩,⟨⟨Z951,Z5306,Z951,Z951⟩,⟨Z2113,Z6302,Z2113,Z2113⟩,⟨(R Z3120 u108 108),(R Z7181 u40 40),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26174 ok26174)
