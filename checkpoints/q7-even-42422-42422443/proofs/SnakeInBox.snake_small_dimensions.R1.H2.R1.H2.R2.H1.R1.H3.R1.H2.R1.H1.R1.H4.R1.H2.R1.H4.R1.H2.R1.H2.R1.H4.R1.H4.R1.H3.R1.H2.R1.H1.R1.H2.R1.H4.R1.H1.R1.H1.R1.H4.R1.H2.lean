import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s21868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999921649516590) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 9150666016837537234984) (lf 1384489) (lf 1384489)) (node (lf 8120885273) (lf 13556596756) (lf 8120885273) (lf 8120885273)) (lf 2056439)) (node (node (lf 11342520453) (lf 1117024662070427760) (lf 11342520453) (lf 11342520453)) (node (lf 1499289) (lf 1135012667535753280) (lf 1499289) (lf 1499289)) (node (lf 1990851) (lf 15838576690) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 720655664502898824) (lf 7822176175558769311768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 55531042086981) (lf 14965768228) (lf 55531042086981) (lf 55531042086981)) (lf 68727060930605) (lf 3440993)) (node (node (lf 121506572230797) (lf 1116978477548273692) (lf 121506572230797) (lf 121506572230797)) (node (lf 12322920481182758551622) (lf 1062924286098374664) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1876181) (lf 1080971123154092056))) (node (node (node (lf 1204363) (lf 954870335869190202) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 1080969471201902636) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191345281055680184474) (lf 93463857414180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056881)) (node (node (lf 13624270987) (lf 9150341744470226436112) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1135023662652096588) (lf 1531963) (lf 1531963)) (node (lf 1876165) (lf 13288210502) (lf 1876165) (lf 1876165)) (lf 3522875)) (node (node (lf 83418980732527781374738436) (lf 819738700165857304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14430036103) (lf 14966898758) (lf 14430036103) (lf 14430036103)) (lf 7584210991) (lf 3252619)) (node (node (lf 1826977) (lf 9298023790048298139676) (lf 1826977) (lf 1826977)) (node (lf 7583965261) (lf 1062926485121433612) (lf 7583965261) (lf 7583965261)) (lf 16712130793) (lf 107212853313564))) (node (node (node (lf 9463472261) (lf 1116999922857476160) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 1135024762163740716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8389369885) (lf 111056043720740) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 702640716170477700) (lf 7600923328666862616592) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35738221912093) (lf 9298276023513268551766) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642281) (lf 129757942218856) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 14429905047) (lf 1080947480969445400) (lf 14429905047) (lf 14429905047)) (node (lf 99740291179273090748661770) (lf 1004411581708681284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192107241) (lf 756694357259911184)) (node (node (lf 4362346521) (lf 92364077367336) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056162730178) (lf 891789696731414540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315739) (lf 963877533915988008))) (node (node (node (lf 13355901063) (lf 963886879429279828) (lf 13355901063) (lf 13355901063)) (node (lf 63225878470707) (lf 9150449853951027707962) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 1062940778772955174) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 11745222795) (lf 9150539902853831098384) (lf 11745222795) (lf 11745222795)) (node (lf 1581121) (lf 122604942393356) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 909834882237677636) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 14698127515) (lf 9150666008041444212760) (lf 14698127515) (lf 14698127515)) (node (lf 59929625469003) (lf 747672307484622856) (lf 59929625469003) (lf 59929625469003)) (lf 16846315731) (lf 878294296514854936)) (node (node (lf 1368227) (lf 981877083783921704) (lf 1368227) (lf 1368227)) (node (lf 120960574963908) (lf 1062926485121794060) (lf 120960574963908) (lf 120960574963908)) (lf 16980599021) (lf 117660831105068)))) (node (node (node (node (lf 155655) (lf 100066497495094) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 1116992771199516716) (lf 57727112224777) (lf 57727112224777)) (node (lf 991257) (lf 15570108436) (lf 991257) (lf 991257)) (lf 2023663)) (node (node (lf 6198790635083801870468) (lf 9150269686876188377104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16711688375) (lf 9298113881832055013440) (lf 16711688375) (lf 16711688375)) (node (lf 1876069) (lf 655420) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 87970662170760) (lf 9297915701458217795608) (lf 87970662170760) (lf 87970662170760)) (node (lf 97926681115943859833552900) (lf 14965932068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110016382146554406048989228) (lf 3539297)) (node (node (lf 120957017759898) (lf 7084387479601361141788) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813078204559) (lf 1062924286098538504) (lf 113813078204559) (lf 113813078204559)) (lf 8121147447) (lf 1134996726496591896))) (node (node (node (lf 7158066364012550996100) (lf 1116999922454822970) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 116553870311468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1810525) (lf 13288128548) (lf 1810525) (lf 1810525)) (lf 17249050865)) (node (node (lf 7453250302387237781643) (lf 927820693310373904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665754) (lf 1117012562409111628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 13556645962) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 10182981046451145187332) (lf 8855274908481676066840) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15637995657) (lf 14966997074) (lf 15637995657) (lf 15637995657)) (lf 16175194319) (lf 3219847)) (node (node (lf 1826971) (lf 981870486714155036) (lf 1826971) (lf 1826971)) (node (lf 12396716465226540220432) (lf 8707610877302113878028) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2040041) (lf 963877533110681628))) (node (node (node (lf 1006706695) (lf 117660831105100) (lf 1006706695) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 1117024657037197356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 139103053766813) (lf 129749620490276) (lf 139103053766813) (lf 139103053766813)) (lf 3293449)) (node (node (lf 85771571798148) (lf 927820693310636048) (lf 85771571798148) (lf 85771571798148)) (node (lf 11658630518499585654812) (lf 12818907144) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 132506789404841) (lf 909834881834975292) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 10330320810210796666888) (lf 7896134288639582126104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1053962173398212802) (lf 1004423676739420234) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507124990184) (lf 878307490117713936)) (node (node (lf 532513) (lf 1134999473395957800) (lf 532513) (lf 532513)) (node (lf 5704933445) (lf 7305793435686459179020) (lf 5704933445) (lf 5704933445)) (lf 16846119099) (lf 1134999476013858856))) (node (node (node (lf 13745036271623) (lf 1117009266760155220) (lf 13745036271623) (lf 13745036271623)) (node (lf 1499191) (lf 1116994970222952506) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 111062083518506) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 13892968591) (lf 6198808653873847435288) (lf 13892968591) (lf 13892968591)) (node (lf 1441222253865320480) (lf 1062954524816015372) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040960235) (lf 1062957271447371844) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 14698111115) (lf 7084306414808068325404) (lf 14698111115) (lf 14698111115)) (node (lf 59928820162629) (lf 1062924286098178056) (lf 59928820162629) (lf 59928820162629)) (lf 16980533461) (lf 878297595049787416)) (node (node (lf 10773348923200854310916) (lf 8855364989270316662824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 135804116164807) (lf 294932) (lf 135804116164807) (lf 135804116164807)) (lf 16980484317) (lf 136350381572140)))) (node (node (node (node (lf 1138821) (lf 1080971125167358006) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 954865381221548076) (lf 128104447402121) (lf 128104447402121)) (node (lf 67626206978123) (lf 909834881834975252) (lf 67626206978123) (lf 67626206978123)) (lf 9445859000902036996286)) (node (node (lf 2885902347) (lf 7084252365015470014480) (lf 2885902347) (lf 2885902347)) (node (lf 1581209) (lf 9298276011418640646208) (lf 1581209) (lf 1581209)) (node (lf 7315693637) (lf 15838576700) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 5570207763) (lf 83567984345112) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 14966636582) (lf 1630279) (lf 1630279)) (lf 1135039063399416036) (lf 3309929)) (node (node (lf 270351) (lf 8855274910680699322396) (lf 270351) (lf 270351)) (node (lf 1071978770998018190) (lf 909804095509004300) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880279) (lf 89620667007004))) (node (node (node (lf 2483101701) (lf 927848738507571264) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 138546787221548) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241869853) (lf 14764703780) (lf 6241869853) (lf 6241869853)) (lf 17248952513)) (node (node (lf 42333143965709) (lf 1116971880478507024) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705688218) (lf 8855392031758801862734) (lf 137451705688218) (lf 137451705688218)) (node (lf 15638257831) (lf 14093533264) (lf 15638257831) (lf 15638257831)) (lf 3506497)) (node (node (lf 5838921751) (lf 7822284261949826400280) (lf 5838921751) (lf 5838921751)) (node (lf 127556637982856) (lf 15571083368) (lf 127556637982856) (lf 127556637982856)) (lf 16040911055) (lf 3539325)) (node (node (lf 1564815) (lf 7896134290838605381660) (lf 1564815) (lf 1564815)) (node (lf 102158438020455122562727954) (lf 9395732492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615707) (lf 1116999920441557020))) (node (node (node (lf 4765048839) (lf 954876383787122766) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 927837185985052718) (lf 96218744414351) (lf 96218744414351)) (node (lf 138553297944732) (lf 107763280150566) (lf 138553297944732) (lf 138553297944732)) (lf 3375377)) (node (node (lf 3154239499) (lf 1116971880478769168) (lf 3154239499) (lf 3154239499)) (node (lf 532543) (lf 122604942032908) (lf 532543) (lf 532543)) (node (lf 16712016101) (lf 945864778902454332) (lf 16712016101) (lf 16712016101)) (lf 3195211)) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 129757338239056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1990771) (lf 1080953530431176720)) (node (node (lf 10805780625) (lf 9150422822457658785832) (lf 10805780625) (lf 10805780625)) (node (lf 6241820741) (lf 8117450174931155845132) (lf 6241820741) (lf 6241820741)) (lf 70926889492541) (lf 105564055535660))) (node (node (node (lf 9740061028098481635332) (lf 1080981569252753494) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437512784544503578646) (lf 9150548933142830039098) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876131) (lf 127554758180906) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 10035172900632860393480) (lf 702645109854011416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 1826836) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 990900775847329862) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 33537319477269) (lf 9297915703657241051164) (lf 33537319477269) (lf 33537319477269)) (node (lf 59928820162573) (lf 9127297032) (lf 59928820162573) (lf 59928820162573)) (lf 16980582613) (lf 878307490654584856)) (node (node (lf 56628540203047) (lf 8855392010868080934952) (lf 56628540203047) (lf 56628540203047)) (node (lf 1108007568553951382) (lf 115454224138260) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1007727) (lf 837765199141748782)))) (node (node (node (node (lf 1138823) (lf 864793393975787578) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 105558217064492) (lf 32438747504683) (lf 32438747504683)) (node (lf 12765696388745191309338) (lf 1062964968028782612) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056893)) (node (node (lf 10403029131) (lf 756683907336044560) (lf 10403029131) (lf 10403029131)) (node (lf 2039961) (lf 963886874261880908) (lf 2039961) (lf 2039961)) (node (lf 1908965) (lf 115461874925636) (lf 1908965) (lf 1908965)) (lf 3506487)) (node (node (lf 14161240211) (lf 1080947480969183256) (lf 14161240211) (lf 14161240211)) (node (lf 14430101703) (lf 1564722) (lf 14430101703) (lf 14430101703)) (lf 138554371817700) (lf 3457393)) (node (node (lf 1319067) (lf 7600923335263932383260) (lf 1319067) (lf 1319067)) (node (lf 44535523155985) (lf 882782497342259212) (lf 44535523155985) (lf 44535523155985)) (lf 16577650871) (lf 837759151358033948))) (node (node (node (lf 4630618117) (lf 981891934036115520) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 1080980466318344236) (lf 33538124849165) (lf 33538124849165)) (node (lf 8389369941) (lf 111055640952868) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 81000834017453136196747268) (lf 819734302119346192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 68723839311931) (lf 9150666037728258162766) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 120960372670546) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 12282159251) (lf 927825091357147160) (lf 12282159251) (lf 12282159251)) (node (lf 1663051) (lf 122609640030258) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3539327)) (node (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 133605361361107) (lf 120955675049996) (lf 133605361361107) (lf 133605361361107)) (lf 16980599027) (lf 107213658357800))) (node (node (node (lf 13355786375) (lf 1080977173353726030) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 864793388137316410) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827023) (lf 127554489745446) (lf 1827023) (lf 1827023)) (lf 3178773)) (node (node (lf 9731956875) (lf 8855364976076177129488) (lf 9731956875) (lf 9731956875)) (node (lf 1581247) (lf 105012756103180) (lf 1581247) (lf 1581247)) (node (lf 16175145129) (lf 1062970465587003452) (lf 16175145129) (lf 16175145129)) (lf 3359055)) (node (node (lf 85232590957988797898440714) (lf 9298122867041077215256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (lf 2023667) (lf 878287699444989976)) (node (node (lf 303139) (lf 9298023796645367906344) (lf 303139) (lf 303139)) (node (lf 121510330785989) (lf 909804095912099852) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227422780) (lf 113260637044780))) (node (node (node (lf 10268778631) (lf 1135024766928781398) (lf 10268778631) (lf 10268778631)) (node (lf 16577388695) (lf 954868679756578880) (lf 16577388695) (lf 16577388695)) (node (lf 1892515) (lf 13153894450) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 10035389081661512728584) (lf 9297861658262689251352) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1630403) (lf 122606955348004) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 990907372917112912) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 51131384569869) (lf 954848888547016732) (lf 51131384569869) (lf 51131384569869)) (node (lf 59929625468941) (lf 9127460872) (lf 59929625468941) (lf 59929625468941)) (lf 2040021) (lf 954870333587488792)) (node (node (lf 8486322024707362447522) (lf 9150548923247225389096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8120885333) (lf 1062942977795899412) (lf 8120885333) (lf 8120885333)) (lf 2105591) (lf 927837191689322542))))) (node (node (node (node (node (lf 90117) (lf 1135002774548742190) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 9298239969427482083368) (lf 22542605918217) (lf 22542605918217)) (node (lf 991317) (lf 655380) (lf 991317) (lf 991317)) (lf 2056431)) (node (node (lf 10268844169) (lf 1135043458626453624) (lf 10268844169) (lf 10268844169)) (node (lf 2039991) (lf 8855365002464456196160) (lf 2039991) (lf 2039991)) (node (lf 1990819) (lf 13153894460) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 720655664502898824) (lf 7895963151853741735960) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11953868503918561476612) (lf 122608700391460) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 62129722466349) (lf 3473761)) (node (node (lf 121506840682637) (lf 1134992876326191132) (lf 121506840682637) (lf 121506840682637)) (node (lf 12322785372643846045710) (lf 7453367386077380771848) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1135043461781422292) (lf 1116976278524944408))) (node (node (node (lf 1335435) (lf 963877535123947578) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 1116998268757737516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675162) (lf 409636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 11476885643) (lf 9297915697060171284496) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487979) (lf 981902372551442508) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 120959567364166) (lf 1892455) (lf 1892455)) (lf 3178813)) (node (node (lf 10182981046451145187346) (lf 7084387477402337886232) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8486466157489704943750) (lf 14966931530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 3424633)) (node (node (lf 1269911) (lf 927827290380402716) (lf 1269911) (lf 1269911)) (node (lf 5436448785) (lf 6272640659568023879692) (lf 5436448785) (lf 5436448785)) (lf 2040055) (lf 927831143905607708))) (node (node (node (lf 13221568645) (lf 1135012670153392192) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1080983764853276716) (lf 1433647) (lf 1433647)) (node (lf 68725718491165) (lf 990902974870536228) (lf 68725718491165) (lf 68725718491165)) (lf 3383707)) (node (node (lf 79174300680324) (lf 7896071233846752313360) (lf 79174300680324) (lf 79174300680324)) (node (lf 68723839311917) (lf 122604673466376) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282160193960349040680) (lf 115454224334898) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439)) (node (node (lf 7896026202252887867526) (lf 1116976278525280280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99740291233316286277107722) (lf 1004418178778546244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 141303419347177) (lf 89619861700624)) (node (node (lf 270361) (lf 954855485616783400) (lf 270361) (lf 270361)) (node (lf 8929188018558074372242) (lf 909804095509331980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846315707) (lf 1080971124227833896))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 9298023806540972556346) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942183) (lf 11408998442) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 13892706443) (lf 8855401004873196158992) (lf 13892706443) (lf 13892706443)) (node (lf 1441222253865320508) (lf 945860934504169484) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7315742763) (lf 7748542345840383574084) (lf 7315742763) (lf 7315742763)) (lf 3211601)) (node (node (lf 12550627475) (lf 9298239960631389061144) (lf 12550627475) (lf 12550627475)) (node (lf 51132458688525) (lf 9127100424) (lf 51132458688525) (lf 51132458688525)) (lf 16980582643) (lf 89620398571544)) (node (node (lf 1400995) (lf 1080956277062467624) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 8707809035685718540300) (lf 1761367) (lf 1761367)) (lf 16980599005) (lf 119857706909740)))) (node (node (node (node (lf 155659) (lf 927841589735833654) (lf 155659) (lf 155659)) (node (lf 1333122667058085896) (lf 864793387331960876) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1549304248285167640) (lf 15838576660) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 2023615)) (node (node (lf 1138699) (lf 6198808649475800924176) (lf 1138699) (lf 1138699)) (node (lf 12282306713) (lf 8043744292016778559552) (lf 12282306713) (lf 12282306713)) (node (lf 7315726437) (lf 14093533244) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 87970662154376) (lf 783709901133545496) (lf 87970662154376) (lf 87970662154376)) (node (lf 15369674949) (lf 122609640030244) (lf 15369674949) (lf 15369674949)) (lf 110016824868412175078228012) (lf 3342691)) (node (node (lf 120956816408716) (lf 837755297698627612) (lf 120956816408716) (lf 120956816408716)) (node (lf 1071978770998051014) (lf 76968230027276) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986667575) (lf 1135014318682636312))) (node (node (node (lf 1089541) (lf 105564055633984) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 117653516156972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241869909) (lf 13556596772) (lf 6241869909) (lf 6241869909)) (lf 17249050817)) (node (node (lf 1155085) (lf 954842291477250064) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 1135026961187029068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 120959835799626) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 1237015) (lf 9150422813661565763608) (lf 1237015) (lf 1237015)) (node (lf 15637979273) (lf 14765514844) (lf 15637979273) (lf 15637979273)) (lf 16175194287) (lf 3375485)) (node (node (lf 1237135) (lf 1080949679992700956) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 93467883945996) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 1080953531236483100))) (node (node (node (lf 1543577607) (lf 136352529055820) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 1135039055815114796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 139103053717661) (lf 93469628776486) (lf 139103053717661) (lf 139103053717661)) (lf 3326217)) (node (node (lf 1171471) (lf 954842291477512208) (lf 1171471) (lf 1171471)) (node (lf 11658900736126696767532) (lf 14966390792) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257833) (lf 945863679390810172) (lf 15638257833) (lf 15638257833)) (lf 3293511)) (node (node (lf 10268893321) (lf 8855364980474223640600) (lf 10268893321) (lf 10268893321)) (node (lf 981897982089117834) (lf 1062972121162809418) (lf 981897982089117834) (lf 981897982089117834)) (lf 140753663541484) (lf 927831143100301328)) (node (node (lf 10805813401) (lf 7084387486198430908456) (lf 10805813401) (lf 10805813401)) (node (lf 5704933397) (lf 7453367388276404027404) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074) (lf 95668450738220))) (node (node (node (lf 22541666230281) (lf 1117009268907638868) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 1135009369000869946) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 11409162282) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 7600842263877932630150) (lf 702645107706527768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 140750441922720) (lf 1062972117002059788) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846266603) (lf 8707809066472044118084) (lf 16846266603) (lf 16846266603)) (lf 3277139)) (node (node (lf 14698373275) (lf 756690504405811228) (lf 14698373275) (lf 14698373275)) (node (lf 44535388872717) (lf 6272640657369000624136) (lf 44535388872717) (lf 44535388872717)) (lf 2072819) (lf 878301993096364056)) (node (node (lf 1368103) (lf 9150512894450206359592) (lf 1368103) (lf 1368103)) (node (lf 135804116066455) (lf 107756703219732) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606910172) (lf 136352529055788)))) (node (node (node (node (lf 1204357) (lf 1116999922186387510) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 1080966172666970156) (lf 15637749897) (lf 15637749897)) (node (lf 51133398212635) (lf 945863679390810132) (lf 51133398212635) (lf 51133398212635)) (lf 2105473)) (node (node (lf 5033517067) (lf 702640711807500304) (lf 5033517067) (lf 5033517067)) (node (lf 2040001) (lf 963883575726948428) (lf 2040001) (lf 2040001)) (node (lf 7315693605) (lf 108864805060676) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 3422773267) (lf 927825091356885016) (lf 3422773267) (lf 3422773267)) (node (lf 12027736550504854511682) (lf 1004410480183771174) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1135039063399416036) (lf 3244397)) (node (node (lf 221199) (lf 9150422815860589019164) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1062926485121302540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880247) (lf 783715955829489692))) (node (node (node (lf 4630585349) (lf 954870336271843392) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1080977167783411756) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398229021) (lf 15570108452) (lf 51133398229021) (lf 51133398229021)) (lf 1157563659344281792)) (node (node (lf 42334217707533) (lf 1134986279256424464) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004372998013082) (lf 9150539936938691559502) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911047) (lf 14764703824) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 10268893331) (lf 7896071238244798824472) (lf 10268893331) (lf 10268893331)) (node (lf 127556637982856) (lf 15839256684) (lf 127556637982856) (lf 127556637982856)) (lf 16040911023) (lf 3359103)) (node (node (lf 1826959) (lf 8855364982673246896156) (lf 1826959) (lf 1826959)) (node (lf 120410953392339) (lf 107761535320076) (lf 120410953392339) (lf 120410953392339)) (lf 8389615675) (lf 1134996726765027356))) (node (node (node (lf 9597689991) (lf 963883583041880142) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1080959575597350958) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553297895580) (lf 111061815083046) (lf 138553297895580) (lf 138553297895580)) (lf 3457297)) (node (node (lf 5301723147) (lf 1134986279256686608) (lf 5301723147) (lf 5301723147)) (node (lf 516155) (lf 860280996711710732) (lf 516155) (lf 516155)) (node (lf 15638241449) (lf 945866977925742652) (lf 15638241449) (lf 15638241449)) (lf 3375437)) (node (node (lf 3959660571) (lf 9150539907251877609496) (lf 3959660571) (lf 3959660571)) (node (lf 44535388921925) (lf 1004423677276291154) (lf 44535388921925) (lf 44535388921925)) (lf 7986896947) (lf 1116999919636250640)) (node (node (lf 12953329817) (lf 864783492532666408) (lf 12953329817) (lf 12953329817)) (node (lf 6241820693) (lf 8707745985290935238668) (lf 6241820693) (lf 6241820693)) (lf 68726792364093) (lf 107215269134380))) (node (node (node (lf 9740061028098951421958) (lf 1080981571400237142) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11437512784544503480342) (lf 9150566947541339553850) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 82209907356971112272592904) (lf 8043483061248158040088) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 614467) (lf 14965768212) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1062960569982255178) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 33537050976269) (lf 864776894657429532) (lf 33537050976269) (lf 33537050976269)) (node (lf 59929625468997) (lf 107761266884616) (lf 59929625468997) (lf 59929625468997)) (lf 2072825) (lf 89620398833688)) (node (node (lf 100617059377319) (lf 9150539916047970631720) (lf 100617059377319) (lf 100617059377319)) (node (lf 1108007568553853078) (lf 129749620129812) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974959) (lf 864786796906020910)))) (node (node (node (node (lf 1204359) (lf 878307492936286266) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 927847081589604396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 121510733439179) (lf 765703198936973348) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521)) (node (node (lf 11476770955) (lf 7600815242275805528080) (lf 11476770955) (lf 11476770955)) (node (lf 16711688361) (lf 981901273039798348) (lf 16711688361) (lf 16711688361)) (node (lf 15638241477) (lf 120959433146436) (lf 15638241477) (lf 15638241477)) (lf 3522871)) (node (node (lf 115459056910483) (lf 1116976278525018136) (lf 115459056910483) (lf 115459056910483)) (node (lf 15503843527) (lf 1564732) (lf 15503843527) (lf 15503843527)) (lf 138554573168868) (lf 3482023)) (node (node (lf 1319063) (lf 7822284264148849655836) (lf 1319063) (lf 1319063)) (node (lf 7583965263) (lf 891789696731217932) (lf 7583965263) (lf 7583965263)) (lf 9150697582724241866934) (lf 864780749122306076))) (node (node (node (lf 2483200005) (lf 1080969474624847936) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 1117009263874179116) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820701) (lf 129749620326436) (lf 6241820701) (lf 6241820701)) (lf 3260675)) (node (node (lf 86321394720907) (lf 7084387473004291375120) (lf 86321394720907) (lf 86321394720907)) (node (lf 33539064438813) (lf 9150548947436481200212) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 129756465823826) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 14429642899) (lf 954846689524023320) (lf 14429642899) (lf 14429642899)) (node (lf 50033081294923) (lf 122608700391484) (lf 50033081294923) (lf 50033081294923)) (lf 62129722695761) (lf 10939293740)) (node (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 120410819158163) (lf 127552744914956) (lf 120410819158163) (lf 120410819158163)) (lf 16980599019) (lf 878301994170105896))) (node (node (node (lf 11208351879) (lf 1117005970372755534) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 7600923351756606799930) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761937) (lf 129753513033766) (lf 761937) (lf 761937)) (lf 3195157)) (node (node (lf 9731956871) (lf 9150512881256066826256) (lf 9731956871) (lf 9731956871)) (node (lf 1564859) (lf 105012756185100) (lf 1564859) (lf 1564859)) (node (lf 16712016041) (lf 1062977062656868412) (lf 16712016041) (lf 16712016041)) (lf 3408207)) (node (node (lf 10537361555) (lf 8855419023669752184856) (lf 10537361555) (lf 10537361555)) (node (lf 51132458688581) (lf 7453115184498247565320) (lf 51132458688581) (lf 51132458688581)) (lf 2056435) (lf 756688302966595608)) (node (node (lf 319523) (lf 927833887450169384) (lf 319523) (lf 319523)) (node (lf 14832804051) (lf 7748542315054057996300) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672121417788) (lf 113262784528428))) (node (node (node (lf 11342520455) (lf 1080983768276009050) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974220062870) (lf 963875879145537600) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 655410) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 10035389081661512712200) (lf 756688303235072024) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1663171) (lf 1564708) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 963856087935975452) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 100344827939109294114947084) (lf 120955406614536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980418773) (lf 963859940656201752)) (node (node (lf 8486285992611741450374) (lf 9298122875837170237480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167513) (lf 409620) (lf 5839167513) (lf 5839167513)) (lf 2105583) (lf 954870335063883822))))) (node (node (node (node (node (lf 155653) (lf 837769597188259894) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 9298275998224501112872) (lf 57727112241189) (lf 57727112241189)) (node (lf 696345) (lf 14093533204) (lf 696345) (lf 696345)) (lf 2056415)) (node (node (lf 11342585993) (lf 684626313297985552) (lf 11342585993) (lf 11342585993)) (node (lf 12953510057) (lf 9298086860234290741312) (lf 12953510057) (lf 12953510057)) (node (lf 1597603) (lf 13288128572) (lf 1597603) (lf 1597603)) (lf 3260715)) (node (node (lf 79724123619464) (lf 8855193843688383250456) (lf 79724123619464) (lf 79724123619464)) (node (lf 11953940561512599404548) (lf 122608834625572) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 68726792233005) (lf 3490145)) (node (node (lf 87971467575436) (lf 783712102170083356) (lf 87971467575436) (lf 87971467575436)) (node (lf 12322920481182758551566) (lf 8707745983091911983112) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023543) (lf 1116982327987077144))) (node (node (node (lf 1597579) (lf 981886984287633466) (lf 1597579) (lf 1597579)) (node (lf 1053944579064422562) (lf 1135012667535654956) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029609626) (lf 491556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056833)) (node (node (lf 13624369291) (lf 837748699420786704) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 1080981565829988428) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 127556637229126) (lf 7047274567) (lf 7047274567)) (lf 3277117)) (node (node (lf 10182981044251920580612) (lf 837753098675372056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15637995717) (lf 655423) (lf 15637995717) (lf 15637995717)) (lf 16175194347) (lf 3449251)) (node (node (lf 1269903) (lf 954848888547278876) (lf 1269903) (lf 1269903)) (node (lf 62127843418129) (lf 91268860657676) (lf 62127843418129) (lf 62127843418129)) (lf 17249018089) (lf 927848736091652124))) (node (node (node (lf 13221601413) (lf 1135014321366990912) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 1117012562409111596) (lf 25841409253391) (lf 25841409253391)) (node (lf 139103053766869) (lf 1062960569982205988) (lf 139103053766869) (lf 139103053766869)) (lf 3178761)) (node (node (lf 85771571798154) (lf 9150449830861283524624) (lf 85771571798154) (lf 85771571798154)) (node (lf 68723839311901) (lf 122604673597448) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004648) (lf 945863679390810162) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591)) (node (node (lf 1253401) (lf 1134990677303197720) (lf 1253401) (lf 1253401)) (node (lf 129206509461643) (lf 1004413780866187334) (lf 129206509461643) (lf 129206509461643)) (lf 1153054011731837160) (lf 837759150552727568)) (node (node (lf 4362346513) (lf 1080956277062205480) (lf 4362346513) (lf 4362346513)) (node (lf 8929206032956583854226) (lf 945832893065166860) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846250203) (lf 1116985077504344104))) (node (node (node (lf 7305658333200028598407) (lf 981901280086278228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920813158002606098) (lf 954865381221695546) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942187) (lf 107763548586026) (lf 942187) (lf 942187)) (lf 3277083)) (node (node (lf 11745222791) (lf 9150548910053085855760) (lf 11745222791) (lf 11745222791)) (node (lf 11806492703664705601568) (lf 990896930777956364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 8117477227315245695044) (lf 8255266891) (lf 8255266891)) (lf 3244369)) (node (node (lf 14698111123) (lf 9298275989428408090648) (lf 14698111123) (lf 14698111123)) (node (lf 59928551710733) (lf 74770817515528) (lf 59928551710733) (lf 59928551710733)) (lf 16712098005) (lf 107212584615960)) (node (node (lf 10773096719422698307588) (lf 1116985074618302504) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839151175) (lf 8707854071681992327180) (lf 5839151175) (lf 5839151175)) (lf 17249050861) (lf 131952334995500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848737836482614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 102259682132012) (lf 11342766217) (lf 11342766217)) (node (lf 1794139) (lf 108856349261844) (lf 1794139) (lf 1794139)) (lf 1958111)) (node (node (lf 2885787659) (lf 702640709660016656) (lf 2885787659) (lf 2885787659)) (node (lf 16711606425) (lf 9298122889031309770816) (lf 16711606425) (lf 16711606425)) (node (lf 7047258181) (lf 14764703804) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 1204243) (lf 819738698689380376) (lf 1204243) (lf 1204243)) (node (lf 14295801989) (lf 129757338239012) (lf 14295801989) (lf 14295801989)) (lf 139104396091627) (lf 3178857)) (node (node (lf 120957017759884) (lf 7600896313666168111132) (lf 120957017759884) (lf 120957017759884)) (node (lf 999912930287337614) (lf 9395404812) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130775) (lf 756694358065217564))) (node (node (node (lf 872488965) (lf 107215269232704) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 131948912148524) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241869901) (lf 655396) (lf 6241869901) (lf 6241869901)) (lf 17249018097)) (node (node (lf 15944059559947) (lf 963849490866208784) (lf 15944059559947) (lf 15944059559947)) (node (lf 104466155389082) (lf 1117024657037197388) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577798375) (lf 127556905664586) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 3691192343) (lf 9297996766251510611992) (lf 3691192343) (lf 3691192343)) (node (lf 15570878660) (lf 14967079004) (lf 15570878660) (lf 15570878660)) (lf 16040943823) (lf 3391869)) (node (node (lf 1564823) (lf 1116978477548535836) (lf 1564823) (lf 1564823)) (node (lf 102157552558725185994768402) (lf 7305676342096147333132) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389615731) (lf 1080971123422527516))) (node (node (node (lf 2617319431) (lf 138549404860492) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 1135043453861691436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138553297944788) (lf 11140481062) (lf 138553297944788) (lf 138553297944788)) (lf 3522827)) (node (node (lf 3154255887) (lf 963849490866470928) (lf 3154255887) (lf 3154255887)) (node (lf 11658900734477227884572) (lf 1004410478170505224) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16175145189) (lf 1062957271447273532) (lf 16175145189) (lf 16175145189)) (lf 3342663)) (node (node (lf 10805780617) (lf 9150512885654113337368) (lf 10805780617) (lf 10805780617)) (node (lf 1053955576127045770) (lf 122609640030288) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140753663541480) (lf 954870333050617872)) (node (node (lf 10805813393) (lf 837761894768394280) (lf 10805813393) (lf 10805813393)) (node (lf 51132995624981) (lf 882782498147827724) (lf 51132995624981) (lf 51132995624981)) (lf 2072701) (lf 100066497314860))) (node (node (node (lf 9739988966106397196292) (lf 1135023667417153620) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424633258023) (lf 9298086856935755857978) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 115460130095146) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 1187857) (lf 6862891440528599253016) (lf 1187857) (lf 1187857)) (node (lf 1597507) (lf 14965571604) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 8707854102468317904964) (lf 15906726091) (lf 15906726091)) (lf 3342675)) (node (node (lf 8043618171440365453450) (lf 7822176177757792567324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625501773) (lf 91268592222216) (lf 59929625501773) (lf 59929625501773)) (lf 1990869) (lf 837759151089598488)) (node (node (lf 30239724216359) (lf 9298086847040151207976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1108007568553951430) (lf 108856349065236) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056891) (lf 138549404860460)))) (node (node (node (node (lf 1335429) (lf 1135007172595253302) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 1116994970222805036) (lf 127554691580040) (lf 127554691580040)) (node (lf 12765561280206010400794) (lf 1062957271447273492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8658067577)) (node (node (lf 80396297311661228071944203) (lf 9297861653864642740240) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1384601) (lf 1080977167783411788) (lf 1384601) (lf 1384601)) (node (lf 6778560549) (lf 111063828348996) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 5570453523) (lf 954846689523761176) (lf 5570453523) (lf 5570453523)) (node (lf 12027736546106338197510) (lf 12819185706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131957302051044) (lf 3285391)) (node (node (lf 188431) (lf 9297996768450533867548) (lf 188431) (lf 188431)) (node (lf 5436465229) (lf 747674506507878412) (lf 5436465229) (lf 5436465229)) (lf 16577781975) (lf 819744752848519196))) (node (node (node (lf 1409392645) (lf 963875884313002048) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 1117005965339246636) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605853) (lf 15838576676) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 42334217805837) (lf 783705505100316688) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738222026797) (lf 8855401038958056620110) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911015) (lf 15570108496) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 10268893319) (lf 9150449835259330035736) (lf 10268893319) (lf 10268893319)) (node (lf 15570878600) (lf 122608834625586) (lf 15570878600) (lf 15570878600)) (lf 16040714415) (lf 3383707)) (node (node (lf 8191210140627507527822) (lf 8043735265026314502172) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092925651) (lf 111060070252556) (lf 133605092925651) (lf 133605092925651)) (lf 8255332411) (lf 1135014318951071772))) (node (node (node (lf 10134560903) (lf 981897979403911246) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 9298023804341949300790) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 11140726822) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 5301723143) (lf 7822347307946563190800) (lf 5301723143) (lf 5301723143)) (node (lf 516151) (lf 1004396184787566604) (lf 516151) (lf 516151)) (node (lf 16712081641) (lf 1062960569982206012) (lf 16712081641) (lf 16712081641)) (lf 3391821)) (node (node (lf 6107144219) (lf 8855401009271242670104) (lf 6107144219) (lf 6107144219)) (node (lf 51132727140427) (lf 630578717038575624) (lf 51132727140427) (lf 51132727140427)) (lf 8255332403) (lf 1134996725959720976)) (node (node (lf 12953329809) (lf 8855301938875533361192) (lf 12953329809) (lf 12953329809)) (node (lf 5704818709) (lf 7453376395475658784780) (lf 5704818709) (lf 5704818709)) (lf 14020102025499227553884) (lf 10939367468))) (node (node (node (lf 9740061028098951421956) (lf 1117010366271782998) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282290327) (lf 9298276008120105762874) (lf 12282290327) (lf 12282290327)) (node (lf 1990887) (lf 8707809052178392956970) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 10035389073414974177288) (lf 8855139800492854706200) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 680003) (lf 122608700391444) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 8707809069770579001418) (lf 16846250187) (lf 16846250187)) (lf 3473755)) (node (node (lf 51129237020685) (lf 85767007600668) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132458639373) (lf 108860778528776) (lf 51132458639373) (lf 51132458639373)) (lf 16711983317) (lf 107212584878104)) (node (node (lf 100617059360903) (lf 9298113868637915480104) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798001593970114710) (lf 11140382740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093889000144529899582) (lf 878307492130979886)))) (node (node (node (node (lf 1335431) (lf 102265520750650) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 954868679756480556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139083) (lf 11140382756) (lf 138003542139083) (lf 138003542139083)) (lf 1056889)) (node (node (lf 13624254603) (lf 7895963147455695224848) (lf 13624254603) (lf 13624254603)) (node (lf 16711688345) (lf 1080980466318344268) (lf 16711688345) (lf 16711688345)) (node (lf 1941733) (lf 127556503011396) (lf 1941733) (lf 1941733)) (lf 3359035)) (node (node (lf 46731190542357) (lf 1134990677302935576) (lf 46731190542357) (lf 46731190542357)) (node (lf 13893165191) (lf 13154902084) (lf 13893165191) (lf 13893165191)) (lf 1957999) (lf 3506545)) (node (node (lf 1319055) (lf 8855301932278463594524) (lf 1319055) (lf 1319055)) (node (lf 5436465169) (lf 909804095509135372) (lf 5436465169) (lf 5436465169)) (lf 2039929) (lf 878307490923020316))) (node (node (node (lf 4630683653) (lf 1080971125838446656) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1080981565829988396) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389369933) (lf 909834881834975268) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 86321394720901) (lf 9297996761853464100880) (lf 86321394720901) (lf 86321394720901)) (node (lf 68723570860077) (lf 9150666041026793046100) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 127558113624156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 12282159239) (lf 963853888912982040) (lf 12282159239) (lf 12282159239)) (node (lf 50033081278475) (lf 122608834625596) (lf 50033081278475) (lf 50033081278475)) (lf 13577380161132323242064) (lf 878285499884830736)) (node (node (lf 270365) (lf 9298275991627431346204) (lf 270365) (lf 270365)) (node (lf 133605361377491) (lf 129751768203276) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003) (lf 837761900606865448))) (node (node (node (lf 13355835527) (lf 1135020366734786638) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7822284280641524072506) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1585337443753263136) (lf 7453367402570055188518) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3277077)) (node (node (lf 11745239183) (lf 7896161305839299887120) (lf 11745239183) (lf 11745239183)) (node (lf 1564855) (lf 882810539720867852) (lf 1564855) (lf 1564855)) (node (lf 9150666052579048063144) (lf 7453376426261984362564) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359)) (node (node (lf 10537361547) (lf 9150566928849641881624) (lf 10537361547) (lf 10537361547)) (node (lf 59928551710789) (lf 8707493781512778776584) (lf 59928551710789) (lf 59928551710789)) (lf 1990867) (lf 756694357796782104)) (node (node (lf 352291) (lf 954855485617045544) (lf 352291) (lf 352291)) (node (lf 14295916741) (lf 8117477196528920117260) (lf 14295916741) (lf 14295916741)) (lf 14020088513050138345532) (lf 116561319460908))) (node (node (node (lf 9731907717) (lf 1117012567442522202) (lf 9731907717) (lf 9731907717)) (node (lf 1581239) (lf 1080969471202000960) (lf 1581239) (lf 1581239)) (node (lf 1925315) (lf 14093533234) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 79724190736521) (lf 6862945483724127797272) (lf 79724190736521) (lf 79724190736521)) (node (lf 1728707) (lf 1826852) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 981870486713892892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1695823) (lf 127552476479496) (lf 1695823) (lf 1695823)) (lf 2072805) (lf 963877532842246168)) (node (node (lf 8486322021408760414342) (lf 8855419032465845207080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 991319) (lf 491540) (lf 991319) (lf 991319)) (lf 2105567) (lf 981880387217866798))))) (node (node (node (node (node (lf 90119) (lf 864791194952532022) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 1116988373152940076) (lf 57727112241161) (lf 57727112241161)) (node (lf 8120868889) (lf 14764703764) (lf 8120868889) (lf 8120868889)) (lf 2056383)) (node (node (lf 11342651529) (lf 7895891089861657165840) (lf 11342651529) (lf 11342651529)) (node (lf 12953510041) (lf 9150539929242110165056) (lf 12953510041) (lf 12953510041)) (node (lf 8929278100447367282850) (lf 13556596796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789)) (node (node (lf 87970662170764) (lf 9150341748868272947224) (lf 87970662170764) (lf 87970662170764)) (node (lf 11953940565910645915652) (lf 122609103093796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110016824881924623630630956) (lf 3514795)) (node (node (lf 990879889489084556) (lf 819740899189112860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12322920481182758518798) (lf 8707773004689676255240) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8121147479) (lf 1116999920173121560))) (node (node (node (lf 1597587) (lf 1080966176089964602) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 113254932774956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956382669815962) (lf 13153894436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050873)) (node (node (lf 13624500363) (lf 79169937834000) (lf 13624500363) (lf 13624500363)) (node (lf 67623924949035) (lf 1117010363385823308) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 129755660517446) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 7896044216647034552344) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13356277897) (lf 1826896) (lf 13356277897) (lf 13356277897)) (lf 16175194343) (lf 3187075)) (node (node (lf 1564827) (lf 963856087936237596) (lf 1564827) (lf 1564827)) (node (lf 7583965201) (lf 7231871351402665394188) (lf 7583965201) (lf 7583965201)) (lf 2105593) (lf 954870333855924252))) (node (node (node (lf 107761535877253) (lf 116561319460940) (lf 107761535877253) (lf 107761535877253)) (node (lf 61026049810471) (lf 1135026961187029036) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733455517) (lf 120952453726244) (lf 121510733455517) (lf 121510733455517)) (lf 3211529)) (node (node (lf 85771370446980) (lf 9298023783451228373008) (lf 85771370446980) (lf 85771370446980)) (node (lf 68723570745373) (lf 1004393985495842824) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175145191) (lf 891820483057057852) (lf 16175145191) (lf 16175145191)) (lf 3227975)) (node (node (lf 1677893641) (lf 7822347312344609701912) (lf 1677893641) (lf 1677893641)) (node (lf 129207314768011) (lf 122609103142986) (lf 129207314768011) (lf 129207314768011)) (lf 1153054011731837160) (lf 864780748316999696)) (node (node (lf 270353) (lf 1116985074618040360) (lf 270353) (lf 270353)) (node (lf 1744981) (lf 1062926485121630220) (lf 1744981) (lf 1744981)) (lf 16846250171) (lf 1116999921246863400))) (node (node (node (lf 1122313) (lf 1080980471888609364) (lf 1122313) (lf 1122313)) (node (lf 11289920815357025861650) (lf 1080966172667117626) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106994141370981130044981282) (lf 108863060230186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 13892706439) (lf 9150666003643397701648) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705601568) (lf 1044940126306500620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 8707773037675025088580) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 12550627467) (lf 756690502258327580) (lf 12550627467) (lf 12550627467)) (node (lf 51132727140421) (lf 74772159692808) (lf 51132727140421) (lf 51132727140421)) (lf 2040051) (lf 783715955561054232)) (node (node (lf 10773348921001831055364) (lf 1134999473396219944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839151127) (lf 93461307228180) (lf 5839151127) (lf 5839151127)) (lf 17249050845) (lf 131954482479148)))) (node (node (node (node (lf 1106053) (lf 1080963977066709046) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 927843783054671916) (lf 15637749927) (lf 15637749927)) (node (lf 51133398278219) (lf 891820483057057812) (lf 51133398278219) (lf 51133398278219)) (lf 1958079)) (node (node (lf 5033271307) (lf 6862891436130552741904) (lf 5033271307) (lf 5033271307)) (node (lf 1581225) (lf 9150566950839874437184) (lf 1581225) (lf 1581225)) (node (lf 7047258149) (lf 15570108476) (lf 7047258149) (lf 7047258149)) (lf 3227955)) (node (node (lf 3422724115) (lf 864774695634173976) (lf 3422724115) (lf 3422724115)) (node (lf 1026937276495052932) (lf 12819152934) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104396091621) (lf 3211625)) (node (node (lf 270363) (lf 7822257242551085383708) (lf 270363) (lf 270363)) (node (lf 1071978770998050958) (lf 882782497342128140) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130743) (lf 878294296783290396))) (node (node (node (lf 1409359877) (lf 927847087293972544) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 136347495530540) (lf 24741897609229) (lf 24741897609229)) (node (lf 8389369947) (lf 14093533220) (lf 8389369947) (lf 8389369947)) (lf 17249018049)) (node (node (lf 24740957921293) (lf 1080943082922672144) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451705688234) (lf 1135043453861691468) (lf 137451705688234) (lf 137451705688234)) (node (lf 15638257863) (lf 129755928952906) (lf 15638257863) (lf 15638257863)) (lf 3473729)) (node (node (lf 5838675991) (lf 864774696439644184) (lf 5838675991) (lf 5838675991)) (node (lf 13289160840) (lf 15570821224) (lf 13289160840) (lf 13289160840)) (lf 16040943791) (lf 3416479)) (node (node (lf 1826967) (lf 1134992876326453276) (lf 1826967) (lf 1826967)) (node (lf 102158438002440724053245970) (lf 7748398199865981878284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615723) (lf 1116982328255512604))) (node (node (node (lf 4764803079) (lf 138551552344140) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 9298023799943902789678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510666338460) (lf 11140562982) (lf 121510666338460) (lf 121510666338460)) (lf 3326221)) (node (node (lf 5301739535) (lf 1080943082922934288) (lf 5301739535) (lf 5301739535)) (node (lf 1564735) (lf 105012755857420) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 909835981346619452) (lf 132506789388457) (lf 132506789388457)) (lf 3162443)) (node (node (lf 87971199107208) (lf 7896161310237346398232) (lf 87971199107208) (lf 87971199107208)) (node (lf 1053962173196812426) (lf 122610311200848) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 140753663525096) (lf 963877532305375248)) (node (node (lf 12953329821) (lf 8855274917277769089064) (lf 12953329821) (lf 12953329821)) (node (lf 46734814781461) (lf 7748515293456293724172) (lf 46734814781461) (lf 46734814781461)) (lf 68727732019261) (lf 102265520603180))) (node (node (node (lf 9740061023700435124228) (lf 981902379597906006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578662) (lf 9298113878533520130106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876163) (lf 120957688315946) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 44531361882121) (lf 7084252369413516525592) (lf 44531361882121) (lf 44531361882121)) (node (lf 565315) (lf 1564692) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 8707773038774536716358) (lf 15906726059) (lf 15906726059)) (lf 3178841)) (node (node (lf 1286173) (lf 9150341751067296202780) (lf 1286173) (lf 1286173)) (node (lf 51132727140365) (lf 93467615510536) (lf 51132727140365) (lf 51132727140365)) (lf 16980582629) (lf 864780748853870616)) (node (node (lf 30239724199943) (lf 7896161319033439420456) (lf 30239724199943) (lf 30239724199943)) (node (lf 999917328870719638) (lf 5369004052) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056879) (lf 138551552344108)))) (node (node (node (node (lf 1597573) (lf 1135014320695902262) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1135009369000722476) (lf 1400875) (lf 1400875)) (node (lf 12765696388745191374874) (lf 1062960569982205972) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658067569)) (node (node (lf 9597722763) (lf 756683905188560912) (lf 9597722763) (lf 9597722763)) (node (lf 2039977) (lf 1117005965339246668) (lf 2039977) (lf 2039977)) (node (lf 15906709733) (lf 13153992772) (lf 15906709733) (lf 15906709733)) (lf 3473719)) (node (node (lf 14161207443) (lf 963853888912719896) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504384708614) (lf 1062972119015325738) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554573168874) (lf 3375473)) (node (node (lf 10551816850932691550222) (lf 864776895462899740) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 62127843434573) (lf 9395535884) (lf 62127843434573) (lf 62127843434573)) (lf 16577781943) (lf 878301993364799516))) (node (node (node (lf 2483134469) (lf 963877535526600768) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 963886874261880876) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820749) (lf 107756703416356) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 81000833945388945089052676) (lf 7600842263873569800208) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738222026781) (lf 9150548944137946316878) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 15838576720) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 14429659287) (lf 9298023787849274884120) (lf 14429659287) (lf 14429659287)) (node (lf 15570862216) (lf 122609103093810) (lf 15570862216) (lf 15570862216)) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 2214830105) (lf 9298113862040845713436) (lf 2214830105) (lf 2214830105)) (node (lf 118211795902611) (lf 9395896332) (lf 118211795902611) (lf 118211795902611)) (lf 8255135803) (lf 92369915838504))) (node (node (node (lf 11208302727) (lf 1080977171206242382) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 1080963973643862070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827031) (lf 120957419880486) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 5301985295) (lf 7896134284241535614992) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 12818939916) (lf 516143) (lf 516143)) (node (lf 136905372803241) (lf 1062964968028782652) (lf 136905372803241) (lf 136905372803241)) (lf 3457357)) (node (node (lf 6107389979) (lf 9150548914451132366872) (lf 6107389979) (lf 6107389979)) (node (lf 59928820162635) (lf 630578718649188360) (lf 59928820162635) (lf 59928820162635)) (lf 7718199347) (lf 734172511369134104)) (node (node (lf 1335331) (lf 9150449844055423057960) (lf 1335331) (lf 1335331)) (node (lf 51132995510293) (lf 8707754992490189996044) (lf 51132995510293) (lf 51132995510293)) (lf 14020102025499227553852) (lf 13086851116))) (node (node (node (lf 9731907719) (lf 1117010368419266646) (lf 9731907719) (lf 9731907719)) (node (lf 16577388711) (lf 927847081589702720) (lf 16577388711) (lf 16577388711)) (node (lf 1892547) (lf 491570) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 10035389081661512728588) (lf 9150287705672744402968) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1614019) (lf 122606686879780) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 8707854105766852788298) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 51131384569877) (lf 927827290380140572) (lf 51131384569877) (lf 51131384569877)) (node (lf 59928551661581) (lf 111059801817096) (lf 59928551661581) (lf 59928551661581)) (lf 2040037) (lf 927848735823216664)) (node (node (lf 6715398561535624495238) (lf 8855401018067335692328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 712789) (lf 11408850964) (lf 712789) (lf 712789)) (lf 2105595) (lf 95668450983982)))) (node (node (node (node (lf 1597575) (lf 927843788759089210) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 963875879145439276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675210) (lf 11408850980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034753)) (node (node (lf 11476787339) (lf 8855193839290336739344) (lf 11476787339) (lf 11476787339)) (node (lf 1116998272919339160) (lf 1117009263874179148) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 15906676933) (lf 129755526299716) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 10182728842672787832836) (lf 783709903146827800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15503909063) (lf 14966882372) (lf 15503909063) (lf 15503909063)) (lf 7584211023) (lf 3539313)) (node (node (lf 1564833) (lf 9150449837458353291292) (lf 1564833) (lf 1564833)) (node (lf 62127843434513) (lf 945832893064970252) (lf 62127843434513) (lf 62127843434513)) (lf 1693423836756623464) (lf 89620667269148))) (node (node (node (lf 4630814725) (lf 1116998271643877440) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 1117010363385823276) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241755165) (lf 1062957271447273508) (lf 6241755165) (lf 6241755165)) (lf 3326211)) (node (node (lf 702640716170477700) (lf 864770298393133072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 68723570860061) (lf 9150666042126304673878) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 129757136912476) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 14429642887) (lf 981868287690899480) (lf 14429642887) (lf 14429642887)) (node (lf 99739700883462732043010058) (lf 122609640030268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13577380161132323209296) (lf 734172510832263184)) (node (node (lf 2214797329) (lf 864783491727196200) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 882782497342455820) (lf 120410953375891) (lf 120410953375891)) (lf 16980598971) (lf 864783498371137576))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 8855301948771138011194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942181) (lf 8707745999584586399782) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 13892722831) (lf 8855391997673941401616) (lf 13892722831) (lf 13892722831)) (node (lf 1564847) (lf 909832137485139980) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 8707755023276515573828) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 12550643867) (lf 9298140881439586730008) (lf 12550643867) (lf 12550643867)) (node (lf 42336231399437) (lf 74772159561736) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275) (lf 756688304778575896)) (node (node (lf 417827) (lf 963862685006004264) (lf 417827) (lf 417827)) (node (lf 14832804037) (lf 8707773006888699510796) (lf 14832804037) (lf 14832804037)) (lf 14020102025498287898684) (lf 117658683621420))) (node (node (node (lf 10268778629) (lf 1135026963804553306) (lf 10268778629) (lf 10268778629)) (node (lf 1499305) (lf 1116998268757835840) (lf 1499305) (lf 1499305)) (node (lf 1925283) (lf 14764703794) (lf 1925283) (lf 1925283)) (lf 3375401)) (node (node (lf 88520417976457) (lf 756688305382555672) (lf 88520417976457) (lf 88520417976457)) (node (lf 1613893) (lf 14965686308) (lf 1613893) (lf 1613893)) (lf 68727060930637) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 1080949679992438812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535523139655) (lf 129751499767816) (lf 44535523139655) (lf 44535523139655)) (lf 2072789) (lf 981891931351760920)) (node (node (lf 8486322024707295297670) (lf 9298140890235679752232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 712729) (lf 13153894420) (lf 712729) (lf 712729)) (lf 2105535) (lf 1116988376039227438))))))
set_option maxRecDepth 524288 in
private def p21868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a332c7350cc918fe39a863e8dcb1cd437846d98e6a1b6234ec7350d391a4e39a869282b31c540ac46a58e2a1a92371c7210dc919c639486e28c6b1c9c31a466f8e4e1ba22fac7390be919b639b85f48ccb1ccc2fa44678e16119a0cbc66f032d193633881968c7f19b40cb41598cca056204ac64d0129003631f800c8c7718ec00646358c6a0032154c2d305510aae16982aa867f0bcc19f434385e60d0a1d8c2f5076136be17b8dae9b3f0b6c6cf4d1d88aa34726c6c1e11b1933f617b8cfc9aeb115c6ba4d9583c636526c1c2db1b05358e0e38d629a6718946994d6983aa35a26aac2fb1aa91976249865c99c30bec670431785e20c5a69ec4551a79347e16f8d1e9a330b6c68c4d118892344212cc2df04b1097e16f825e872711641c9422383c6088a113c1e3044d08960f18224883f115420f4dab85ee0c3a1a8c2fb06a10d2e17d834a86930bec1a4438d88b20e321c5c45907150e4622c839084f70b7413d43c185fa0f02157c2db055d0ab616d82ac83fb07840fe41f983c207e20ffc1e103fd08a60f1822883ef07840fb43f588ae0fd21f9c45707e50fc622b83f08457078c115432385f20c8a1a6c2fb06990d3e17d834e878b0bf41e243ed88ae0fb21f7c45707dd109e22a842688471154211442188aa1082212c4550849364e17c8daa9b170bf46c54d7b83c635ea242c4851b2537060e78d669a4b115c692454f83c2153a6dfc52b0a991c96084805b03f5198e392866284b707dc0fe84b504b536f65f081fd09620cca072c25701ca03740444d6d9ada0c1a34ac7250d2936ee02d81b49b7314ac2a34db783a204226dac10f1b3136ce0e782ea9b63074c1754daf893e0c3a6d6c50d0a1e121a12ac61104aa06d26d5c06309760c8a6d4c0e501c200a2183c2ef060d35461d08d509b4f301c64681731771369616f80dd1a3d368e0dd82b702a605f26d0c1bd0e1205f4335c6b50cd5367e2df82ae9b3b149c29284868e471c943914d9b896213726ccc2ef007a04946b683069b0f361c4cf8993056a26026cbc935056e24aa6cac2fb09f2121a6c3cd8714460adc50a4d9388ee007c0fe42b185b60ac26c8c017003e02226c7cd891b1b015c0fe4d8b88aa115c1e04d89897212d4308426583be09926c3c2bb058229826c2c23f172d360e2df82b094d329fc4d682b714d134c63148d3087870bf41e146fb8e22192637d86489b03078425881f89aff033412742b385b60aca6bec2db0b7e0aca6bdc4f9014e08a212ec2df04b935e624684c49aef09645f2c5330a5e121a205c3e508150c0e177830297a335dc6bc8bd106ba2f926bccd771af20d6c5e94d7986c235de5ef8bdd06e62f2a6bac13707e133b61b1835f19d935c601c8d709ae706640d1814e9ae3124418446bf8df61afa6b7c5a50249197e37d865e9adb1b04330c6a70cc1172e23984750b952f8625d8be09ad7148416b80cd049935a606e81069acf18ac17542e78c320b440e482c305cd359629085010a790b9630d82e49ac718841d3845c9ac30754175468d85de0da4248830482171c9c3464105821606740824d5f984e080c628427185aa09c26aec033060a01b46adc6470d7135661fb83ff127534ce1688d329aaf00cc1824d55813a0d2a6a9c457027e00a40ad81b49aa30e9c1cd88c88d131cd43444d4f828e2fa41018bf49a9b11740bd8d4b8dfe199e39786669a9316ec2dc84869a1b075406e810899d330b462a820316f103262788536818b031400880c883f707840fd4ce1813a0d325f0c1e11a192f6665b835d19512f365ec8ce9179a33825eccbd906be0d745f04bd999e60ddc5ec4c49840631226a3c4990b5213726a2c5bd089217aa6a1c15508312f361b2835d17993506290853e9a7f14840f6824e871f1164074838e9a7b17041dc84229a77125c27685149a7307246998d3788ba1ac4382c7070e0934d60ea81089a670724174419585aa07b4290824f032a09ca698c5250c21063620783551545062e0c581990319079e24781e6862f12a402883169a5f01bc696c6750c8f1ca43234d2b8a56152a693c1d903cd1af638986768cbb076401b8d268c7b1af431e865d024d34a635d87138e421c4a693c23d03d134962cc814107e1348e09385a58cf21c5432e45a18b4216943084d218a52152a68fc52b04b934762de84229a370bec68d454f8962083c13a805f03f915262a485fb0a9d346e27c80a7069934662e382ae871f14d41c74d1785be096a387c4590a6a0e4a367c459071d1b2e37d86ca8d871c9c36746378c6e1b0a36bc71b0dad1a0639386808d1f1a3c36846eb826e06d2362c63d0dd518e631c870e8d2318f4348468f8c721b1212bc2df04ad1a0e34787210d05345607d86538e06146e38d8652827f04ec09f80288a2f146c2358516827b04f409c80289a27115406f80db00520eec211842109ea0d32099c135026600a2175c2d905d534462de81610845343e2a584970a99343603181fc8e571a7439a872a8c870b4417346418a420e8431080cd038e117437e87030c86190437886530e32106407b83650a79342e5d5823d18e534265cb8c35046e307a470c40508060fdc4ab48dd91c20ff446e4d0792860ffc5534cc986ee3322682c5ff0bee057c1584d03992214ec6474d018bfe17f467fc05b00be06d267ec045061d33ee11a823b183d) (ReplayFast.packedGroup 6 0x28bc2208e6107421bfc36a837b06720e4c51a833b056205ac5224a15942a3a8a760c1d501ba35a404d8ebd1d6602f4175827d0bee3b046864aa9885e2aa2748cd6108123ae47488a490a0a2ab250aca15057e2602751ca150cd626024e8c619138e27444b78a01088214043354d018bee34040fe82b11d453b0624281e300ae3634014847302b60ac41144eb984fa3ae275fc0411a193af612e8ebb8bf60baa75ccd691d6603740ea82eb0bf6097468682d90bfa010424281e30136015c0148e9f17c218bc2fc8d6708120ffc1f68ac09d6f04fc1f94eb583fa003c0634eb3810a3432758c5890b3d3abe096858904e53ab65dd823d1865291e7558a470862260a755c42f088225f2754c5010bbd3a9e0a083f49d4b10bc47c4ea388e608a267bc15b030933965e8870719ca0ddc67b4ea18812341a74fc119022e06d24ddc43d087e10b44dd4e9d87660fb274dce9b087a11044784e9b928a10fc47c4e998a06251274bc5050a02250274ac96112ca246c4958501057a3242749c43d087e10dc4db4e918a0213fc5174e8f801e00640634e8d82be061246dc3a3072a236a745c2db02be06d2723c0e70a52391a744c15f0565171e2fb85c30b8e343c2434ab987420e6c54b48e79d12239c1ce8ab89d130e9c1cd88da9d0f14d407483909d0b08bc57d4e83984a2ec41178c629d030c9c19282149cff026c73c4e7d839a39ee06f8085021139e627782269ba707246e94e7789b2152273acaad072a2ae2739ce7311ce0e844684e7387460e9c5564733888613fc30b81bd0742384c3998dea9c3306e430b80b11c3139c606781b9073a39be7098e6d8ca603da698c621038e34c2735c1310b16065c34c82709cd3010405f4e6787660fc272bc5351cad399612b8e63835609ea730c1bd0742384a72fc5b10bb5397636e87028d3705041f945f58d3617d26f5c6191bd5396e6d4825c9cb30bf417d84209caf03a412e4e55871e35ec6de464d8c9a1b82729c06701f129ce2d985b114e519ae0a985b30cd605fa399c7030be21cca6b8c06b1ae1394609b87369c9f0ecc6924dbd81d236f2726c6390d71181e30385ea9c9701146d74e49834a042218ec31d071934de0e48d3697b32f6464b4e47863a0e420bdc11d02f5391622e86531c29390e37486fe9c83033c07b4e3f9c120c1a698c51f019e34c270cc4ff1c3135863188d609c7b02f46a94e1182a6384271dc15b02ba00a271cc163036938de09b83f29c230afc7084d6783aa359a71ac6e90db535f60af8d7c9c67056c0c44e3186220e1a717c5f90c0217aa716cbb917660d6c5da4e2b8432318a714c5910c21389e19d8e258a460e12711c5c3056138860e78e1f8c620baa10dc5230435131626286390ce9387670e837506c6325270ecc9b06be32aa70dc3b3084618041f84e19819a14846984e17858a0b9270ac0cd01ed384e220861908b9350638186f30a361bf434480cd0a4235041d7820701f138462d982aa9c1f13bc11246eb88ae1baa706c6310a99382e37886aa9b0b18846c28d628a5f095c12e852f0451382633e86c09c0f1a243284e058b6e0cec20c4e03810a0412700c4411a9537fe2e484269a9706f41d380af1ac6352c38181930a3603da6fec427084a0ecc2294dfb874e34da335c5db0cd61cc26fcc0df021137de0ce81ab029d37d60418db69be7015c0fd4df181be0e442a68def865204226f6c619087a14146f5cd8508b937a625881fa9bcf05842124de58326147c1c24de3834a040a6a5c1bd1a9537260e380cf0a3e14f438e86550dbe03e41c3806706220cba34ec5b30e2a148410c87170d121a746e4821a9bc30c641c64ddf86320e4430483f29bbb06f422e4ddb8376376631186429baf19543584dd581ba345a6e9c6250c85352e6b18d4b02fd374606e8dc29a6f189469b86429b9f1bcc29f4dcd813a031a6e5c36917651c7e359871e9b93064c1554dc788ba3716382871c9b8714ac68b4dbd8a6a345a127c523049d363e07c86578cae14fa20bc5b1082d36162ed8d7f8de21bfa6bbcd631ae3194c07c4d65840e30ca68acd1508b935762578d57892e13726a6c3a71a2a358a69cc1970cd934c607b853d0caf195c38f4d138a520e42676c01901111ce629485448e6f0c641f94735819e03e2399c6f30a791cbe29582588d431a84384472d81b2344a12ac2df04a91906216864084b7078412d472983c236f2393c2df1aed1c860f08d8e8e3706f46a6471985de357238ac6171ac91c2e1688d388e0f0d9467646f786ee35c22ddc5bb1a610c3e17d830e8d6b08ec6c243af85ae35fa172c2d105c90d061778d5685d318c42a541e783b2079a131c1df04c507960ec81e4849b0b44174421b85ae09320eec1dd0435087e0ee821e843b077410e431385e20c4a139c2d504e5093e16b824e84930b5c12442f385e60d02137c2d504dd092e16b824a83d307640f4426783be099a171c2d105c50c16177830486130bbc18442f585ea0eba18ac2f106290eb617a83ac8c9b1ad432640958d6a0252359c6b50d651a8635a86a08d371ad434d46578d6a195a0cbc707032d19a638386688dbf1c1c36f46a78e0e1bda32ac7070ca90036353800c8cfb1a9c33e464f8d4e193a325c6a70c951bce38d87188dbb1c6c36e468b8e361a2a378c72f0e591ba639786f28dab1cbc36a46878e5e)) (q (ReplayFast.packedGroup 6 0x104c2088d389af318f418143ad88aa11646aa43138c6e19bc17a83ad08c60cec1894acf88aa17a42284ab79cc206840d48455159d12a602884a906291b162048ab68c771b1431d4d6f87ba2b4a58ec4691da52b6622a8ad886a3115422c80a709f20d42574c395073625024a5c9390742252a573c38715cb17bc22e4ae381a6035431a46918d2210c4220895e8437035c10d48d788ae116457188cd072a235a571c45708b20e741d18a9295bb2b741264adf8c420e9c6b18dc50a7d2b766e786ae95b7382c2ec4ad98bd21132569c55d1b152b3e0c2844e94ab115422c8a4f89da0d224e5c5c902d60aca479c2c5057e248a284c4910a111c4e70e8e2c8aab15542d982668d233a9447946859c9a130a33bc1991bc519d62048eb28aa708e42a9465d8cde196231cc5bd083d174627785188b9f13bc28a455382e6348c0f4455189da0d32285c4091275141e27c834e88cf11340b0845288bf082475c43099ade1972167c5991d4d0b2e1918059066d098608a826704c207a2164c03b0546043c10f86850d021a44339826708be07a20b8c021018d024601f89d081172bec04883c7163a00fc24a82c915b22b3c56d8171021e07a4339867b0cee19f4085865f0e26049c0bb808b15ca099c1ed855715c50b2658d83c71db50986085867283e30c2436081dd8cfa07a20edc495007e07a2089c495007e3a52048cb1b15f62c3c0898add15b22b3c01f8495021e05c40f486730cf619e433b86750cfa042c32f86bf0d4a1c4c31c81db04ce118c2a8809115d207742ce85a915ce08146bc41dd893a3b242c18ae50b9a05dc166409182161a040488adf06ba0f5418441db821e022c1ea812681170a8c56f8ad3021e0bbc16e82df05b205dc15f82b715ca076c57485e914aa293c130808a83b70d74270850a81172c3c0ed82db05be07c40f784670c6a137c045822a82e308b411d8ad31c4a2ba2089cafb05922c72048c6a5021e2c3c16782a309c605c4133826303ba087c2e885cf0aa609ac0f68247048a024433689cb032e06dc0894171821e2c3c16782a309c6077410f826705960b341318507048e091404885530aaa188c0b8826b1a710b2676d83d515dd0566276851882270a8c35282c90382186c12686b10d52065c3328113012216c40ac49cb85b60b6408f82c513960a544914edb9db6390458a4edb892a00fc1168e94942f0b1450b4ed988d611ec2c14d298042004c0614509861234a428446bd8d7a1422760c06f0df6130a341c2a30d052b7e5698ec115bd3b5e25284c28d1f1a3c1794ed582220492762cec51a4d38fe01f8e3e9da711cc28c4ec78c923b1a768c5390a293b3e23484730a293b362768ce09d971574764c49d0bd2160a763c04f00e138fe71f8d269d8b19ec35f83049d830b6c16f8e9989f2029c1154b0f961e0b7416f8ec503ee3b0474c4ea18b3a341e6838ea112793a661068e989d8b3b0458780571d333a6419a4ec1961e0b7416f8ec09d87139c1794ec1841e3602683c3e307fa341a75fc1ad033e053a75dc297154d1b2636286c8898b123c26281e68c83055c2db86409d7300c40f34eb58032030a759c8e507fe2222751c14700e134060878d009d330b7416f8e978976018c0ff4e959c7e07a2730c4a11cc1282e15f8a0a9d2315742c14e6187be33f2729c49b19f91a0e0018005043e1a0c1334e4185b60b7c6eb4e2585b60b7c7074dd78136088a6b4c03b1a0304942d281e699b700ec09285a51a4d33662ab811505e930ee2508a45808636aa50ac2dd05be256e02b81f69253148429e42d385a616cc332491d8d261aa247ec1e303c209622edc5b30bb5079601d81e491eb12fc72983328ebf035c712475b826e053a0c7c7050d4e11740c784188dab01c46968d268cd7036406d80288b5f375c12642a982a616cc15445ad8c3210bc22e44a3838e0e74720402b83aa03740158ebb1a2d00ae0ea82931ac203746b4809b1d7a3acc0558d670daa0a4413e88f502de06f448e8909120a1d7c3ad86190882256c33588fd11f624a41638a15001e00ac02281fd11fe145c66684a3074237b466d8c3b091a16b42d781e70cfa119a4adc4ff11fd247614882930daa359c5228cd912b63a6448e495b8a02256a66cc2910526358436a8d6712c63a5c48c4a4591ea05bc13e81d51ac203746b4809b1d7a3acc6b38e60925312c475a48f584fa0a440ea82930daa358406e8d691d7a3acc6b38a4505d6026c0ea88f511f2258c4a285171a0224740b081810a06257c2168cbe91eb026c0ea892911ea398427f88f09253026c28b8d0102c2057c0c082291d2a11ac6cd89291d2e24644adc4ff122124a666084c1123224a44ad82bd085e3362522c27d0522075414986d51ac203746b4809b1d7a3acc6b38909120a23a447f851705d623ec21e84ff1a02057c0c088fd057a33624e8c495060d19ae15f866a8dab35842048eb90386075406e8d6901363af475980ab1d223b0436a8a45045211cc23584ef1b363afc1638ea313a13afe4b78ea3986a330413e82091b1a2dfa522c1d501ba35a475e8eb304fa2912730c0c70a2e003c0208c3503fa2dfc10484b11981291604d8ebf142b12140ea82eb03c634040b1802900ae343236acec11d2235842048eb90c32070c0ea80dd1ad23af41298eb3015629244c08441142a0bac2fb827d17c2) (q (ReplayFast.packedGroup 6 0x264a4dec9bd056e29d25e8c43d08b9224634b88c6911f183c30684f304563df404f81b48e0f2f44672870706f20dd46734697911e224415f88ba8d171a2c34b488f85720b144474f8b88121cf27c4c6f10ba903ce079845c9f0f0c6434d4cd58c1233545884675828a19d27bec0a31ef9190e30f86428a6f0be429b4a6d856e29b255fcabf08120ff44aa4f8589660c8a60ac35f182914de17d85371f07037c1c64f8181b601927bfc3b707e13df6279822a9dfb066c77e4f7184fe3dc275bcf471d6d3d760cd8f5c95072a0c1cd83a114ed356e2488d5a8a6f11dc29b4f718c1e180c30685fb1ee13dee278834c9ef3183c3068edb8132025c0da489b9db6226c1ca88989eef13cc1134f75887e27727b9c0a303693dc66c481fe929f0ff44a74e49833239227b7c82d072a20c27b6c1a505653d6e0cd8f5a9ed704ac13d4f6989e60892679c397067633ca1dcc447077139960f181e11cc93d9e165832c9ecb17a428c4d3d888a34f27b1c1051ec3392c19b4f5782be3d5a7afc167044d3d760d581089eb706ac0834f45887e28b278fc19905d5246e7a28f1f12353d661f683dd066514de23e85369eaf180c7448f5303093d5618c83ec9ea713cc6f14f51895613727a7c4e90a29335618c83b4962314c45884ccd87fa28f25e3ccd5178e333260ccc19079230527a6c017004a031a1dcc3b91a453d2e0af8d829e930ff450f4e5d9cba0e027a3c2fd05f20fb27a2c4031e3e24527a1c7630eca121a7a0c7e90fd6121a79fcd25053d3cf61ff8a3c9def078c0f08ef6876b0ed41f64f3b890e0ed46924f3981d606d279bc08302093c961f98f2507d93cd604f82269e6710245024e359c0a38d47134f31801e00640e680c68e4b37cc3924f2f881224426f3c4491bcd3cb62048884916f0e5445b4a51873a0e8c5284f2b828209ea76dc3a31db514be77f852e9b43368422e4f29874e0e6c45449f987fe27e2793c1cd16913c9609d83c49e4710244824f21834609ea76bc49f066d129625284c48df7013c37d8ed69e3f10142048a3a9e3b09fc0ff4f1b82d6058c1e24653807e349a079c65301e53c662048f069deb3bd448c4f17853a260278ac40314913c4e05889c09d5323ec20489c69aff11047098d7f1d512afe4b083ff157d27a678989e8988b017c0fe4c3f813a030a5d0cc3f17420d7c6224abd920a10144f84a87955a0ff4552495192a225842028abc950729f41ca8a82926b24d42028a869e270e544f14f1180c607ea782c05f1e093c3e280850313cd3c360268d5a9dff038477f491d8c3e070448e48d991b20e5446749518812100c4a8406f8c8a01ba785c54f03693c261fe89169e0f246c1ff8a3e9e0b09d40fe4f0386ca0e12780c401062d2476757891d0c853bfe04d82569dfb06ac08046fb8df601ba6adc0331ab53bee1ce8a329ab701bc6ad83409df3057c15849c9939213fc4e04ef781ba095a77ac40914912efe5e1835d177d3bce06e81cd02113bc67788c3d06ca2e62778c37706ba2e725e3c35f178d3bbe04d80c29ddb28c450682b914313bae1598e8902ce031a774c04101853b9e0e681849dcb27144f1850514053b8e50182c313a926fe342830492d32764163896892cf27244b382c5137d229644688a5057e22ca396c1a50e5909862ab8260861300dc18445c78c06171a2a9c0370aa5340601d8d009d5b3ab46604ea98c2e3aa2698c39f1a6138661d28e188d3b0af434e4721942a1c8255ac1c7156907c624a81f09c4f035c7134e0582ae381276fc1c51c2938061638e009bf7071c6fd4d3f85ae34fa11bc4951dbd023611b808c9bb70b046ed42a9857e0aa270bc1bb1c2d384e0de8e128def0bbc37b41958b120652770c0df1a25344622a8d109dbf00fc1824edd833206940834dcd808a373276dc39d13b5023604684e304393b4e20d834e9d7314bc111469b8b321a6a759c4ab095a18426b7c4471add39b62c482709b77026c04b8d169adf0ecc691c16108452d4e0e5814e80bb01740da4383819e0e741c14b4f839a036c0da4b4d961e080c56441359b1207f409a8dba9693116406f81b48efb078417c84bb1a911dee3bd877d090d21d61ff8874962314b42434ab5819a0e9c7368d628e1718943854aa3819e0e7c28f838683e300fc0f849b9813608a246bc42d1ac5103e6918d6f1372103c55b8b52881f26e4588840f1a460f9455b81b303422d3c08388d693732c4420781a1035210a455a83e5030e26e422b8455087e10c455149b988ae11544d3842d13712ad66918d6f1691103e6918d6f162212fc7308ab5081e2d2622d8b4c968f10bc4a2440f9ade398455a83ad08ae06840d4845507ca116c5a3840f154610fc0c489b8956b0eb45a98b4907ca18342fe845708b22d3c1bf8a930742153455a4ea787ca336259cc111021e2ce2691cb11062212fc1964ad58076348c6934ab184622b5246fcab1073a237a365c6cb0cf52c4e22b84591625104e22b845908253a962508cfc9643169474a4b119642116422b8d9316213a5601d81249c9b0f2c5784e2d841a3632563c20504122b1a70ec47b08da14626f1c09b044d373e32586cc8dab013436a4dc58c6e0c5a6a6c1c71a992b4e1ed8ad2962f08f41178b169b170dfc2544b4189de08a2589caf71b262c1255bc3df156d1936326838488272c4c6c98b408823) (ReplayFast.packedGroup 6 0x68c09f8487068e109a7e8c3ef07da06ac30483909bff16f421345c582d637fa2e0c5c10b8a121a7e7c5290d9d3f3606f83909f9702941a74591895a16442434fc989da121a371c4bf06691b1e37186c68da319c43684fc786323b8202cc05906593f1604e80289f87025c04e86ce89c313841a14fc18c421172139c5850c1209cc0f5825c8a0f029c2834fbf802a008c0614cff99fe07fa7ddc52b1a3e038607082589e173c2c68f4fb183fa347a7caccbf19560d945dc45618ac2157c3084f698b2218442b083f481c30384114472b8e56176235dc6e30d753d5e2ad85590c213d360dc82c7015e05fa127c0d7049d3c6629181ed075d3c462f885d69e13158c6d645af838a16ba783c58d1be30c6439b81ab0721379e0e2806b0b5f16bc07c4dc986320cd26e3c5bd0b7218042b8856f1e4a0c7c6a44d978a5218a40e68df080eb16341f9407380ea00040394d2791fa00a46d4805704b9342e0f0825e9a1307147c64cc58076349c2d2c5a5023d2f4e2ae83c0979b325c65983d718052aee6818c88899f180c2fb854a899313242678d4889af103c598412989ae048e316854c800b04a400281229573125c23984eb0b4213720bcc111021e33120bac17502f22ff2542c99914b60afc54243b58b220ed21dcc5c1077129f62de8de694cf12ec78848f58a7623d248bc39f1b9124567838f191e1121d62bf891a84a72f345e9836906e20d5c5e540c99e9a020c129852b01923da42bf85731f4d1e1648a88750f09245620483fd0ef503267a6807d00ee094c04180c90a563ee46b085290c1215042878573053e3cac7c2832d0afe36aa430c36706aa32523f5cd091f62342c1178bbc896b081462d42539e9a01f412984b5064e3e0c2be857f061d12d606482530a62351c25a4721922a0ffc51b453787ee101448b44b584a614d47a685370a6214b4041857d0ad615fc2b9848710c20cb2129cf4d01062aec7ce80c90c12094c25a85731cc2359c7ad8d96896b032425a84ab1a8d12d62b982531e9a020c06484b51ace0a7a306ca27073628b225acf4d00ee020c064827d1b8e05047dd4253819212d46a380c90c063d342fd860d0e420a0c03b8d651576094c0f080830afe3cbc55c8f570fd61f9c26087b8939b27344b549d394fa299c15b89aa939b273415b89d299cf28647ca897497a72f4c1ac836b19cd2f4e5e9835317bd3ef60a581b490c30c644304fbb9f0a0cb27dcc0571ac93b160d184229b8b371435b4c1b892a00fc7624b95972a08cc60d4fb7977608145d249e99f66323a4edc9e90742276a7dacc2d196a081462a4fb3984a08146274dc7850618246cbc27b053d07e625a81f891ef365c47b453d8c42371c29e49f993f2241c1fe890293f310244fc471f8e3e3e3a129c2531ed13ec668482311a1531866308cc09ed313cc7af8f6898c32dfc1048c349893043c1844b8998c231245c449db8736276a7c6cdd90e3f1c7c7c64ec381263b0a61cc9911441287650e8979056e28425d1c239045a2e8a61bcc3706be30e27a6cf4d02093eb624f8f4e9ea3277c1ff88fe9e9b3d347a88fad0a9213540648f5d1ace182413d829f1f5f07440a74fad9ea23eb42bf8e4a9f5b150419b4fab82220f3c6cc4e0983b6382411b4fa9806201b469681e89ea3180c2fd8abb1ea239842f54f518afa03242b98f51066d3e9e797891a896708b42594f4d819212d47a681cd02123e9606e87249e9b07847a68e8f1572359625a81fa898b0814262464b8c9601b2434c20310d1356e1b48d5a96fb35945be8fa516c535967d38d6518393e9e104820318b105c600981709f4b08241028b6c96df2dfc5b1823116dd34be1018d2e9f3f31c4647822d18653e6e1a98c2a9efb15f47be486191c22182434c04d10d134be0268d2e9ec7094c7bb4d2f892621a60188d2f1a4d218643483fd10c1134e2498d26819303247b18e7681930a540644101985a08f45db40c9810a032406e8ef71ec6183c301860d0bf6182426981cd020217ac55c8181003e009c7a381b51f2f09fc0a144d38afe3e5c26980c91dee17ec7b186030ad62f9417e82fb1e9a19dc213844f0bd53e5e0648ef71c222ae62be8ab89eaf39f448d4f2f99f63e7a73ecc3318e208c46604d4586ae0da464a4c67985208c463340c9810a15cc7b180c90afe07347ab8f691cfa17ec30185eb1a8a04147308d5512363e8c7d28cfb99f631cc1168c348967024c16440c98bf604141478f630c063e6c2f58f531e5e15fc730832f0966032448d8fa31f2e3e966438bfd16e2320c6488357028e0f5449d4fa3996e32247d0c23518d53e5e7cb8a829f3f318c648823118493e5e4c882c107423e5a7cdc537020a3e4c7cd4f9d8c0617ec2f54f9b8afa15ac5884f9988622a6a797c6030bf6272c2f5857f089d24d67978a2e8d1724d4204868a9f2f269420288f09f2b0adc1608a0c94270aec52c4991942625fc15a89909f27005401180c69f23125c28a4f8f8c4609327c6c6230a793d8e55d85410afe02147b14f7d8ad6367255dc4e90afa1452498c83f08121dba345c4031261092e139868b049505ee0db817a92a72aec1ff895294270b0415b8a12929f1024201894e9ebf367c7af8d829c230be417b833299cb0be417b832e957315ac5f246a19c261a847084a759cce11424decab91ce9264e4de82b9058a)))) (q (q (ReplayFast.packedGroup 6 0xe7c28f84c11b1d1b5e07986d705221daa3d0c4c115bd1c6e14887588daf09f407946d384ee07f22dfcdc10f2d121607984850b7d1ad620483ff10b640d442945bf853616fc35a80b10fad1ad681c87db1ce21fba2dfc29b207202bc0b78025002e02fc2df885f058e2ec22dfc0af08de11f417b82fb176a2ecc738884f0a320d745de448581e605b41489039053605bc24281b3004a005c05f84290b7e0a3c31581b9003e11dc6c8829304fa0bac3698fef03fa067435a825d16fa147429e87c28b7f0a6c2429039051e18ac0dc84291b6216fa369c0af1a962d5c3c0806b0f8516fe0d9848108de11f423b87db0fce3d0c3dc80cf1ae2358a242c28f0c560bac29582df033a06840cc8d1f0c2209dc242439987fa1d4a0b6c0f302da0a6e14d829d0e7a10142bc874c85371d4c1fe874f20663e2a0b6c0f3053605b21bdc61d0c42220214dc29b05ee0bf41f0429b9b820a6c00f8477073207f4144837a8733009423e8db30bf6341411482588537370414d837b890211bc2c1416d81e6009400b80c102d906ce1ce83a710b10666012847d0c0616fc1148d1682db0e64147846f08fa1a8431c85150c560dec0cc8027003e009423e84771f7608a40b681fd1b8606740d981ab04ee09521bdc02508fa16fc114837b1c3d18e617d82fd0c711a86237847d0a310e6617b82fb0e0e1e8417b82fb0e0e1f5c80080af17610dee0ce8dc2833318ac78f8d8281e703cc295891681e71d2481c8831105a0e64240846f05f60bf40e386a108520dec41c85c5103603cc422861908ba1bfc33381990c261e7422385828c2702c47fd4199922e135448b903910621a842148749105a0e640e380f3108a186422e86ff0de20bf417d837b1072171440d862d033213f46dc41998b661752079c2fd05f60dec41c85c51036115435084290e92071c81c8831105a0e6448b80cf05be18a468885bd088a1e743088427106602c40a981990346184c420861d01e61c6c033811d029e1dc2309c58d07ee20da1bdc6a108521d240e39039106220b41cc80cf0676184c27e86d31cb20dea369c6d30dae1b643818ae50709184e81c8831105a0cec35084290e92071c1cc891705f62f74309845d0e06146c3e980b317be410c5e146138c2618746dc84d510812f76012801701851a863a4882d122e009400b80c3207220c41cc82fb0d4220e4216833b17ba396605987d28d430bec17e85c51c0e396420f881b0f3a06942de8dc3108a085c3505043847e128a820c3ef106d245e4168749207220c441e839f05ee0bec310891709fa2f6281fc2bf0bb540f6013801f004a005c19d8ff2a07314d481c503b8b8a20e281cc2f905f603a41c950378346066c0c450358b1a3d1a819c2f905fa40c609b83eea05f14a41c54e0782c2396210dc4a31c0e086a816c40907fe40b4435858d10c540b61ff8f4710c51c3e074870ea057072c0c44ef1839e06225d0c3a109fe14f253acef11741114e53a8452a053127481346bb8d760ea22b0c561078930f63148b1c979706f42188da0936b10b421f843713692e765e58b9d007230f25e5c037007e2f2a4fac43d086e27d2808c4e909d6184279cc43913cd3af676d8f389c7310f44f24b41833606ac75e48a58a56404244ac2511c722d0234bc697114a231c1608894a04f2f9424384ef1a2d4096276849d1f9215a428c501f8806407a811ce3b039a06d408380bb0279408627484ef1ba9407e480840913e53bee77d88aea03b0da41ab8c3ca037395c7bd8d1b04b140662ae83c4868b038c1a24d938812280208cc11902c639546c948e992de10244745017844e088c27b82b0860b0dac01c8304918b18b47ee48c391860ff4462422589de089279dc2f9063e3cea80ac0df01b20d3245bca51116d404e24684a7137d4046314854ca01f15747e4500d8bf218242a642259682089404f825c868b0d143674e3f892a38fa805c39d1f693e162948f84a013037c7e75007837a10c422e500589de26e2801c62d09aa36fa573c39d019e2b9a494c3a5125135b66b68004a0031ad461a823917793cae2cc8f2a9fd30c647e64d939fd2364a20ec4f5083a0d3a6c0c1fd1b02016c68b4ec79d8e19ea7ffc41b07893ff60d5819d00fe053a7fdc153057e05fa7fcc1891cc20612714c4571c512ba624e851483230f7c2508daa81f707340c440f581ea064407d494b95d2252a7fbc42d0676390e22e8e43083107e60fc8d810a993dce111809f1ee53fd60f680cd0a420ebc70380f89fe720b441580288eeb1dd43b980289fb313b41a74a6b88fe11c428c4a0d94d628c415c8a0c94d70b0c15a8a6a8a23125c7f8851087f73fcc7ec8aa707f6250a7ecc3f91fb13fce49d8a9908022a7a7f8c47308d613727f7c47708de13727f6c47908e213727f5c47d08de1442685c1e31a153fa66928be09fcf38ec0c240b9806a05cc05c4c1998320f541e58cea971b05d45c6817717613f964d2844115413f8e1d08fc09fc316341f64fdf8aea1594243453385be14cc3084fdd9b3a153274ec55d07ba160a0b4c1691d393f160208fc49fb704dc5a946438b823f2421245d98bb2382c3214fd9880e24f27ebc16b0b920ac239bc58d0e6d29161968a4506693f5624c85829f930bec24e8fc89fa70c646894df18bf617e46f84e9d82ca00a21a3c3b3076a3a741f786010b2a) (q (ReplayFast.packedGroup 6 0xbf41e583d51995094e0d9842905f60bf4138825310de1714222882310f216cc1548619057e1caa129c271078e0cfc309802508fa0bdc17e825307ca2e7c5e78113058208b40798227175d094e012847d05ee0be45e48b9b022608b4160825317590cfe1a1833e8763338c1f28cdc868705cc1e382f705f20ec41f28bed0686303a1d8c3c702e60bdc17e8c1317e20d0e11c8112867f06f41e3842905f20bf41f3808f088600e41af83030d6e1b0c337834309c20cfc23284e5076233441bf8deb109615c442743b1878e0f941d881111819110e17b82f905fa332c1f28cc6881b0be417d840d1f061d3a206cdfb02da21ca138c1b302aa09c4221840d0b7d184e17c82fd17820f945e2440d881a05bc2b884508b7f18940de842910b6086c81c87531002212c05883a31c89110e0de80f301f2184c1ff85bf0f0e200442d821b05ae110c06682871cd6204a2dfc29d0b7e1dda309c0f910ee214c14e85bf8436136e17b82f9065e0cb426d8d9088871d4c14e873c84e310340b781b3085209c422843e785f20bec17e8ccf07ca334a138c155037a110c2df82710ae2212a138c1bd02aa0e5413880f90c260a741f3887684e30e5419d81bd02aa189422e86fd0dca09c436c85cc8c2703cc07c829d1001173620c84150be20f941c045bf8902009c00f846f004a11f423b80170ef61dd419d839507ce1da4079862508ba390c37e85f10db21b941c083e508290f9e19d82d71c4e148c06b86db0c9a1ba41f3841488870ffc138c57110ed06ce21482f905f60bf47a383ef206a161430086090256068c0d5842707260b3c1388699088621f442d85bf0f62212c19d8395036516fe81a82f905fa0fbc0d582fb1e8e18241c9885b03461804213887d20661e1c2c2812b059e09c434c8705090b10140e1902d0896212c44183950b59110e17c82fd20660fbc0cd81a30812110c0c28758888710a40b78442859f0be417e9033206a0b3c3b58409102506ce38286a70365110e20482f905fa0fbc0d582fb1e8e18241c9812b206640d41678027003e009400b876b0f0e1ddc3ac8775072a06f430e845d0e021a54736417d85f60bf46d1817d0817208c2e2886e82fb06ec0aa817c87eb0ffc3bf437b892a194a189c15f0559094e0798226833303246ea40f981f2009c00f8025002e086c0cc8ff284370be417d8f828333086c41c8199108a0dec0d18639088a20cc17c82fd07ee410210dcf6f1062066442280f30fea009423e842d0676389c71a86db0db2206c37486fd03661e741138d7c8367350c2f6900681f3066442281b30c7220e407c80ab01e6086c41e87f50e92009c00f8025002e2ad42168ff2836703e4055821b107a1d2407987f508522ad207cc21b107a1d2407987f501f210a455a87490332211417e8253107234440d942538e92094c20680f30fea086c41e87490852358c37e86891ad6085c0cc8845105a113c3208d7d1035094e0cc8845089606ce41680b10f3903e610d883d0332211431c80f9107213f4129842b036620cc2b888408437009c00f8025002e3fcc10d831286f70bec17e8dfe84371d241bd81c701e61fd417d82fd0fa602cc70a821b0ca2086436c881b1c4e40ea1bdc3a7073a20f4189c16d106106660cc882d0a0a1f4a0ccc199107a0bdc17c81b310820a6e26a832c8333173429c8feb105a066421480f30fea148417b82f905f60bf45d08c0b194e32bc65d81c30366306420583e502220c4c37741998a7206643ce85cd1c0e20e42178feb197d094e07987f50a421d240e383a70a7906ce1fe8409106e40cc3b841998b9a06647f582f905f640bc129419985f206cc12981991dc220f2129c1bd0c3220b422180f30fea0bec17e88311ede117437e86ff0db2199c3788e270ebe20e42e2881b1ff60d9481f41b3837a1864416844302de173401282f7002e0bec17e874901820e8c383845d08a21bfc2e286670c26206a0ccc82d01e61fd417c82fb1c323e0c3a4416d85f20bec81740f381e600ac079802508fa0bec17e8199107217140b6883d045237420ccd03910620bec4168f6f067632a20b6c16d08de11f4768416d82da009417b801705f620b4063825282db40e4079802b106211bc23e87d30332211441685190a0a05b20ccc46f08fa06cc28a80f301ba0664012847d053506ce07980dd0332009423e81b30537374477c8228836740e4079802b106220b43e9883d0a060bec53e883919e620b20b6c7d3004a11f417d82fd1e5e32bc11485c5207a20e207cc2f705f61c1c41640f381e605b424285bf01f23884147878f0e36051417b82f9040210246c887b109aa0cca07cc2690c2a0a6c81c86d7028a03e43d287b50f5a185c1478d910f761e3a07cc29b08520a4c0df82692072007c23b82f905fa36cc1bd828f0bf217ec0fe8b4104ba0fd406581b308ba1c0c28d80f90f820ff43e340f9837e01ac07c46d7853610a481c829305221ddc3c087870a3e0a3c3d087608c2b0a4436b8dc10c2a1d6236bc62b003e11dc175828f033a3ec230ac29b085240e431582eb051e1e5a2dfc48501e60a6c36b861504fa16fa30ac27d0c291eee0df806b073e033c07c86550e3a147c29f84bf1c211e5e0df81cf0f4a1e3c3d680cf00d606cc6bb4615837e40e43cb880d102e073c14988130c2a0a3c3dd806b0f72387c40847b9819e) (ReplayFast.packedGroup 6 0x11fc154851482d71f2c0b587f3056a0b0c3f8827310050aa60b587f3004611fc15487930fee29ac7df8f5f1b2e1fc43fc834d0c4a07241ca8a7d0ffa055c2db8ff6855305bc7c9429b89aa1ce20b5c29305221d9c20487fe81a705ac069427383c6367a138c61f0b5d094e31285ae8437177c2f685dc83bf003433b80bd1c7506ee54b839b1ce906de24a8868836712c41088d8c831f0ac415684f71bc5009e0e4839b0a3e009a0bfc3df1b5d05f624a848d186505b61028d00822b0e9c1d088a681f3186c56d82e281e703cc4308cab06a6326a079cca919660d6c64b40d5971a369a069c1e30b920aca060cdf10e71009e3118adc804b2e8c5ca401f8cde336200bcf890dfd003617b82fd001a005c819801f07c2045200fc0d3002f007c00682f705fa0fdc1fe801707c221aa00bc299002d007e00682f705fa06ec1f08862802f035400b85790365005e06a848108de11f423b877b081215e443b400d818205fc0be83f707fa00344338579110100360bf817d07fa0fdc0798017001a02ac21482f705f20e84012801f0666019c0418d4d02d90096214829d0e1603e200fc01701820a547f74017818205fc0be8027003e009400b83ff03661e0426d821b031e1dd43b2817f02fa0d0c006846f004a11f400b8503018e1454154844706760fd2060c17f02fa030427081b387fa0ffc3c3418f8d6a1dda060c2f705f20a6c060817f02fa0ff4425416d82fe0e640be40c184e205fc0be800d004a0bdc00b82f90182060c70f80f919ca019c312816d065a13540c783fd11b5063e0bf817d001a02ac2148399038a34520bfc2f705f20cbc1968f470bf240d4006860908de009423e801701863d94042854b1fdd05f60be80f9090211bc23e8477031e05fc43b418f85ee0be42d4832c82fb05f40c7857901a9063e23e847708de12040be877b081221da0bec17d053217320bec625039210a417d82fd0af221dc2bf887902fa1ea416285d90b6616c4205417d8c4a0724214844710de16c430985d8822b40b43bc40d5890211bc23e84770686218c202877a801b003408a80d50bd21a8406a411587ce0032079c443108d035617b82f905fa03cc06a811506ca05f45e740f385f20bf407982a906be2f8c1f28bd682fb0f945e4411585ee0be417d82fd076103561bb835d01a903ce17b82f905fa33ac1f28cde81ab0be417d82fd17aa0f945ed400d82fa40d4819800d004e007c01280170eea102442540d3a06640d4129400d836605f40c7816f05f23d1c30482fb05fa0fbc0d583930346180421382cf05aa04ac819903508520bb417b844f078e09cc0db840910fa216c1ca833b173a003437a86e50dba1bf43af845d10021894079400d82aa077c6a184150be2045466c864d0dda034c06a800c84e7077c17682f705f61e1c3bf87770c3a06f40aa83950676401c5ce86fd0dca18fc20a80d301aa045431d8cd8831f40cc81a818f04a710142018786831f0be47a3860905f60bf41f781ab0726068c3008427059e0b540958585206640d421482530eb21de43c3877f0eee1874225839506761e2c2d8818f0d3219b429182730ed1094e20482f91e8e182417d82fd07de06ac1c981a30c02109c81a84290f6221f442d84850dfa1b9470282b1105105f60be88630377100c43b847d08ee11bc240840505321dea0bec17d01f215e443b848108de11f423b817f852210243bd417d9092094c3d4857910ee15fc43c8409058a06ec1e381b308520bec17e817d10de171441185b3081a214c1ca8ded0fc105f630f8e1702aa0b140dd82f705f61ac435586690de205f40bf8e5f021e0c2461b425388521394223887910de16c42bc88790c321204237847d08ee18e20d9c429090211bc23e84770366094c19f87a909ca21e4233844710de18642d886150c7321dc204877b039606146b9815f0106208c148874f01f2071c15c85d88c2b15e4233461385861f822e6c863080621da233c863090211bc23e8477080a1dec0e584e508ce0612272c44b10c6100c2b98876867f0cfc1f3c3e707fa110e2bc884a87cf0fdc423434387ee0ffc3bc433f87ee110c19f83fd07fe0f9c436834310d50f9e129833f07ce110c1fe83ff0af21e1c44181cb030a057c27288288b7f01ac7fa44e585220ae407c444387fa0bec12983e714fa112c21483f70885138617b82f90535110e17b82f910d621941ff8779053a0a6c07c86250392219c7f183a10dfa1c0c36c86e50a361bcc22184e110a237942e644e181f207244338fe30e061bcc28d862505ee0be481c821b0ff61d3429080cd125223d456f44438676214481c821b0ff61d3449483651dbd0f9e1fb83fd0f4e15e43d843438ef20a7407c82c30fb90aa617c82fb05fa33d41f28cee84a7094c1fe82a8867f0f9c309835f08850aa612981b308061874431816f08520bec17e857f10f211442e28823057e0aa42d9872a84e3020c672425383660bf41298271067e0f9c309844306be211c1e48cc2867f05bc17d82fd07ee21ac8168779053a03e415b833f104109c60b78429090211bc23e847705f60bf44318877080a1dec14e80f904e20adc411833f8b8a113a138c47d08ee11bc24084050ef60a7407c862505ee0be4206885304e20cfc437815517960e6c19684d510e50cfe0de82fb05fa171441181531b420e54424427185ee))) (q (ReplayFast.packedGroup 6 0x5d609383a304ae20220a8c0cd03da09241d782a30be609ba0a4c1ed05a5049e06880f10e8e0ad43a140f183c600746cf87450f9e20747df80b301a72eac1168b9681a300746e08014804b15cc00e401581a2078c00e8d9f004e078400a87cf0f22054c0de802518ee313c1538247048a034c3e680f10fa218ac6b3828505da1eda069c027048a091c16b81ed04d61edc31280d2804b078c00e8d9f05f200943e840f1804e0b5c0f086251ba61ac4354819702a2199200ac0d103c600746cf802704321e64011801501e20b0411682331032359c05f8b9681e33e4c15440d3851e1f42068c01d0046005406980d11ace1d0c05f879103c62eac05887d481a3034c0f1801d1b3e03443e840d383c600746cf80f1024e034c40c412783c600746cf8023002a03e405f833f175503c60f180f10576318a07ccd67003903c6078802701f21eac2908127056a1e6c1488293051e09f43ab87af0f1a1e540f6812d0b12092a093c1e318c503e60f1801d1b3e3584068879a81e3008c00a80bf01a603c43cd829105260b3a078c2bb0551034e0f1801d1b3e034617c8c62803b00740f18a6b1e5d007600e81e305ee1fb406882fb058a0ab40af879081a31fb417b80d3090611c423f847901a20a547a140d184fe1f3414b87e90c3607840e082e50d5a1c8c0688215097e3ac2068c06703820b9435886550d5a198c6128c77052e1fa439d8201004e075c3e6812d123a05240f78407021e079401d86730cf6021408586350cbe1d0c2aa80d1024e03c40ba80f885ef00743e842e389b20852069c01d01a61f42169c1e103c6312c1518c4c81a7009c3db80d3003a120c238847f03c211e40f187ed0f9e0bec30d8c4f18c607b412387cd05c63cac35886a90fbe0bdc16981c10b0e3d0c1468f4085f70bec3e842f7804e0b5c0f081e3189e318c63b81ed048e091415287cd05a6065c0a8c5851ed5034e00e81e301a60abc15685ab02a2057c17b884310fe1ecc17e8313083210cc42643138df21acc69942fd85ee1f241898815004e07b40f081e3189e30746258c4d09ce024c1648bf485ef078c156815f0f22007417b82c50fa109862ab868304c10bde0f182ad02be0abc2d580d3003a1f443f18791086a03e200ec1e3051e0d6c00e82fd0fda185c1c282af0b560bda1c2c35b05fa1fb430b801d051e1f3c2d982f7804e1edc0f6852105ae0a4c14887e90ec616242fa8eae803b11c423f801d1ac2144c17b81e11e560a1c17e87630fbe0a2420087e885fb11c423f801d1ac2144c17e435b88e211fc00e8d610a26078c79787e4862707840f182af055a180479042fd83c63cba17bc1e31e5e1f3200ec28f004e11c423f81e3003a144c79787b70fda1d0c3f28619038e0e9c6a08d631c2616b421487910fc60b460e781610311007600e802586b60a4c20487e8803b0b4417b8027003a00540128291011209f4189838503da0bf43e44385902a0af4402431383c2078c5b0822d16d50096013802303c2078c00a8313055e0ab405f86010346009413d83850f9207b440a4385804e0bf416381ed0f290bde0f183850e861d541c382c7057a0bda1c3c3870e810e161c282910eba0a4c20487c4870b01ac1ad8387070a0a443c443878c620bb21c2c2c7057a0e141488756870b078c18982910ed90d6e241847108fe11e41488f42867f1e64057874485fb078c3db82c7057a1ef4189878c85ef1d14189873e85db00740f080151b623094627808905ab080c5b842d18046005471080bf05510b3e3ab84090f5d095e241847108fe078423c8f2b05020a0c3c2416b826e01d2098c6210a3e195c251402782d6009c77b82fd06b60e7419f8750804f009c0b5813103c2078c77b88fd0e5e095c3a0851d0c061d440d282b3051e1d140f1874703921d0c15a8c6b185a08c47c641318262009c0b581e103c623f412b85fb033a0b3c17587be859f04c4147826d852a0a5c4984131838e05ac16781e103c6189416a813105a2374c17688fd04ae182428e80cb1cca09b440542d185aa0a860f18c7b054631aa098c2a105c20d6c19f82f7019e071c0f081e311fa095c304851d0c0606940d58e65101e18941688dd31a6e1ac421486df070e0e14188833907e61094438887b0b1604c420842d582d60b540f081e311fa1cbc12b86031eda209a1adc2cf03c2078c397885685ab18940e382cf05aa34dc6e982ed103e034c42a8431085e1e8c7a5885c85db1abc37986b10dbe195428f8735154614fc03383110dc50b5616782ed103e1f3c0f182d51f4234c216ac1e3046608e4610426d85aa07840f18623038a31ec6358c55054a09ae153826b04da34e219fc1e103c61cba013c16b03c2078c397802681cb161413d402782d60b3c77b802705fa1d441ce8856804f07841008fb51fda0a4c0b581e303c2095c0658ef7004e1d4441d862519d2019c2d740278c4207847da84bf02d6078c12b80cb1dee080400a8ce900ce039401385af067d0d0e3b783ff10690cfe0b582cf0e8e20bc31081c705321ee441f4309819e16ba013c16b059e1d2c013874685fb05ac16783a707361d2a17dc2b90f9d0be617c8791056e1f3a17cc2b505821e6217bc7e510760ad441342ed83c60ab415781a50c06342a167c0e90a6a342a139c1471a0105ae0b587cb03c60aa41398f2e8553078c741427388e2) (q (ReplayFast.packedGroup 6 0x19ec35f8495007a2c9c34683051836055c5758353075a2d2a0abc42b165a186c71f83c715b1025602b82111bd101b646d8a97073a234200fc01f159500ce15d855704cd007e2078033078e007a019c1af08ae06840a7840c803f007c207863f08562cb43028457035200cc4ab814715da15fc1ef8ac115e60ac457a85fd14e100ce207863f08562cb430281a908aa1164321803308262bb45818ad30afe051c59c82ef0bbe17744b28b0105622bfc4a6895d0f06366402686590cb61864539892b0546124431a8ae30c8e055c2ea833d00da0254398441387fe10ac596860508ae06a4569857f12ca190415885f5082624aa321c42b07be2cb200fc3fd003d104e4fc82bd0406044c20945fd857a044a00fc42b165a10241ef863f08562cb401985fd15a62c2c2ee8aff003e19622fec42b165a18142fe8457034206a4569857f12b20ac4493864105720bac499464196762cfc57984951f5518fe0d781a1029d104e5a183e5082518ee19784af09b917d622b88e1040238fc58f452188da1372207caf10bea0a5c14c81470b522cc420785790a4224022fac42b165a17d45698e4d161517d657881470b5217d231cc03104061b522facb3109ae17d422f461b88562cb455b8b1e8c2b366c13d45c59b9e1712309c087081917d6696807180620134101807080db013403680ef161117ce44383fd1111177e58583e5162500ce2ef803d00662b0a2efcaf5005e2b322eecb0b1daa2bb22ecc4af064517361f285c50d923362130c2a304c1172601e8d6c8b8f00f46bc45c587ca0c5a2d7caf7161a2c145818ad116161bdc1f28dc48b17081457e452183d62b1c1038ac4898b00ec262442b8b16171c2d7852108aa10ac2bc85c48b8f14842c584571d41162e21481a92056162a2e2caa9155d17064f3842f13c110ae2908455085516de6ac893d080a2a622d7c52108ae15cc683442b8b5e10e42158aaa8b5f2a842178a9a8b572d1c49f458b8b5615fc2c545ab8a4211542c8c431135e10bc4d4443188621104555458b8a4211542c4c58908763e622c4c9a90856269229bc47b08da1452290c5210a6e2c8a2c3c649067d148652a85208aab127c28a453786aa2c9a291c00f1d69148622a84591aaa1484575836f16a114861b6837915c1139606f8def0721138621e870a89b723cc47682b911dd13260088019014602240a68fbc890f1c9479881fa890b15dc2b38150825304a42b382188903407c4f98405120d11f6533869a88f3135423bc477129a0ff44a4447787fe1b1217ac111079e0bd2237c0af1cdd119e1bc8c9e88870e8c21e8d36886b0ecc1f744338cce3d3220ac133029d104629b8720881b253c470895280bb018402e440b8c4237721fac2a1030d0f9e05384f9044d0f0e13b859a8763039c01443af82c211248154399858234da1c9c44702c240aa1c3cf1b1b050e161d381c71aed0d6e04e80450186373424f84ed0a32365c28a400180020024092434788f212c4257806500510d1621e8ba0868715741ee83c2867f00bc751400d801a2312189c00d204d0bf6006902285f7003481442f9801a396a17bc00d1fbd0bb6006864285cb00347e242d7801a1702169c00d068d0b3e006859082d300340b442c9801a3f9a154c00d1fb90a9e0068d26854b003471e42a1801a38ea14dc00d09910a160068dc684df0034784426d801a3df2135c00d19a9095e0068b10849700343354249801a2f92123c00d0b8d09160068dac843300346ce41ef801a1c9a0ebc00d1aa507060068d48827b003409e4133801a04ca0bac00d0e5904fe006813e805300340144151801a121a0a4ce0b043504be6388205189504b6241847108fe11e43c2412b86ca0ddc62e40f98c5a0a6a078c6030a9903965a68afa81a318c469540cd838a3e3a013c52d068900960068243004e36a2011c2c71afd007611682c8802b009c0f1802501a238ac0668025002a00740118d970faa1d0c7df83a31c421f4469b84290315008e00e801508fe008c1a68a7d004a1f543ec87e30676321a066c12f019a1f9401280e50fa2374c358870503921f547f1842d0fc6005400e844902c203ea072c0f9019b005400e8dc1004a31dc07880d1004e0b5c0f081e30e861f943e880cd0a4207143118dd918c6313c35482a5054e18fc1358665025603943e640f181a2009401381e31c5503460f1801d1b3e03443e780251f7e0aa2068c1e3003a367c06880f1004e078c00e8d9f01a2209c07c88190a42207401281c91f1a140c3e740d183c600746cf881d004a0054011847f1b2e35841a68175103229f4412842d1a6d009600a81e3003a367c012812d0292034415a80f11b2e05d2068c151004a005400e812d01a220ac6cb8395105d05d640f83951039054607c802482931f5400a801d025a00941d083950fca365c3ec412f88e211fc0f185151e5d04b60f1801d1b3e0a846358c2d045a1f3a093c0df0d9d03c641383a11039034641d83a11055009607881270292034415a815102ae071401380cd05ae07843db8295004a1d8c3f4861f049a1ac40cb812d025e1f3479587de82a303c406882b5003a00543f1844902c240ac012887481a30524068826d0f7d052606880f1004e05440ba8149100d05d60f08f2b05020544068834282a303c409380271a661ab435486950d1205440ba82a101e1) (ReplayFast.packedGroup 6 0x3e8c248cda50a7203b41f38c2b185a307461483570c9908c6797874d009a01141188747064a0cac6d281e301360f9c06385a11eba3adc7c08b53005212442c8835718a6080c4fc459199d21cf2248cb7706ae2de2118c491046201343a3832506561d3429c80ed0b423d741f987711f46312c2c882030c9a27e4634877596a637323b8c04d064a124411d8da50a7203b41f38771190a321c3268c4e8ee334bc62a4491809a0c941958da50a7203b45b68b6f16f22dd41f3864d16ed013679787651b4a0f9c3b8901d0ee21d940f1874d1c82026c6d28dd71ea61dbc5b18c27092203b460e804d1ab6353c38c4341984e30a41a08c2a8c9b362c1bf864c8ee31dc411d80ed1a5e313a3b8c74d1b4a3d4c0f18e410136375c3b3876f85d21d343a3804101fe03f404180770052058c0d7813d053d1db61bf84788d1f30742c8868f18551dae1a9876989ce1a3e049837f0d1e362a3b3cb6316fe08ec5b84765985a322411d8cb68eaf1d443ab8989057a26821a0c37f06811d8e27b81b48ebf1d7c5df40a3814600a23b0cad7166608f457d475f86ca332237dcc25191e2dc410486fa8ebb3094647820916e11d66256859a8eaf0ad416189948eab136c47c4753941a296415e8a808ea30b0416382bb14c51a363468eb88df730946478b71190a123c01886fa836f30946278b71036e320a2ddce231b29131625384c4891b32246128c83190e00fc1a9848c88c311842dd474f962a08b457d4233985a08b463540d39d06034c11c8233183d1d2e712874a8ddb143428781c10dd91d368008c25176208f46484747810a380c3a38dd109b208547248f5d0a921be40f58b0f0aae2c7478e42a98c52143c154474b962a3a1456b47498a660dac1a98bb48e8f39dc7018e7f1b4a021410786c48e8b1c2c53c43ad85be01fc0a6802507591d0e24b85188e8306ac2a7825c8e7f398c68f473d93f2120439dc3b707dd1cc67ae814e8e5f0bd46a3451588ae1452167c4fb059d1cae300872a854b02ec53582a48e5b02ec152472b89f6164a393c4451a391c96020809d05ca04fc17783f08e4318a42a3471b9cf213bc79a84628e0f0dec06347018a4a0bda350c0190d411be631480c90a9903c62fb80f08def276c7d146f380be07da377c48f19891bb62c981b483fb016c0fe401b8032006a153c0bd054d1ba602083368db7094413d46d79e66242236ac11b0051006e007801a8da738a42ca81508d930c7c25e46c7873a29da362c659066d1aee1cd88d48ceb305460b4597971e2e4c1ae8b908b27165c2c981508be719d42f946b59aa21ad235bc4f503691ad61d188d88d5f168c2d381b4844b089412c46a789de0542350c02102850a6e14d85ea8363067c0d8810881d7027c0754699933a0aec52f469583960612346c15f0cf916e628c85b902a11a0e45d82bd118d03ee72480fa8cef19dc773467d8136063c111466f814a1542336c59b08ad19ae25c86d28b8f0054314826d0a8d0f5e1eb85c68cd3115c0a842a783fa0a8409e81ae8037006c153434189220da435d83408ccb06940ce81888cb301142958dbb0cb1198e0c18181035d196e00a80dd062637447248e23200919660618ef3018d195e1078d9a88c314ac6dd8041054e0b7c00a900508c2058c09e81b3056217dc2a6465392d20b0416189708c9b1b1c1d446478a2a229428c4643879e38fa320c1cb0dd518fe02280c2848f0054123463d86b6054230dc20d1be517f62fe8334891b12344df4611829a052c1bd4605829a052c0d745fd84fe3a5a2fac04d094e3b022ddc04100ae026c2dd82228bbf0d4c60d4247848e0aca137c54d0a4e149413785188bbb08440ff45d586f6030a2ddc0150052058c0c741e596420792080c101196d16be6168bb7047232222d0c5f90c12152a2c8cc67194d162e5db8c2d045e31aa2b0c11b0495059e0b381630051155e1818e8e8a672ecc64b83591929135e5ec8d45195e0d4c64f41398272046a0bac44702e9132624f831280bf017c02d81ae88cb082471f405d892a36d200fc01f00b9118e00f84c888c3007c44a4459803e3af222bc01f2021115600f856085fb007c17e442b803e3dca209c01f0a65103e00f8f68875b007c785437b803e3b6a1adc01f1ead0d4600f8cfe867b007c55c4135803e04d2181c01f169d0bd600f8eb285e7007c74542ef803e3a7a12ac01f04a9099e00f85ba8423007c6c441db803e16820dac01f0c2106be00f81b4835302741ad85508343068420283ff13dd068648083f71205055e4dd8590811b360c2c1403388c20bca00fcaf10c3608441e7803306a229541d681a9003e07c458b8ab115d5007e30d8211079e00f401981a906061adc34083ad14aa0d441d5801f02ae0ca417f8af90b5e2c34568808d04860252019c2110222186c1e7803d164e10ac596803306d20d4c5a58acf034205bc31e89d08067186c10883cf003e055c194803d06061adc3378033168a3a9c59b40338c3600f41088111079e0c0c360867d0d6e042c2e3801f02ae0ca40d78b0503b62cf40198b34835f186c10883cf007a0c0c35b866f0d8618dc59383e506fe06bc17a421188562cb45698b28835f119423182f3000e0c520abcb3102ae162c26b41a98c362c9c1b5836914aa0eb457541a1964e186c1a9836908aa11645868a4f160d055e57e861b06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x134100891512363f1c1818ef701ba36945f083b5075213342638313188a16841f943a9876a037477b8549065a2c7426442cb802a0b2a1a0c3a908120d02165c62d09aa0b2c2a6445393020b14526440f856e285a1d4ca35072a28ba1bec5bd03690d06488839512250c0e69986a90d120c0c204834112150c0e5038a0903da0c0a1b0c97b058a29021a0c9130d222432167c601059d0c1614f82b38d362452153c2a705660fdc51f42a7854e28ea181ca07049e28d2165c5250a4e1212152c57b0549084658782108567100c153c3fd146d0a962b48218840f15bc10c41b788fa3caa0d9c04d122904e648883ff145502de4888a2b080228ba04aca5d0576266a026c095009a04e43148015036202dc0d0c541098e0d6c1224095860a04e43148d61002a01343a38083012a1d3c15380b78df204e204ac3051ba202dc07f804d0342150419580950652139476682b28273013410382a503623d747248497016e358400a874709aa131c32d8e7f048e06dc1198757039a02ec05e81b3060614643a9802909da0b2c1a08e4b06c20a7c0ef83d902710d061a0822d184e30a4615876b18390d06632835318d10b2e0268207054a06c424b80b71ac23924263865b1cfe091c0db87571eba0c0c0e68df90e8e06cc26a83231e563f6c1a041b7809a02dc1038497054a131c32d8e7f09aa06c47ae87470a7203b46128b7118c632240db8ee1190a3b34643847906a60d542438c83191a313c725836107b2080c1f789f8836f0c9453381b6854b081c1828dd1012a02dc026832b01fa03fc02085410a86125c6b0807709aa131c19484e51d9a0acc3a780151c3a146427584571dd61d5c15282fd0b350ace6318c831912313c642876b190d081e16580b7009a03c4724820709de0ac44dc4207859606c47ae8e4901e202dc6b08015009a1d1c29c80ed1ba23e7c15982070eae073405d80bd06062c746fc8029066a40341918337093e3dfc6d54207984a2dc437d848f0062299c1038c4e85970b2c182c0b701fe013473f84611b490b2e0d080b701e201046b082cb1dd61d5a165c1a10e9e01dc05b80fd01fe01046b08015009a1d1c05d82a11c3a06bc006823083433e7c6e88077016e1934612848f016e3224806804d0a72313c4f484a709861c3431b81a11dc232147668d8b190d0686612848f0a72130c38886bf163601dc04180b701fa03fc00a8747064e320c2468725007e27441e381a0816f041405b8629009a1d2c6b080150e8e3cdc37c82a78a82135426386ed053d02de02680d309de1d0c02680d309de146424f832d009a387480680f11dba3d6c03e80771e6e02dc3a58d61002a1d1c006834104f6299c06e82fd054d02de02680b70c522ec43a580151e6e32247ad82cb0a820cac26a84c70652320c122840f06d6341a165c6f9016f30945d88037009a034c2778519163a122424f849719062ec429c80ed201a32247ad836b060a1b0435c864f0ce20ea41be8d1b190e023c1bf80b7190a05bc165845308b632320efc01503be062239dc2b50582262a09ec0bb017a04f2368c5a30da104f609e827a8e3305a47e546e79c3a0032368c45709091b264fd83ff1211003624e800c8d2307b4127468f866e0d8602283608b1326d42c444378d1e25ac21b896c8d1f10ec7ba464d809a1d1c6b28487187a1532325c0191cf117d601e8b8a827704ec39d45918b2a1b22285c9e511fe10044ef44958a563ee2248cfb7172d11fe6af8b7286831d1c14f404d809a152211bc50b153d08c609e8133053d081e10385f482eb1a6c683406388d211d42c1404d89aa013461a817506521d1c192804d00c6299c6e884cf16fe39241188c9f092a03b426b82370d82198460583d5028e000438c40639b4a018c0ba832508fe40241a0447f81da01340ba83250652327c5bf8c5b092a080c786447986fe0ea43688ec282eb3b8402684c70e8e1d3465b8b330b4230d46538175068201141958b7f1eba0fcc1b0847913f20dfc1018caf18b606cc6e6436183a22d4c383434189ae346c7974175809a329c3a3874d186a168465b8ee1098e14e4076817506562dfc7ae8031009e0fcc1a08c5b03663734657837f075211e437381450c950d065bf864d040632bc3ba89f882eb013461a8cb70a7203b464f82370d7219c41d4837f195e018c68d8dd080c70f9c797404d8e8e01340ba832914ce34346958ef3099e39243148063054f0ac43ab4063809a1d1c0ba8a67065239242678dd100c608c61588d7a80c701343a3817514ce34ac31480dd1bea0ca47ae8e490b42133c7798063098e402419184531bfa1d9c6468bfd028e1a420bac04d098e1d1c3a6847f02ea0cac3a68045009a026c1b041759dc2346c026874d01363d8c2a5862904621d1c61682e903d62c3c0f084c70a7203b41a08b6301fe03f404a801b0ede05d415387568463013426387470e9a08c423fcdd1090d08c602682310e9a026c195874d008a0d8626387470366031a118cee11a36013411d876502ea0cba0d9cef3090d05d677081b301061a6c642876d190d0136266874d009a011419583251dc208c42488dab06c2373404e8ce10696073423f817502110d861b0835706da3984621436198820d847308c46892316443a6804d06560c941188491183e16847ae84e307e61a3c6e68b531a0d164602683250462) (q (ReplayFast.packedGroup 6 0xf2c64c46fb820210ec080800d0a2e1be42f487128df313b457445f58fd615e4208446d9d0e346a02cc059011100e601c85f4806f00dc01d8b8e827333046058c35098a316a080c6fb08da0054080832700861d3409c86e78b1a01d475b8f5b0751040637d846d001a1b9c194874d020211e47ad807502711b9e37d846d001a1d3437381010df214ec48c84050af228e2264c53b096b12d461a4479822a28b2080c1010ce1047623c891112ea132408e8c088df711b43a689348df330d47048c9e8ddb245409d891a8dcf3ab4272452188ea1482369c8cb074e2a72363c98f136e0ae44cd46c598aa328463d85cd1961166662b8cbd040a30c2236c46d0ae616622abc55719391ae620488f08d23095c1c8468f84920972338cc2d1c12325a32dcc251836320a326cf3d1231162e2c58fb51d51191e4f183a71131183e1ce8a948bfb26ac1cd89a28b870ac4300827a8b7730947048c828a2b12742f285148b33003428b458f890638246498c9518a2325c3b48c648aaf31441028c268a670354069897489cb32747048c3284b7285402b895b01ba096a0bac1751f21132664e81f11865125644288d10802233223eca6913a613044e64479945a27042608a2e88db003449a849d08a7173c0694431922a17cc4fc8d07016612420cdc19b0309106e00a84c882630e6c09842c9802a0b221e2c5270e010d8621f843085f323f417c41ef802a07ba157c5c3055d0cf620d83d908d60d3c010846d07890c16287850d002a0542108c1eb042108be1ca8ff68363071c573417589d20cf2097c01504d9003602683a91dd201f48068305009a0ea400a8175064e010c24f8dab01123adc0298e4700ae347c2a88e79001a01341da812e801b00542b2800c825f04bc0d84175809a0ea403e81751c1a14a47bd835f0a563ddc24a80d303632704453900b144d04be2c5836111363edc117812e82eb01f40ba8015060a11e403e8175002a1b9c1824175836205d414f807d201a0c1402683a90e7e39e41af8452836305d403e8305009a12542a686291c3a2c7430d838f03620d7c49a858b08c7118c1ce8a97081224e2231c8850812234217dc6c7117d06c600a825105f505d603e8305009a0ea400a85510a5215343148b1d1be24094206407d809a0ea4774832b0652131c26a830500fa05d40d884ef08a7034c49a41b185b2150400a87430362341a0bac04d07520c14194832b00fa05d42a8835e82eb344c0ce8e1e80fb131c26a8541092e005414f807d0a3213b41af8174876b27e42f983a31f690d866148c1d08fa30aa1afc7490a6632a41af8bb6860b013400a83610c5234842a58d2b0c1e0c1403f8079076a05340a5846308b20a8473443b58a920ca42d083051c6e1354195843b0e9a0ed21d4c01119d90d86026830500fe0d840a6814b08c6030a1b0c549065216841828e3700f201fc19584d5002a1d340a682c91c3e10ec15383c707520d841fe845314450d861b08a1e860b0134182848980823ad404443058a920ca426a85a10e9a0c142448e1e860b152426a830489870a7c246c19b1c3d12260cd83f31229120e6148c2b183a30b423ec769183d118e7bc837b0bfe152a04fc09f08c511561b98cb2887710ec5de8dcb176d10ee21d8c9706ee32da21dc37106d6327a210c39508ed0d7654c83fd153d0d462dd8e98827f04fc1f8430387661082177c1c3125d0a2e1458b5b06ba2d72145c37706be2e1a0e8ce9303a1091622883e083f30bbc22a41d19fca10e421d89ae802f186400b845c8363143c3148245038238a202fc6d30369013602681eb161e07e40e8805f03620834107828b1b6e39242a480f101ba177461e8350836301340fc8303036207e202fc1eb161e015c724805e83f301340fc820d041e0414362804d08c3083c10685fc83f3013423e862d05060a5c80181f88363020c7ae81b10d1e3cda026c04d06830744041873080fb0b7431486ed0a950136241804d09b21354230404d89060d0410a8549020a01f402687b708c218b42a685270e023d821a0c341090709fc241410785ba041c243c2fd0e0d120e141847d80fa013475444798ac60aa21a0c08508c2013403e834111f511866b0829e8683013403e87b70c5a15342938701080a270a181c4b103a23e946fa42d5984a0b54627407d86063d747d7807c8627157408d4303810601f2110c05f03f503265f4820517e901f6189830300fa18a416e80c90a9a152c11084c709061bb2110c629009a15342a58d0f098e14347a084091e8506ce2668150827b02ec05e802880fb01f418181b304fa04f20d9c30306260c9434d81b2827b118403e84cd027a11e47798dd11dee013418983030366246c1978fc71c9e3cec68d822109ae28c450c8a0d06823aac69b447988c2168403e84c7027a3d74082830305ba39242ab820103f609ea230c31300fa133418182dd0a86146422b859903650ed651783fd14550ea661281f1190504f6181831300fa013419482b280fb080403e810516fa0cd419b865914cd01f62a48b1d002a01f41008df30a9240841d4864680fb0c4c03e900d06060b74026813d1eb609ea09ec0ff027a1c1c0a08914875312742a4431389aa1524181862d09aa1534293858f05ba115c00a8484860735841658303009a243c2048a2286070804170829f0606135437c43038596) (ReplayFast.packedGroup 6 0x173463b4647852e191a387c3b10721177e5f48bff0bbe300237bcc0319620f3c64b442782d2109a259cc27192a2ffc2598c7885cb0ec4172838c8d17254437b868a810b0214041c083001918565f481f117fd04e630a81388e0f0f6c74847019bee097237dc5e10bca1cba37bc1c90e3d1b9e36783e68dcb2814220896e8da336f4283870e8d8f0e3c1f346bd97ea05cc5d246b5871a0e2c0738d6487cf1ad41f346b7834a06740c24209985a32d41048b788787009468b425b84b60f0a1d8c0e307611a8602d83908b7f0e440718fd8837f06fc2df4699866e3574197468d85ea355a30ac489080e01622c9c5930c290ae65508a790572299233ac5f90ce91a0e7f489a28ceb1804304805e81eb02c407a42459bfa0fa4122464785320032305c6010c12182c02f462b89da3f2a307c281001913d627a8ce088b3060c0c08458884f0b5c21345f59e7227722ecc73b1426265a237c1c708dd04be314812f0a950a6e3148015053502d605a896b015e2262264c4e30991029e05387108b5b39043b189b88b2f10f400b458f8a523f0a050c0a1035d15ee34182c30af5162e513839d114d15ee46382b51179159e3a98eec89cb0eec69142c5858a24dc15e8922846f08dc20284031285136e2b4857b02a1132624986bd03d112e61ad8fd48937126c46e42fb825a0bea24dc40307ee2392244c4db0eaa24dc15b892c80b3264c02c44878bd2145a242c9c913890886108822088ef33c41f28cf8882f176419743b5876a191a208c49b1b3502d605a80b31115097e29a80e904bd0e9671f8b6285fb12c46c041198232341a162c2c3056a24b2098c13108ed0afe53383348567126426e4283885e16b41c286fd03261b9420b412784ae049a12dcd2517c20fb41f784b9188908a67878ee48337095c1c5418d874e228202cc05914c20afc548413982721b1c54482bf14b9058e2b68581049104e636382c5056e29ba096c3a3072a230208cc3a30be5041e52888b481ff2a141ce889080fb0b1453640599326267a02bc507071d014e0d1819a801b014c2d4800d091203f402b805300fa3fb42908ff106520cac7c884990d1e1a446f18ce109ae3cbc2c7405780a601f424c8d9a80a70164149805700a501de5878aef165e131457d405780b20c9c08c4053801a02ac04580590506014c24480fd01fe01dc02680570082041c2d185a7002a0cb4055808b0b3a0c7c39286d1090a135c09c82b31a32139479786710b7614ec61c4107818e1a843834053801a010402c848901fe03f403b80570156022c2bc804d025a168c2bb856700a60054150868f0cfa041a096c0ab0116005439641198aee1cf2083cf2f082102261f2818c80af003402080570112046419680fd01fe0784083825b1b1a026c23980290452058c7fc80c6823303f407f8057142a01045f0827514ce07841bd81af023200a202cc2fd00b204b4006848901fa03fc03b8327008200546b38421009a0e92210c2a11ff10e9628b8dcd018e0e3404d83a50dee3aa21d2c5171f6a0e942648cc11cfa32b41ab8934874b252c2048e7485fb04b416c800d091203f407f807700820e94015895a825b121c02c8327053e1a6c006848901fa01dc0968dcd071a0a7c34d8d0713f210847da412d853e0b7400680fd008204b417e4487853e0b74006848901fa03fc03b8041074b078413a848682e318243954141874a341a08ec3951465016602c807702820b640158d6704fa11f400a895b001a03f407f8041023a00840b881d70d1a14567978914823b0054006804d008204f401482e50136135c08e44e59cfa139223ec04d0a2d119e4c886991871050602c80770a2a003407f804d002a0a7c16e800d008205c4063870705ca026404d814104f20ab402984d708ce339c23e8cc1046a31c2233cc891a06119a08ecf2f0239041e0f08275020d145600680fd00820a7c16e801505f912f629384bc80b3003402080588913122400643778b2e19d41b283771821144e24e84570bc2144a1a4c46d069113c6769847b1ffd119e4a08aa508022ab21bac3751766119c64d437589e20dcc1ba8bbc89e332fc1bb8bb889030f541e48c0486fb18ac1be446d89e21ada218c4f10a620bda209c04303210f9e6a8860f119d0ed61d183a1113d09562098f0504a90d361c6838b1d0e06740d5888e856713dc27986ae82031c045ff4075910a0e9c4a040538a2a145a006c00d0df60c9c0298f5b00ea1cc408082b3014e17d2159c00d0df60c9c0298f5b00ea1cc40808043056636ac23583b51d0e0d32159c57900190406398805502010036080873100aa1cc437d83270656040400682b307ce1fac77a83a10b150ace02987310df60c9c1f387eb0566096a1f3c46d07cd014e37d804307520404193832b0e62022402b8053002a1b9c02a901b0e7a0ed6235830b044e1fac208405580aa0ed42188bbc876b0dc41ab8bb480ab2edc6548365196d014e08086fb064e0cac00687310086022402a805700a612041d483b488630d6465743b5876a377c21843b5948a00541da82d30d360fbc1f9834b053e0f642fc8f950afe36cc0ab448186162544240840d1f6a377c6a843a58be60e9455f473d8af22912398c6fb064e0cac24f8a45001a00fe2bf8516806f00fc01b412b98be04ac5d34711a0360f9a386cf2508191b2e36583168e03))) (q (ReplayFast.packedGroup 6 0x3afa034c00900d2331221ac20d001900161e98177000910ae3078e2c875318441d4434d87ce0c641a643638bce178c2b982f509b90d1e0d2815b068d094e06980d50195068631481a0819712e406585091301032e25388eb0682223423c8973038a032c4bf8f8f0d621c14311836308560ff4184897b12ee04dc18c843512ea235c4be40cb885611e44b98363094e23ac1a0888d0c4a094c18480cb12ee12dc4c0897508f225cc270847e896f0ff47e9897a88f3129c47584791e2d128e09d8ffd07610d8e25388eb06c625ec1fe84b686c7129c4758363097204dc21a842b00ce053c0e989730e1615fc5234363894e23ac215813700ce0d044468311063225dc0a781d312e634cc38586b10caa1b7c2518363070514262bc84b992f2129c4758403096f0a644c044a78812260420284a68967051400644a78af225e2242c71f0d62195436f8f0301ed0d8e1b1897488ff15c44c1442b885625d223cc2910ec5005e2f8801688570e841d1897f009a223220bc3411c06003408242af808e29d41578203047208ec5d443e98682003408443c9882e0cda177c1db097100e601b80388393072417743a59e0e14c429682f686cb02146fc41ff9d2e1a840ff40ff834a03fa1afce4b007d08a61148484856b18741af4227856a119a111c227044613dc77c4277836a09dc2ee435f8c4229221a9c4d70ea50cc61608a8285e7196c6448c8306ce323215dc409137901860308142856f014c215805305e50ad61cd82b70576263415a899885770aec1608a5a8647282c5124321808e051c1bb431f87d212dc2af859a851738dc15340478516011a182c23f16c90ade50d8977056e283a122cd1904890bf62ff860685ab309464182d51c7d0b165fe8c251906017463b42af8ebe2f1a130c6010bee144a12fc4e304c109161578150823b18341d0811c83fb38fc61a40ff8356046c1d8407d86ce327a02cc0ff00b21a5c1fe839d00fa26c20f1c5091869011e5c28b8306ca2d6201fc04701e6084c01e8245051e0a5c01f808709fa19c4196403d808e03cc109820d048a07f40f18201002a0a5c01e825904be2ffc1e983cb19363b2c64c425f87920f542ef900f180909663b88c96807b14e40fe825f04b200f42b58e1c82fb05f4613848f193907f6293859083c714e4122804701e608341098201078e0cb418f825f078e14e4100801504b20f1c2b6803d893a3f240a881e30bbe137c0fe8e3f007a0b1471f8f9a858b404c60e413f80420edc09f425f996a315464b8c2d094e05f4342809084b330cc71f8c9c848b011c14b80f3048a184c0234245808e0a5c122804701e6020403d8213010e09643898569122a127400a8ecf0b9e0c8c7e480d31a521caa12cc04701e6084c1964245808e03cc03d8213048a0cb428b862d0cd9091602380f300f6084c1968081010e15b424e8015163a146468383231f92009c061835e846703140c185d4844b1d3c58d41f383e6395a079c015008e127412c856b06623f242bf8297052a10340798319033503ce00a8047048a127412c85e50bc215ac16284e906623f242f483e701e6097c11240f381e608ca162c76702a2084410a42598a2e091602384d9066d07f664184b318c906de1d28b72808f011c2d48047053211e2054cdc303fa0962023c0a90bd206dc0238533001906de02386988153145c023c015093a011c30485290a4e150410c855d066e00346ba8f66808f011c314856b0a9a131c1824047808e0034148807f00f2053424e8015163a387428c874903c63f24069835f059234642ec85ba808f005419b84c70a860bf424e8e1d0b063f2419780471c3a078c0f785191a3200540548281036e27e416a8ce908fe159c48a8353058a353c5bb40a989d60a7c75f8df71ae6115c33486410489011e70e81e30a32005416c8db30a6e115c062832107d2011c05483e085fb12740f582fd161e18f2389c6290cdb3e142a6466986b6166c33445378e86387416c827d0cd90bf60f58b0f09de115c13b82fc8a6714dc24e80151d9e1d242e78fc90e26062c2994749829a02ac04587488ee30f54601476f80f2105236ac3fd1199109e10881fe8153109c228805301520a8436a476d887a10fc4b8476b8e0e046a388c14716e109463888cb281d709440754761828e01c23a5c39d07fa2a4a398c31b0d211a3e1ef8ec881531adc0544261845a098218ec0150d1d039e073831c8b2b165439844e5888e13921bec2d906f91a9e3a587608c1f09fc30741e383c61a9a167c609059d077e0e681de8e37389438d42ed893a0bb2154c2a90a911a2e1f8840c8ce30c6433888e708061aea338c9510d16147c33884050806253235dc8df074e1aea3b3c497099605423b1c40911d519c64a3840915650cc62658331097608522d7cf291df508ce3388c890b5e39fc1194755856a263a112c25d044a06946c14753985a306c64b45d98bb2339a23cc00d066d0fae1f581ae84bf083c106833680af015c12f4115822a11e2315c2331911028631580a11fb11d260a5807f0ba9045608a83a3115d1d1e01282491a2d1cfe216895e8e7b01fc39dc0790051182e2fc860a8c7718ec19b4731863e0fb2054c15d01510d3e010811b07760d3a396c1a50e320e3235ac38f14ce1ad2395c3b104ae1b3a392c3590ed11c465bd80ef177117366428c4f1916) (q (ReplayFast.packedGroup 6 0x8820edc07704c1075e03b846c836b01dc1a441af80ee07e202fc07700bd067e03b86ae803f01dc00f417f80ee115a0bec07706f505de03b835a82d301dc5a4416380ee1baa09ac0770269053603b82f4826701dc0ed412580ee075a08fc0770369043603b81ae81c3399c1d98ec4819301dc00a826709b50286070831c81231d5c048409f838a147c067848501990246065808d881e0c8a020c56b0afa0542012cdbf00b234aa005c74d01aa0c52002cfb500160094660800506e201042484005800a002c0128c331cfa0324046855707aa07c2046c00b16fa08041938ca5000a009473e8c3318b203240068fb50a920d0404688a7073e28b2046c19f007612a40ee86cc804b01dc002800b18e231641008b7d001a052c0a68015004a32740218327093e32947da808d0ed232b413c80a100f236ac0b4806f1a7a0aa2046c07716fa002c0128c9d1f6a08040068043064e329424f800518e231640a5814d068236ac2ea84910e4a0dbc656859900de1114050402584022df4006834105fe00fa005c041092202342ab800b06d63ed2005c0050082034c046820116fa00340a280c900821244012855702fa00d418386c10c9e19840058fb2811b02340994025819201042488035000a00945be83c707aa0f4c2ab85990942010c193817f061e3ed402a87eb096a14ec2648176808301dc5be8041040200341a083d8804b312c1028c1e800b0324012803b0009009603b802513d208045be800d0682027c064814d1866024473c810d09220adc0b99001019504365be8041019208040068015028a01e4014810d023e13c42ab411f9cc204ca048c20109160a6c61a400580ee047c01289e904022df40068341013e081404880050536067a048c23b1cf23302002c11f040a27a4064820116fa00340a281e90ce619ec31b865f0d7e00142cc809100860c9c25083df061e32946568d8b1f690246064855707aa024208fc077004a27a41008b7d001a0d0404f80c9183a316401d848f024a07a433d865f023e043c6264125847639e462d411f8192307401d820116fa00340a28005024a047c2cc83d50d7a3984628402584022df40068299004a04ce2cc845b1f69009672b8015004a14ac04681630192155c1ea820116fa00341a086bb1f6902362098b7c804b01dc1008b7d001a0d0404f801504ba0694046854d0bee179c1588025008612841ef81330b05009612e802513d1023612e81a513d208fc711802509420f7c046423f96fa006c12e8201001a0a4472b89e90682053400a8025008605fc730842120023ed47948466804b08045be800d0192155c1ea817d028a36642e4810d02e600940208490819303246044225823610945e9421f80ee17520d6c1cb0591000e15184930ba6138c16686a30d4a1a0433c821f000607a20d3c085064e00fa06ccf2f01ba03640d29016833f124c2478cc082ef30d4615835709050396249863881570fe4680408b810a042203bcb0f15f601dc10280ab165d01de0458afb00ee0394597848f15de2c640878b1b034e101c56a855302ee067a0d3cb1b01162bec5778b190076039459781e70cf6197c247810f198a001417c819f9656398456b40e595de022c0d682db033e069c16c8b1b1ff20cac564814f028e12242bf80e51c96398417e40e58d4e2b5c045819f034e3fe4189407795de022c0cf81a700ee16a458d8ff906562b240d682db033e0b640a7814711ed02ae045832b01c9022e04582db033e069c16f8b1b162a383c7208b3315ae08fc253408b842e067c0d3808b044a02ac253c1850627032c17cc4a715dd08ae115823b045a2fe2115cbf3046a2f9a099c47b026608ac17c825d034a0c4a077cbbd01de32da1ebc04d068224121b3c36707ad13c61ea8d9889d714ac14080a8898705cc5db44b98e020a7a25bc0590245129e0b98b1a8753141c7eb8d7a8107020c1d443d98752030a13ac2750de50ade35b82b6806700cc5f7802f16cd0656344869303290c165aa830516d100b6027802c838305440e084570bd50cf619e83d91b56004400984f084bf124c12f411d823a0134216429b82421c6a09fc013027d03ae02c829a80730bfc01c405b80b603aa1faceef024301340904283874e0a0a172c04105c90e5600a874686ff153402c854a816b02d40658f13112d05661d083951365048604284ef1f223b5c2e740b981ba0c72047c1cb07e901be24f8158806700c401d8b5e801700d405c817300160482016c08f005a03bc019806e84a7062c12943158316032a019c6c30c6e013c1bf80330629125e2bd88b288f316ac21e873e88b3084c00643d187aa0f44603415b8396005434a8cf70e7a35ca04cc1cb002a06240c58d730132056c020873a885b162c1d1839511510fae21685c085df0fac0da4287810a0cda13cc4ed0aa9096e0d585d5008237da02cc4d900b106862918459018904662df8a4e807b00f40d04059807a150c2a08479092e13ac286805907ba0bba02cc479064a135402c869b07de40c42614059892e13bc02684790656150c01e8457098e135423d859b1a3209e412d832509da40bc28684a7054e0f1c02686c5023217341438b5300b1129e069862b018a2d4c08c4497898e00f42a18541092e005431e447f8cea0fb223cc04d007d0b7627585b8807b135426c82dd05b2013401e829f0656) (ReplayFast.packedGroup 6 0x65c34f82aa8013336c33d80090b0d03ce0798516833f016437c4189839e06220c8c1a504b905ae00a856d0b0208620a4c1cd1c66005409e818a81c33e1c75040cf92221404066892f058e11040a48e16819b033c4d383fd0199033e06680cf02d61ae2067c0cf052223c2067c409019b1e7c4d6819f1356033447881c307fe10144d389a50322033c38e8705036a3f02067c1bf135a067c06688f107fe269c20289a5019e15d43cf8191035e25ac2c689ab0c4214fc25f857101c21c2c4cb8289036106fe06780cd11e20ffc4d3819f1356147428f8682836302142c68f5917c22df20c8c3a50175033e4d68191033e26ac44989ad019a23c41ff89a70b1a10144d2879f00d606fc4d180cf070a05dc0d841bf819a23c4035819f13560e9c4d683ff134e163420289a503861e7c7c38f55130e0eac1d981bf13522614141853505de26ba0dac1770b1a06c62b880e082ef11a423582f682af09ac78340e18852055c07083b30b2a0b5a066c9ad033e26ac0d88997019a05dc4d341b1853a26b20cfc19f052626b20cfc19f134626b429484b701f1067e0cf81af852e26b20cfc04d1126033c1ce89970c4a25ac6f388f102d6269c4d6817787ee05da0c8c29712d505de2bc89a482d7265c0bb8997032226b40cf816a8323265c2ce81910c3e0d0444981c5049a1ab43918e370dc606862c2859e82ef0d044498015026e019c03f817713461cdc7288319135a182420189a502761c3a0cfc1370f3e053c6fb8d7303a6265c0d7870b085206844d281d10b12100c2de8d1d077a26b4103819e835f0d044498137073a377c4d141a1826e10a470d857f02ad06464d6861f0682224c0e2824d0d621b7c38283110632268c0bb83830362019c2018339085226946b9857f0606055a0b5c9ab019b04dc1a0889302d60c4406687371345033655186e10d6603320bbc1c5019e0e74184873504e217bc32889ad0db238c40b541758d1e17a470e416386ba100c1fb8aa682b30d041da4143809a03ca09ac3d107a62ffa084cd751e7d03f65ae8b5504762d5a079c003018903a6075861481b730946418bfd0c86322a05dc1590bf90286115822d079e31d200ec0150431000e050801d0afe02ec001800d01b6392c079403d8bc2179401e823e81b7036c81b8e2f0142000c00680bb0afe15f42b9856b002a370414f827b01d217ac0e0877d09620b6a074c0db206e38bc05085730006370414f827b1e9615fc00e862912363cbc6bd80e881d72fa4605823b17f903a635a83e70ec9036e0508003017615fc2b9801d1b82179c2f181830302148c14f80db1e56103206dc25503b9000e05d857f003a0d7c7a58281075e072c0a280bb0afe02840b780db0bce40dc3328e3302fa406400189b91d7211cc6c68b5281b73d2c1d781cb028a02ec2bf816f01b63e747178665035e16b4001cf2f01d203ac6178c8b197631f40018c6c81d73cbc08480eb17d2309460f80fd184504266058c91190231cc07ec3cd05462842075c49301d62fec5fe800317ed03ae08882f881d330c465c8cbf18de323412f8c7e81b702ec00e82810142072c2b9857f1e9606042f1813504b6058c2978dd701b33cbc15340bb82b602ec2f4818a817715cc3a6887481430a54050857310e9028605085e9031602ec050849d0bd2007433280d91e9e1be4373862a81b302842f2801500b209b42a640bb81423d2c80240a18afe028405d80d901d61c8206cc2950ae6246c05080bb003a1d947a58f2f0cca35ec37340a1852a112c05085730e9a246a050c01d0bc6060414a80bb0892179c69480a101b219f42b9844b1f4d03660c0818301d21b440f981f105520182050c57d003a34a42918e610176179c2f1811f02ee112414a80151aaa036406d8d7d02e213ec124860b0142050a06dc6e91ddd0366730820109b20f9c1a940bb852a007400a80bb093212ac2b585730afe09b406c815109e60f9c6358c89196e08d448d40bb802a02ec06cc56b0afa095a05dcf9d017617ec3048295089206d43a680550ae624d205dc5fb0c1200746e08f9d085211242258e611a5206d480c85c707ce02ec26b874481770f9c37b407d817632dc03e8cbe817702ec64b836d193502ee1b48454812701640ba408b835608ca00ec417003a022c07e80db017a06440ef401d811602f408481a1002a092c05d8c97003a32a41a584f50aa2112427280d9196e2f34659837314510076084831318d6139c0498c7b185a300c00e8c888627022c06e8f4b1bad022e0e6808a834307341b24109839a0d940e68417017a021408e810901b2005412585e91c65050e0a181a0861f074c3ad43078166032a133c2671fc23b62169c2d31b550bfe6fb839084ab19ac12a418982be062217ec603083a1b3a00cc00f00321dba17cc03b0b4a07a217ac1cb06822d4c03c807f043e06b20adc69502ba056a177c627050a047a170c33514ce001216fc20109650b6e67e833285b3036408442c185c228741608754859b140429e428b8516246a124c211084e054412484fa8107117c0188ec680ef01dc041427580ee09d20e0c07703810b2603b8604856f01dc79342a980ee0bba0d0c0770341096e03b825a84ef01dc1b1426780ee11fa130c07704ed05d603b8174846701dc119423f80ee1a32110c0770df507e603b872e83e301dc33141dd80ee)))) (q (q (ReplayFast.packedGroup 6 0x57c47f81d50a02145c13a8085171103c60ea80e080470754060894500a22504488802301c301441b2894a81ab140448840d181822514064c2c3122103062b9805f8afe08da028c05f0192135411b8d0700b2030447f863104fa15fc490805101a2348449c40d189aa250c30e804d110a071c02f839d08ba1bf43448f1901a2247a064c0c111fe017c318804d110a071c0648939073a0a4c13e89431a0e08dc490861d0afe014422e86fd0d123c646df891e8193013439c804b007d0306147805f925e34cc35887050c4a03240268885038a0354683823700be014422e846301820c64025832c80a31dcc23c83b30b2a1604028405f81aa08dc3b982a50192035468386290ee6151c314850f0a1a178402f40d5925e34cc358870501aa16dc2b88773125e34cc358870501aa16dc1e2894501c210a474d8479077205843b983c50c5a03242a38b1d05d9038631686ab0de224bc064854509fa2444161821a81ab24bc312804d110a07143b980e101aa11741ce89390a523c1a070c58d0c5a0a142b1856f0432047a06ac773128a11e421c893b0aea0ecc2ca8050819313544978625009a22143b989431a661ab439184c7099a035449c839d0e16341c11b80c900a311e40288e9a8193131c25f81a1019103564a184d901c20a7a04bcd2905c901b612b8fcc80d322e41d38a56809703e403480ed02ea012c07980d503160332025c05901e201a4076800701fa01b406280450c7e0fd42918003012e2c746e18e211d1201c4230856700960b8a036c069000e03f402c900d01f2127c0838327148a0f741f680ed0e9601b2083c069000e03e40ba845b04a101c60fd807081fb016407c8015093e14a42a686291be214640378027205e3f3c193819d02c6341c186841481f3005424f80f90c5a016413740f9893e03e467e84870b9e094a07cc5710a2d039636a88d080d301a424f85170b9e000c05488a7018a034a056c197042902a624f8517010a04142bf8cfc80d3013400a849f00d204a446882951e5901a602680ad11a6127c03785191c3a2c7427484ef00b214e4034804d11320054003900d000a048c70681eb0d6a234417d88c905ce1aa43448403049e232c083830d01520e5409f82811a0d02b602688990c5201640788005114a08445338df3066902ae07e8305047a08e45c040a589e613dc099408383561b6a01bc4c7036500a61d8802901061b3a01ac037173200d45f540898026003c14a8f96810702940864071800a226a034ca2d009a229a028c2d71add013e027832b009602142a48048809f0c9c021801500a201e4027838d072214b438c82c8809f005461d805100860ec40d581a5010e0c9c743832b009e001430d86b508e60d3a027c04b06562aec2a48c3b010a0c9c028808700f201a400a80430616013c50083fd13ed01a674380f9000e0a341da81f700090146021801518760cac193805100e20ec402580f90616013c0428abb00d234a435b4071871a10c41c84069818a1d3432640518656012c2a48015008630ec193830b009e02140a08006809f3f4413583b70e1d012e61d83dd082600540218327009600cc195900d037e0fb45278007190e32146468089191500ce29480328097021419381c100930f9c00340339c8e40bc387806f09da046438c83bb0e4d001e616804f006632d40ee84a118062c9463d810f00a231540f0807101562de41048069028e117c37783cb010619cc33d8cb119421a04085864919fa157425d8a6717c20cfc0398bb702a2090c1348007009601240dc80af02e6137c10e826304ca16d40a940ab98f601c461d81dc80e3300c616810f009e07741e383dd196201a4193800d19420514753865d1d2901a66168033196a300c5bc820904e5014663d8c03006632d401d820503ce19ec32480510ec22de2028cc03006632d4262803b040a079c3398637009e0774193800d194205140558316809f00cc65a81dd180608040278c55185a085401d8327194231ec0f384c50ce618dc18b84010155013e0278201006632d40ee84a1180630b401d848f041a2de40a38c8903ce19ec324833f00e601a467e84c2809f013c0198c0316f2051c0ee83dd196204441e38201196a35a4616404f83ba0c9c10681dd07ba0f1c362403383ba300c2d4832b185a2de401981d9028e01441928ca105e2013c038841100b231ec65b810f09261d940f482f91f5219cc33d86350cbe02b474a8bb707a63984659407183ba0cac5bc80511806051c6168c5501ca024c65b4051980607741958b79028e30b42d48201041e136462a807101ca191465b86371a76076c7408ca1062e01441f18cb10aba0f741a1868f0782059408b822483bb077412c8c97180630b463d805d05be38fa0eecc0316f2051c12c8c97185a017463d4095812a2872058c0b1060d074e0e083e683a310b42c78114839f04dc70d414d8b960532028c0510b8a0cfa083c8b7020d070613c8fad071506fe2a480f1083e108c0d28d130cdd06d61f589e1087a27fa0d8c2c30ace0e8c24b41af93ea17d204ac2c10129065e2f282608323000c28b411b8ca6259a05fc5d91919028e64f8bff18f2309c6248bb280371364006852b00361d0402c9003009a00546958629099a131c03f80bf075a028c1e140bf80fe008405f8707023610ac0c840bf813202fc005415382a6) (q (ReplayFast.packedGroup 6 0x13541928059003600f2016c04d006a031425f802c807b16841454035806a016400d84d5000e04746908df1122900d602c801b006a014c02681ab0032030c04e8fcf006f0474003403596a6072c0ad817d02b60134774401b9e5e1d3400d89b91bc614ac026854b1a0a031200dcf2f0e9a1364026852509f2050c00d854f000e152c35a863100b603ac0628eef05f605bc68281f1008a06c463b8c83191a043c1b3401b8e9a3cbc04d804d0036088c062401b8036347c0ce8e1f0a4a3cbc05284d90b42020c25c402d805a04bc01684990b52002c383874d087600d42b68a290902040201ac4cf0b4210ec24c85a909b2002c38380350e9a005429c801d1faa047c1e38631006e042426f8915028a028c08981e2805b00fc24e802d0bd2145c0ba862d0a32168c0bf402d805a00f4003804b06de0d545dd81a9195900f60038325012a01640e9402d997a0cac5bd8007064a328c04a8059002a067c28b803d1956000c01680c5177100b61ac802c807b16a4100803d00b2144201fc03f012b0254042804d01520cda04ac47d0b520214090804d01da000c2f482210afe367c1478201041e02541298c2516e2313c72588690cb60b541808c82812b361c2018094813f047419880ba811f023c51e809f07ee28e204fc57914923334047c0cf011e28e42b98f14811f033c00180af016224640678341115e032c0478445148628b408a80d10b1a0ad480387030a3603d4033830f013e2882068c0cb016224641a088af019e023c08a8a2d088a290c05781c7026e0fcc18880d11ca228ca047c0cb015e02c448c8341115e03140478bb8815f033c00180ae819f02c448c8a4b019e10a42208439085e032c51c80d51485033e0588919013e0a4451040b1828a101451c85791de902be7a280ca813f027c51e83ff12320d0408a870a813f005404f8a491dea100c1a0813714721c2c2d783190946377a04fc09f1472101414c8918813f0054385809f09a2055c08e409f822a021419a83190239023e05880af1459015e02b800313ea10f40478057085206d40b08ef1013e280c0678909081215e401540cf81aa27ec1fe82cb0055027e04f890901aa27ec1fe82990055027e45181450dae05144ec86c9076616347aa809f13d9023e02b8341035e06d421e87c912121024364802b076635bc2ca80cf05ad015e3b6843f086e015c2b888e880af10fc1a0888b0746001a02ac409005500a67f885928033026403f81cb1ae6061403f8fdb0396053c04482991bee004400c82810682011401f87290052000c2268fd71d720362014c1cb00fe3f6c00c8045005210a414882991ae637dc0088145078e111c22580550e160e8c1e482fd05622834162405580aa071c04783fd151e29fc02b8a90811f071c53d8a8b151a015e1d185b10a0a165a02acf49144500a603f82911fb60a641a080291185006600a80188053072c00a801905320d04014849b026e0bd2014c029052a0a0414c81cb0682023c7ed8df701ca015c24380d71d1a1fac6bd805481af111c7978507013618fc39483c91cae3d4c3674057868200a40478fdb1ae637dc22382950502005406b830d007e16041e480391f9e015c1a88f2e81af0a640478fdb052a35cc6fb8b530522072c00a8231035a02747e78ff90791023e0a582f480530a640e58341002a22c420183fd115622b47ed813700f201fc04784290e16047408a8529063204ec014408f80fe01e40e58341002a087c04740d582c2073a068c33b02aa034411784190bde1bd436e838081a317b42f88e5d200d033e2388176813f0e5c04f408d8ea20232064c1a304e902860d180c8807311a40504035807200d2064c15d068d030600a8244814311d439840579d0e2f8402b40518142335a015c9c7005601443728a0512de0304500804d114203242378e13032610cc37f40c180a22814015896f138e0b1c39989e480a3271c015896f00a210fc4f2405180a22804015896f037a0304450818d015e358c1cc86ff0e06275c333851b052203dc483819302f615fc4f940c180a22804015896f06820304384840b073627e401189ea81831acc6ed8d6713ad014602688a1005625bc4e389e5074610fc1cc89d70522241c2bf840513e500ae01589d7138e01444508003140a0b0c06740518056275c4e380c1000628141618e391a6d00ae01589e500a228041d089c70a0a0a4448381c3068a17c42cb40cf88862792064c0c111420e8c4f240c1809a28041d089e480eb18645e840519c4201344508003140a27941d184e113ad00ae0018a048047037c04283191bc2377c1978dcd1df9005e02889410182251400b80cf01822514028894101aa005c49780c1128a0324028802300ea22140608945002e24bc4a086171ba6342435585f10de2175a011c1cd01c2005c49780c1128a03446e986ab0de2072402889410c2e3c447c64017922203044a280511282008c4428e01019a140400b8925057a16cc6c2842905a211e200bc9110182251402889410046221470080cd002e10a40c44017922203044a280511282008c44281c700ea140400b82cc80470a3c01580f111fe03044a280511282244448f87150e2e1a24011893901ae34fc13e89208047008c06680f1122203044a280511282247c34e892502be0adc01180cd01e22444060894500a2250448f869d124a) (ReplayFast.packedGroup 6 0x245428189b918b630d464f8c0b004a2dfa010c2af008e0c841bb8a75022605e40f282030255004e00485a9051e00140168ff10a4a0ba2004c0310ad6004c01880290b521164002812f001210341f88f551eba0122004c5a900620014014812f0026116400885f90c0212b40fc820104fe00242cd80210632027c0034021865e3f441f78e5312a23d743a68f29000d004e01885a9093200a422c8015000a15741c3840d025e195c79580131c5e0c7c1978e53067a105c01e834d000d004e2d48005005200c42ae840d093204bc32b8f2b053e116400a801307e606ac7ae8691007d004e2ae85a9000a00a4206801f00220c9400983bf09ae3ffc03e4013a032113c0098021018e0dd2018c01b093216a401485830ab2156c748806308b2004400284dd0402002409c82b103461a2a004cbfd191630946488b71079600c40044029805200cc0208499041e15b405c84591c9219f408240298b520a7c22c80150932006c01480328083006c0198041099612642d48657078e1164008857f0182024416a832507ba1732020c4990b52116400a829f00533d740144033803e004400280c500660f7c0054033800a0044062843a805b005424c840d0c1600cc020856b005900ce24c85831d22148424683f0805b12bc255837d0e19007e2d48237003e12bc1948017002216a4002802d00660acc285804d092a01ac05b80c5015500ce00f83c7064a0ca400b8201000a06dc0a380e8805b00b400f831900360122016c01f0632005c2d4804d000e10240dd401f8b52017c00a85a90932007c748826707f5007e2d48499005a3a7400f402d805a004406680150b52001424c83e1061a341c2ca83ed07de0b4c30081a306c20ac401985a1056500ce14780be805b0f7c00fc459065d00460028011003e136410986770e9a0454003401f8022062c2d4801b093200d429082770c760f7c2c14011805a083c26c8201000a007c00880bd008a00cc01f80071cae0454179822319f500ce0168213003e011419780bd0022083c2d48005007e0c6472b8089044607c4797838909ae02da00fc02d00060a3c13f820f0426136410080150b52001424c8033065e010c0c081830e0e007c02583c9009e3d743b5813c809f022c61f81830302000c00a81251dfe063c26b856701b5012e0c18015063203fc73d81f11a520182021c0030402005433280fb187e012407386cf0542180c12b82b10ada0bcc03e8053057100fe26c80488067083c10984d9002a12641928e531cc215b481b86650d2201940a48048805b16a424c801b006a137431d80451cc2028400a90371de200a414f402787d23d747248560804b080c71f83cf00a100766708102801f2afc27f8ac108122562002c00f0006001401985d0800b010c00780031c3a00fc24f801d163a1464002827f004e00940698036804b009400a800503fe3a040164027808600fc026863f004e074400340278086001401f8025009a1184171800f0006127c28c863f004e2c7400a82dd1d120a3c0258007025a06c40274025807e00940028043001e000c24f8b1d1c3a17440f7841b041a06940ce865902ea061a012d0030085003e002828f007e003c021804d018a127c00284d9201a00941718e8100f6020425e85d101a6032c00a804f011a059c1234025800a09fc0218005041a00fc00784d900de0134062849f0ba2001c19a8e97071e01a2007c03f0086127c002857f0c5236ac007808105c60dfc0128f708087001c01f809504f2127c00a800507ce145c7678fad05ba0704073838f064a069c0564033893e00fa002c007012600140218033007e127c04a889b000601bc28c8fcf004e06940ce863f0309001601f80550066015c02d8003000a016403786b480b700fc04a8045030608cc064800480af015404a803f00ae18fc03b82e080af062c0194043832200ce04a803f018a015424f801500b6019c02b81a700860a6c522803300d3034c08e40678a52149c08e80710c96034a02bc095007e127c062805b00ae38342a680050c5202d408d8bb080b7114c08a4057857e015602b8055007e229432c806f071e016601f849f023a1744069405780aa2294006803f093e2c742e884ea80ab025401f82790d8d014e1e881351935002624981470012134a01ec2cf02e21d6201ac007010a0f9c1948053007a00d4195843a80a700540168f90807b00f404283e706520054006807b012d00f601a832b007e10ec042801507ce01fc03c8329010e191c7f8872d0592038c03f80c2806b001c0428459010e0ed4307806907ce0ca4743803503da019c25f820b0cfe191c042800708b201fc04383b50c1e01a41f383291d0e00d403c80151fe239cc39682c907620654543840320620edc369403594a60e9c45a402b805600d455e402b806a27c414c8403005500d601e8a03006a227c047805313aa3b8c02a405380a600ac1488f2280ab110c4f14053807a280c30c8035113e071c04789e3076a08a402b80b300ea1bfc34386f100a6090472f85db042e27f44e589ce80a70a4c771403d8ae2364c4828159000d00d601a89d503aa0f5c175862f00a900d61eb8409005600d44fb8341002a278c02b870b157a0e944ed403587fe0f5a016c46b08f613b40cd401b80b2006c00a84d5005a0cac1928007006a0c3408e85290e1e0bfc3764035805a))) (q (ReplayFast.packedGroup 5 0x52007c0051e5e1d3404d8012801b00143a64003800a000c010874c8017002c2818016801700444b140098e222ff2000c00100123302000cc0b0002327c61a800b16fe0f542324001801a002c61a800918c233046058b7f005e079c33d865f0c920cfc039800107a632fc73080ee801b003c005cc0b003600341098cc1003a0c9c6538201086a30d462d803b0016079c25283f90d95002e605801b186a00ec21a8c5b001a084c660801d064e329c1008c8103ce12940b6800b0ce50076605801b193e0f54012401b803605146058c35193e0f5402e8c8080370cac0438327053233046538007004e32ec81883e5003e0044014801d0982006a014c011074e0e8c543401f802200ac1d3801e804f12841ee8a44804b003410081fc8047008c008c0090021004e0098ee88047004c08a4015802a1052010c0130189007e009889c803b004c472401b91c6004e00981cd0039004e0428009000e0d04026801b0042004c00b83a1002a0cd418d802312aa0ff400f896080270084009800708120ffc011802507423aea012c0130682013414b8abe803f0bdc2d185a70aea159400f4023810a00246e4402186820134003894b05760a5c009401b8012105c752828680270084042801300120b82009c0090036021472482ad004200a40098007009a0ea41c7809e80370d040098023053e009c0fa8021082e00b401280291caa006a016c0130042021404880090eb900a6042875c804f03740428e491eba0d040098023053e105c2e1852e804b01347f88de913720662011c417001215e42bb8cfd050d00760028007010a0072009c08503aa001416c8013006d0086026802b000e0e8402680070682276c0118f50803f075c093401d9eba392416c81690239006e003804d044d004e06f80851a6900460028548801f2dfc0a38c0a801718dc7804009801612642d4801b00120a5413b85210b060f7c1e384dd05220d04002800f018a00641c981810c66053477782ac801f0514162815b0e9a028c065811317d205cc5cb400b80120d04002800b01320312004c0130afe004c0078005001205ac174400f80120a3c009856d003e00542d48005093212fc01a865705663fc4257801100420c341ee859513f2009400e800f01fe00e200ec1d500da405400e402580120a3c2d482b3002600841ee859513f20c3400884af0932195c00f80350ada005400284bf03360094007cabf07ce17cc5c4800f08ee0de4098402583aa009a010c5a900120a3c24c80350c7500462d48009051e3fc415984990cae007c01a8013078e004400283db07be165401080a70a29008655f828f13f211447eb80050042) (q (ReplayFast.packedGroup 1 0x2d8a001c00d1e5e026c0098001001e000c075801116c6051c00540118002003c001823b0012002a007c0050e9a0084002874d1e5e026c00781cb0032) (ReplayFast.packedGroup 0 0x1c0118005001a3cbc04d801301d6003c00080030a0a005c00481470476))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21868 : (runProg 6 (evenMask 217) (s21868,get4 s21868 0) p21868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s21868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4364,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5310,Z970,Z970⟩,⟨(R u44 Z2252 44),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u100 Z183 100),Z4724,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5724 u102 102),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2537 113),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R Z400 u88 88),Z4930,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1729,(R (R Z6192 u82 82) u94 94),Z1729,Z1729⟩,Z2768,Z3760⟩,⟨⟨Z706,(R Z5086 u86 86),Z706,Z706⟩,⟨(R Z1998 u47 47),(R Z6837 u94 94),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u122 (R u90 Z3011 90) 122),Z4112⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z5370 u86 86),Z1064,Z1064⟩,⟨Z2343,(R (R Z7195 u82 82) u104 104),Z2343,Z2343⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u65 Z233 65),Z4782,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1447,(R Z5801 u102 102),Z1447,Z1447⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3596⟩,⟨⟨Z481,(R Z4982 u102 102),Z481,Z481⟩,⟨(R u100 Z1800 100),(R (R Z6368 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z2815 63),Z3854⟩,⟨⟨(R u79 Z746 79),Z5147,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u48 Z2044 48),(R Z6915 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 Z3099 122),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u24 24),(R Z5407 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u48 Z2364 48),(R (R Z7265 u82 82) u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3335⟩,⟨⟨(R Z295 u102 102),Z4851,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1514,Z5862,Z1514,Z1514⟩,⟨Z2665,(R (R Z7564 u24 24) u88 88),Z2665,Z2665⟩,Z3641⟩,⟨⟨(R u79 Z557 79),(R Z5026 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1894,Z6536,Z1894,Z1894⟩,Z2886,Z3982⟩,⟨⟨(R u15 Z764 15),(R (R Z5199 u86 86) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2130,(R Z6983 u94 94),Z2130,Z2130⟩,(R u127 Z3162 127),Z4232⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4650,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1248,Z5661,Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R Z7381 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u79 Z340 79),Z4887,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1606,(R Z6076 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z7741 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩,⟨⟨(R u79 Z648 79),Z5054,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1932,(R Z6748 u82 82),Z1932,Z1932⟩,(R u113 Z2955 113),Z4056⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z7020 u104 104),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u122 Z3208 122),(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4434 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z5350 u86 86),Z986,Z986⟩,⟨(R u48 (R u44 Z2261 44) 48),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z188,Z4749,Z188,Z188⟩,⟨(R u92 Z1427 92),Z5737,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2541,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z2541,Z2541⟩,Z3536⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4936,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1737,(R (R Z6208 u82 82) u104 104),Z1737,Z1737⟩,Z2776,Z3764⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5127,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2016,(R Z6867 u104 104),Z2016,Z2016⟩,(R u63 Z3025 63),Z4118⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z5383 u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2348,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2348,Z2348⟩,(R u127 Z3292 127)⟩,⟨⟨Z244,(R Z4791 u86 86),Z244,Z244⟩,⟨Z1470,(R Z5809 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R Z485 u26 26),Z4999,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u100 Z1854 100),(R (R Z6380 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨(R u79 Z750 79),(R Z5160 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2053 u36 36),Z6930,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u122 (R u92 Z3112 92) 122),Z4168⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4600 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1150 u24 24),(R Z5415 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2384,(R (R Z7276 u82 82) u104 104),Z2384,Z2384⟩,Z3357⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4868 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1521 u26 26),(R (R Z5974 u24 24) u88 88),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2680,(R Z7689 u94 94),Z2680,Z2680⟩,Z3647⟩,⟨⟨(R Z586 u28 28),Z5030,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1918 u102 102),Z6616,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2908 u88 88) u104 104),Z4008⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5207 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u44 Z2138 44),Z6992,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3166 127),Z4250⟩⟩,⟨⟨⟨Z146,Z4666,Z146,Z146⟩,⟨Z1341,(R Z5678 u102 102),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R u79 Z346 79),Z4904,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6094,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2727 113),(R Z7752 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨(R u79 Z659 79),Z5062,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1936,(R Z6762 u82 82),Z1936,Z1936⟩,(R u122 Z2997 122),Z4064⟩,⟨⟨(R Z889 u26 26),Z5289,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2229,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2229,Z2229⟩,(R u122 Z3220 122),(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z5356 u86 86),Z1006,Z1006⟩,⟨Z2303,(R Z7129 u74 74),Z2303,Z2303⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z211 1),Z4757,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5752,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2547 49),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u1 Z415 1),(R (R Z4943 u86 86) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,(R (R Z6240 u24 24) u88 88),Z1765,Z1765⟩,(R Z2800 u102 102),Z3799⟩,⟨⟨(R u15 Z728 15),Z5135,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2028 u104 104),(R Z6893 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3056 127),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5389 u86 86) u102 102),Z1083,Z1083⟩,⟨(R u48 Z2352 48),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3299 127)⟩,⟨⟨Z262,(R Z4797 u86 86),Z262,Z262⟩,⟨(R (R Z1496 u89 89) u94 94),Z5820,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u113 Z2624 113),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩,⟨⟨(R u15 Z531 15),Z5005,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6392 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u127 Z2849 127),Z3879⟩,⟨⟨(R u79 Z754 79),Z5166,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2108,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2108,Z2108⟩,(R u63 Z3127 63),Z4184⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4624,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5473 u102 102),Z1167,Z1167⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7310 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3392⟩,⟨⟨(R u15 Z314 15),(R Z4874 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2687 100),(R Z7699 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3663⟩,⟨⟨Z618,Z5039,Z618,Z618⟩,⟨Z1923,(R Z6648 u104 104),Z1923,Z1923⟩,Z2912,Z4038⟩,⟨⟨(R u79 Z789 79),Z5256,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z2147 44),Z6997,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3192,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4682,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1364 u28 28),Z5696,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2529 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩,⟨⟨(R Z374 u24 24),(R Z4912 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7778 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨Z683,Z5072,Z683,Z683⟩,⟨Z1940,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1940,Z1940⟩,(R u122 Z3003 122),Z4080⟩,⟨⟨Z935,Z5295,Z935,Z935⟩,⟨(R Z2238 u108 108),(R (R Z7047 u74 74) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3238 63),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z5364 u86 86) u102 102),Z1025,Z1025⟩,⟨(R Z2319 u47 47),(R Z7161 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u65 Z225 65),(R Z4775 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5796 u102 102),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z7525 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3578⟩,⟨⟨(R u65 Z450 65),(R Z4949 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1796 100),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2804 u86 86) u102 102),Z3829⟩,⟨⟨(R u79 Z742 79),Z5140,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2034,(R Z6907 u82 82),Z2034,Z2034⟩,(R u127 Z3063 127),Z4142⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z5400 u86 86),Z1093,Z1093⟩,⟨(R u48 Z2360 48),(R (R Z7240 u82 82) u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3320⟩,⟨⟨Z272,(R Z4829 u102 102),Z272,Z272⟩,⟨Z1504,Z5835,Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R u79 Z550 79),(R Z5021 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1871,(R Z6428 u89 89),Z1871,Z1871⟩,Z2859,Z3886⟩,⟨⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2115,(R (R Z6955 u24 24) u88 88),Z2115,Z2115⟩,(R u127 Z3151 127),(R Z4192 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4640,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R Z5654 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7317 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z328 79),Z4880,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6050 u89 89),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2692 100),(R Z7728 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3680⟩,⟨⟨Z643,Z5046,Z643,Z643⟩,⟨Z1928,Z6721,Z1928,Z1928⟩,(R u122 (R u113 Z2940 113) 122),Z4052⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5267,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2167,(R Z7009 u104 104),Z2167,Z2167⟩,(R Z3200 u58 58),(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4692,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u92 Z1377 92),(R Z5718 u102 102),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u113 Z2533 113),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R Z378 u24 24),Z4920,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6176 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7819 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩,⟨⟨Z691,(R Z5081 u86 86),Z691,Z691⟩,⟨Z1944,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1944,Z1944⟩,(R u122 (R u90 Z3007 90) 122),Z4096⟩,⟨⟨Z965,Z5301,Z965,Z965⟩,⟨(R u44 Z2245 44),(R Z7080 u74 74),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3249 127),Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4366,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,Z5311,Z973,Z973⟩,⟨(R u48 (R u44 Z2254 44) 48),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u100 Z185 100),Z4732,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5729,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2538 113),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3521⟩,⟨⟨(R Z401 u104 104),Z4931,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1734 u36 36),(R Z6196 u82 82),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2769,Z3761⟩,⟨⟨Z712,(R Z5087 u86 86),Z712,Z712⟩,⟨(R Z1999 u47 47),Z6840,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u122 Z3012 122),Z4113⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4492,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z5371 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2344,(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z237 65),Z4783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1452,(R Z5802 u102 102),Z1452,Z1452⟩,⟨Z2594,(R (R Z7535 u24 24) u88 88),Z2594,Z2594⟩,Z3598⟩,⟨⟨(R Z482 u26 26),Z4991,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1817,(R (R Z6372 u24 24) u88 88),Z1817,Z1817⟩,(R u63 Z2826 63),Z3860⟩,⟨⟨(R u79 Z747 79),(R Z5157 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u48 Z2045 48),Z6917,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u122 (R u92 Z3101 92) 122),Z4158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5409 u86 86),Z1129,Z1129⟩,⟨Z2368,(R Z7268 u82 82),Z2368,Z2368⟩,Z3341⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4853,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1515,(R Z5960 u74 74),Z1515,Z1515⟩,⟨(R Z2670 u36 36),(R (R Z7582 u89 89) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩,⟨⟨Z562,(R Z5027 u102 102),Z562,Z562⟩,⟨Z1896,Z6548,Z1896,Z1896⟩,Z2896,(R Z3986 u86 86)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5201 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2133,(R Z6984 u94 94),Z2133,Z2133⟩,(R u127 Z3163 127),Z4244⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1256 u26 26),Z5662,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2515 49),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u79 Z341 79),Z4891,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6078,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2707 49),Z7742,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3690⟩,⟨⟨(R u79 Z656 79),Z5055,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1933,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1933,Z1933⟩,(R u122 Z2992 122),(R Z4058 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5282 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,Z7025,Z2189,Z2189⟩,(R u122 Z3209 122),(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4438,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5352 u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z194,Z4751,Z194,Z194⟩,⟨(R u92 Z1428 92),Z5738,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u49 Z2542 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4937 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u100 Z1752 100),(R Z6212 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2778,Z3774⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5129 u102 102),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z6884 u74 74) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3037 63),Z4120⟩⟩,⟨⟨⟨Z35,(R Z4518 u102 102),Z35,Z35⟩,⟨Z1075,(R (R Z5384 u86 86) u102 102),Z1075,Z1075⟩,⟨(R u48 Z2349 48),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z247,(R Z4792 u86 86),Z247,Z247⟩,⟨Z1471,(R Z5810 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨Z512,Z5000,Z512,Z512⟩,⟨(R u100 Z1860 100),(R (R Z6386 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z2841 127),Z3873⟩,⟨⟨(R u79 Z751 79),(R Z5162 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,(R (R Z6932 u24 24) u88 88),Z2083,Z2083⟩,Z3124,Z4178⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4616 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),(R Z5416 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2393,(R (R Z7293 u24 24) u88 88),Z2393,Z2393⟩,Z3359⟩,⟨⟨Z300,(R Z4869 u102 102),Z300,Z300⟩,⟨(R Z1522 u26 26),(R (R Z5976 u24 24) u88 88),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u100 Z2683 100),(R Z7691 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3649⟩,⟨⟨(R u92 Z599 92),Z5033,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1919 u102 102),Z6624,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2909 u88 88) u104 104),Z4018⟩,⟨⟨(R u79 Z785 79),Z5247,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u44 Z2140 44),Z6993,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3175,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z158,Z4668,Z158,Z158⟩,⟨Z1355,(R Z5679 u102 102),Z1355,Z1355⟩,⟨(R u113 Z2526 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨Z349,(R Z4905 u86 86),Z349,Z349⟩,⟨(R (R Z1656 u88 88) u94 94),Z6096,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),Z7757,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3703⟩,⟨⟨(R u79 Z660 79),(R Z5064 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,(R u122 (R u90 Z2998 90) 122),Z4072⟩,⟨⟨Z917,Z5290,Z917,Z917⟩,⟨Z2235,(R (R Z7043 u74 74) u82 82),Z2235,Z2235⟩,(R Z3227 u94 94),(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1016 92),(R Z5360 u86 86),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2304,(R Z7131 u74 74),Z2304,Z2304⟩,Z3264⟩,⟨⟨(R u1 Z213 1),(R Z4759 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5790 u102 102),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2548 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3572⟩,⟨⟨(R u1 Z423 1),(R Z4944 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1786 u36 36),Z6256,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2801 u86 86),Z3813⟩,⟨⟨(R u15 Z732 15),Z5136,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,(R Z6899 u74 74),Z2029,Z2029⟩,(R u127 Z3057 127),Z4130⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R Z5394 u86 86),Z1084,Z1084⟩,⟨Z2357,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2357,Z2357⟩,(R Z3316 u112 112)⟩,⟨⟨Z263,(R Z4798 u86 86),Z263,Z263⟩,⟨(R Z1497 u94 94),Z5821,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2632 113),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u79 Z539 79),Z5006,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6394 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u127 Z2850 127),Z3880⟩,⟨⟨(R u79 Z755 79),Z5169,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2110,(R (R Z6949 u24 24) u88 88),Z2110,Z2110⟩,(R u63 Z3128 63),Z4186⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5478 u102 102),Z1168,Z1168⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7312 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3395⟩,⟨⟨(R u15 Z315 15),(R Z4875 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6042,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2689 100),(R Z7706 u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3671⟩,⟨⟨(R u15 Z621 15),Z5040,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1925,Z6660,Z1925,Z1925⟩,(R u49 Z2927 49),Z4044⟩,⟨⟨(R u79 Z790 79),(R Z5259 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z2149 44),Z6999,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3197,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4684,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1366 u28 28),Z5700,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2530 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨Z375,Z4916,Z375,Z375⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6128 u74 74) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7801 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨Z688,(R Z5077 u86 86),Z688,Z688⟩,⟨Z1941,(R (R Z6796 u24 24) u88 88),Z1941,Z1941⟩,(R u122 (R u90 Z3004 90) 122),(R Z4086 u102 102)⟩,⟨⟨Z948,Z5296,Z948,Z948⟩,⟨(R Z2240 u108 108),(R (R Z7051 u74 74) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3241 63),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,(R Z5365 u86 86),Z1045,Z1045⟩,⟨Z2326,(R Z7173 u82 82),Z2326,Z2326⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z226 65),Z4776,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1438 92),(R Z5797 u102 102),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2570 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3579⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4950 u86 86),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u100 Z1797 100),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2805 u86 86) u102 102),Z3830⟩,⟨⟨(R u79 Z743 79),Z5141,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u48 Z2038 48),(R Z6908 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3068,Z4146⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R Z5401 u86 86),Z1094,Z1094⟩,⟨(R u48 Z2361 48),(R (R Z7246 u82 82) u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3323⟩,⟨⟨Z275,Z4838,Z275,Z275⟩,⟨Z1508,Z5841,Z1508,Z1508⟩,⟨(R u113 Z2636 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩,⟨⟨(R u79 Z551 79),(R Z5022 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1873,(R Z6496 u94 94),Z1873,Z1873⟩,Z2871,(R Z3911 u86 86)⟩,⟨⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2116,(R (R Z6956 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3152 127),Z4204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5655,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R (R Z7318 u24 24) u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3413⟩,⟨⟨(R u79 Z331 79),Z4881,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6058 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2693 100),(R Z7730 u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3682⟩,⟨⟨(R u79 Z645 79),Z5048,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1929,Z6723,Z1929,Z1929⟩,(R u122 (R u113 Z2943 113) 122),Z4053⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5277 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u122 Z2168 122),Z7010,(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3201,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4698,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1393 u89 89),(R Z5719 u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R Z379 u24 24),(R Z4921 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2750,Z3756⟩,⟨⟨Z693,(R Z5082 u86 86),Z693,Z693⟩,⟨Z1948,(R (R Z6802 u24 24) u88 88),Z1948,Z1948⟩,(R u122 Z3008 122),Z4098⟩,⟨⟨Z966,Z5302,Z966,Z966⟩,⟨(R u44 Z2246 44),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3250 127),Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5312,Z974,Z974⟩,⟨(R u48 (R u44 Z2255 44) 48),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u100 Z186 100),(R Z4742 u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 Z1425 92),Z5731,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2539 113),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3522⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4934,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1735 u36 36),(R Z6200 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2773,Z3762⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5093 u102 102),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z2001 u47 47),Z6846,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3018,Z4114⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),(R Z5372 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2345,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z2345,Z2345⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z238 65),(R Z4787 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1464,(R Z5804 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3602⟩,⟨⟨(R Z483 u26 26),(R Z4993 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u100 Z1847 100),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z2834 127),Z3861⟩,⟨⟨(R u79 Z748 79),(R Z5158 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2046,(R (R Z6918 u24 24) u88 88),Z2046,Z2046⟩,(R u122 Z3108 122),Z4160⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4552,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z5410 u86 86),Z1141,Z1141⟩,⟨Z2380,(R Z7270 u82 82),Z2380,Z2380⟩,Z3351⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4857,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1516,(R Z5964 u82 82),Z1516,Z1516⟩,⟨(R Z2671 u36 36),(R Z7591 u89 89),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩,⟨⟨Z565,(R Z5028 u102 102),Z565,Z565⟩,⟨Z1913,Z6572,Z1913,Z1913⟩,(R Z2906 u104 104),Z4002⟩,⟨⟨(R u15 Z766 15),(R Z5205 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2134,(R Z6986 u94 94),Z2134,Z2134⟩,(R u127 Z3164 127),Z4246⟩⟩,⟨⟨⟨Z139,Z4656,Z139,Z139⟩,⟨(R Z1259 u26 26),(R Z5673 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3446⟩,⟨⟨(R u79 Z343 79),Z4892,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1629 u28 28),Z6086,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2717 49),Z7744,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3691⟩,⟨⟨(R u79 Z657 79),Z5056,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1934,(R (R Z6753 u82 82) u94 94),Z1934,Z1934⟩,(R u122 Z2994 122),(R Z4060 u86 86)⟩,⟨⟨(R Z885 u26 26),(R Z5283 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u44 Z2191 44),Z7032,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u122 Z3214 122),(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4440,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1004 92),(R (R Z5354 u86 86) u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2295,(R (R Z7119 u74 74) u94 94),Z2295,Z2295⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z200 1),(R Z4752 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1430 92),Z5742,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u49 Z2544 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨Z406,(R Z4939 u86 86),Z406,Z406⟩,⟨(R u100 Z1753 100),(R Z6228 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2781,Z3793⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5130,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z2025 u104 104),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3050 127),Z4122⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4520 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,(R (R Z5387 u86 86) u102 102),Z1081,Z1081⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3295 127)⟩,⟨⟨Z249,(R Z4793 u86 86),Z249,Z249⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z5814 u102 102),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R u15 Z518 15),Z5001,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z6388 u24 24) u88 88),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨(R u79 Z752 79),(R Z5163 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2105,Z6937,Z2105,Z2105⟩,(R u63 Z3125 63),Z4180⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4618 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R Z5417 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z7307 u24 24) u88 88) u89 89),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3370⟩,⟨⟨(R u15 Z308 15),(R Z4870 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1525 u26 26),Z5992,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u100 Z2685 100),(R Z7695 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3651⟩,⟨⟨(R u92 Z608 92),Z5034,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1920 u102 102),(R Z6632 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2910 u88 88) u104 104),Z4024⟩,⟨⟨(R u79 Z786 79),(R Z5249 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2143,(R Z6994 u104 104),Z2143,Z2143⟩,Z3177,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4672,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1356,Z5686,Z1356,Z1356⟩,⟨(R u113 Z2527 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨Z353,Z4909,Z353,Z353⟩,⟨Z1659,(R (R Z6104 u74 74) u82 82),Z1659,Z1659⟩,⟨(R u113 Z2732 113),Z7764,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3706⟩,⟨⟨Z669,Z5066,Z669,Z669⟩,⟨Z1938,(R (R Z6765 u24 24) u88 88),Z1938,Z1938⟩,(R u122 (R u90 Z3001 90) 122),Z4074⟩,⟨⟨Z922,Z5291,Z922,Z922⟩,⟨(R Z2236 u108 108),(R (R Z7044 u74 74) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3232 63),(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5361 u86 86),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2317 u47 47),(R Z7135 u74 74),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨Z218,Z4767,Z218,Z218⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5793 u102 102),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2551 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u1 Z426 1),(R Z4945 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1788 u36 36),(R (R Z6294 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2802 u86 86) u102 102),Z3823⟩,⟨⟨(R u15 Z735 15),Z5137,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u48 Z2032 48),(R Z6901 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u127 Z3061 127),Z4138⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,(R Z5395 u86 86),Z1085,Z1085⟩,⟨Z2358,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2358,Z2358⟩,Z3317⟩,⟨⟨Z267,(R Z4804 u102 102),Z267,Z267⟩,⟨Z1502,Z5825,Z1502,Z1502⟩,⟨(R u113 Z2633 113),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u79 Z543 79),Z5010,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6416 u89 89),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u127 Z2852 127),Z3881⟩,⟨⟨(R u79 Z757 79),Z5173,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2112,(R (R Z6951 u24 24) u88 88),Z2112,Z2112⟩,(R u63 Z3137 63),Z4188⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4630,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,Z5607,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R u15 Z318 15),Z4876,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6044,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2690 100),(R Z7710 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3672⟩,⟨⟨(R u15 Z622 15),Z5044,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1926,(R Z6714 u82 82),Z1926,Z1926⟩,(R u49 Z2930 49),Z4046⟩,⟨⟨(R u79 Z792 79),Z5265,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z2151 44),Z7001,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3198 u58 58),(R (R Z4278 u86 86) u102 102)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4686,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u92 Z1375 92),Z5707,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2531 113),Z7477,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R Z376 u24 24),Z4918,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6132 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z7806,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩,⟨⟨Z689,(R (R Z5079 u86 86) u102 102),Z689,Z689⟩,⟨Z1942,(R (R Z6797 u24 24) u88 88),Z1942,Z1942⟩,(R u122 Z3005 122),(R Z4088 u102 102)⟩,⟨⟨Z960,Z5297,Z960,Z960⟩,⟨Z2241,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2241,Z2241⟩,(R u63 (R Z3247 u47 47) 63),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5366 u86 86),Z1046,Z1046⟩,⟨Z2329,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2329,Z2329⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u65 Z227 65),Z4778,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1439 92),(R Z5799 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z7528 u24 24) u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3589⟩,⟨⟨Z472,(R Z4951 u86 86),Z472,Z472⟩,⟨(R u100 Z1798 100),(R (R Z6362 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2806,Z3831⟩,⟨⟨(R u79 Z744 79),Z5145,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u48 Z2039 48),(R Z6909 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3071,Z4148⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4544,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5405 u86 86),Z1095,Z1095⟩,⟨(R u48 Z2362 48),(R Z7249 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3324⟩,⟨⟨Z284,Z4848,Z284,Z284⟩,⟨Z1509,Z5850,Z1509,Z1509⟩,⟨Z2645,(R (R Z7561 u24 24) u88 88),Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u79 Z555 79),(R Z5023 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1886,(R Z6500 u94 94),Z1886,Z1886⟩,(R Z2883 u24 24),Z3976⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5192,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2121,(R (R Z6957 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3153 127),Z4206⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4646,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5656,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7354,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3417⟩,⟨⟨(R u79 Z334 79),Z4883,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2695,Z7733,Z2695,Z2695⟩,Z3684⟩,⟨⟨(R u79 Z646 79),Z5049,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1930,Z6729,Z1930,Z1930⟩,(R u122 (R u113 Z2946 113) 122),Z4054⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5278 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u122 Z2170 122),Z7012,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R Z3202 u58 58),(R Z4288 u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4704,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5722 u102 102),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2535 113),(R (R (R Z7495 u24 24) u88 88) u89 89),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨Z380,Z4925,Z380,Z380⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2753,Z3758⟩,⟨⟨Z694,(R Z5083 u86 86),Z694,Z694⟩,⟨Z1977,(R (R Z6803 u24 24) u88 88),Z1977,Z1977⟩,(R u122 (R u90 Z3009 90) 122),Z4100⟩,⟨⟨Z967,Z5304,Z967,Z967⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,(R u127 Z3251 127),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4426,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5325 u86 86),Z980,Z980⟩,⟨(R u44 Z2258 44),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u100 Z187 100),Z4745,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u92 Z1426 92),Z5736,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2540 113),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3528⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4935,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1736 u36 36),(R Z6204 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2775,Z3763⟩,⟨⟨(R Z719 u74 74),(R Z5118 u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z2002 u47 47),Z6861,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u63 Z3024 63),Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z5382 u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2347,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2347,Z2347⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4790 u86 86) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1465,(R Z5805 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R Z484 u26 26),Z4996,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u100 Z1848 100),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨(R u79 Z749 79),(R Z5159 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u48 Z2050 48),Z6922,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u122 (R u92 Z3110 92) 122),Z4164⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4596 u102 102),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1142,(R Z5411 u86 86),Z1142,Z1142⟩,⟨Z2381,(R (R Z7274 u82 82) u104 104),Z2381,Z2381⟩,Z3352⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4858,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1520,Z5968,Z1520,Z1520⟩,⟨(R u100 Z2679 100),(R Z7688 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3645⟩,⟨⟨(R u44 Z580 44),Z5029,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1917,(R Z6604 u104 104),Z1917,Z1917⟩,(R Z2907 u88 88),Z4006⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5206 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2136,(R Z6990 u94 94),Z2136,Z2136⟩,(R u127 Z3165 127),Z4248⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R Z1260 u26 26),(R Z5677 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨(R u79 Z344 79),Z4901,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1630 u24 24),Z6090,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z7746,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u79 Z658 79),(R Z5057 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1935,(R (R Z6757 u82 82) u104 104),Z1935,Z1935⟩,(R u122 (R u90 Z2995 90) 122),Z4062⟩,⟨⟨(R Z888 u26 26),(R Z5284 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 Z2193 44),(R (R Z7038 u74 74) u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u122 Z3215 122),(R Z4304 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1005 92),(R Z5355 u86 86),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2300,(R Z7128 u74 74),Z2300,Z2300⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z201 1),Z4756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5745,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2545 49),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3557⟩,⟨⟨(R u1 Z414 1),(R Z4941 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1763 u102 102),(R (R Z6238 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2790,Z3794⟩,⟨⟨(R u15 Z726 15),Z5131,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2027 u104 104),(R Z6891 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3051 127),Z4124⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4522,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5388 u86 86) u102 102),Z1082,Z1082⟩,⟨(R u48 Z2351 48),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3297 127)⟩,⟨⟨Z261,(R Z4796 u86 86),Z261,Z261⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5816 u102 102),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3617⟩,⟨⟨(R u15 Z519 15),(R Z5003 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z6390 u24 24) u88 88),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,(R u127 Z2847 127),Z3875⟩,⟨⟨(R u79 Z753 79),(R Z5164 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2107,Z6940,Z2107,Z2107⟩,(R u63 Z3126 63),Z4182⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4620 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z5463,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3380⟩,⟨⟨(R u15 Z309 15),(R Z4873 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1553,(R Z6030 u74 74),Z1553,Z1553⟩,⟨Z2686,(R Z7697 u94 94),Z2686,Z2686⟩,Z3661⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5036,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1922 u102 102),(R Z6640 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2911 u88 88) u104 104),Z4028⟩,⟨⟨(R u79 Z787 79),Z5255,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2145,Z6995,Z2145,Z2145⟩,Z3186,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4676,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1363 u28 28),Z5692,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2528 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3465⟩,⟨⟨Z366,Z4910,Z366,Z366⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z7774,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3725⟩,⟨⟨Z671,Z5071,Z671,Z671⟩,⟨Z1939,(R (R Z6779 u24 24) u88 88),Z1939,Z1939⟩,(R u122 Z3002 122),Z4078⟩,⟨⟨Z934,Z5292,Z934,Z934⟩,⟨(R Z2237 u108 108),(R (R (R Z7046 u74 74) u82 82) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3234 63),(R Z4312 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4468,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5362 u86 86),Z1023,Z1023⟩,⟨(R Z2318 u47 47),(R Z7150 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z221 65),(R Z4768 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5794 u102 102),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2568 113),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3577⟩,⟨⟨(R u65 Z447 65),(R Z4946 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1789 u36 36),Z6344,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2803 u86 86) u102 102),Z3826⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5139 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2033,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2033,Z2033⟩,(R u127 Z3062 127),Z4140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,(R Z5397 u86 86),Z1086,Z1086⟩,⟨(R u48 Z2359 48),(R (R Z7238 u82 82) u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3318⟩,⟨⟨Z269,Z4805,Z269,Z269⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u79 Z545 79),Z5011,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6420 u89 89),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,Z2855,Z3885⟩,⟨⟨(R u15 Z759 15),Z5177,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2113,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2113,Z2113⟩,(R u63 Z3140 63),(R Z4190 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4638,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R Z5622 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7316 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨(R u15 Z320 15),Z4877,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2691,(R Z7721 u94 94),Z2691,Z2691⟩,Z3675⟩,⟨⟨(R u15 Z634 15),Z5045,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1927,(R Z6720 u94 94),Z1927,Z1927⟩,(R u49 Z2932 49),Z4050⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z2154,Z7007,Z2154,Z2154⟩,(R Z3199 u58 58),(R (R Z4280 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4688,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u92 Z1376 92),(R Z5717 u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2532 113),(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨(R Z377 u24 24),Z4919,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z7813,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨Z690,(R Z5080 u86 86),Z690,Z690⟩,⟨Z1943,(R (R Z6798 u24 24) u88 88),Z1943,Z1943⟩,(R u122 (R u90 Z3006 90) 122),Z4092⟩,⟨⟨Z964,Z5300,Z964,Z964⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,(R u127 Z3248 127),(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4482,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R Z5367 u86 86),Z1048,Z1048⟩,⟨Z2342,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2342,Z2342⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z232 65),Z4781,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1445 92),(R Z5800 u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2573 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3595⟩,⟨⟨(R Z480 u26 26),(R Z4957 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1799 100),(R (R Z6364 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z2814 63),Z3832⟩,⟨⟨(R u79 Z745 79),Z5146,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2040,(R Z6911 u82 82),Z2040,Z2040⟩,(R (R Z3093 u28 28) u58 58),(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z5406 u86 86),Z1096,Z1096⟩,⟨(R u48 Z2363 48),(R Z7255 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3327⟩,⟨⟨(R Z294 u86 86),(R Z4850 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1510,Z5860,Z1510,Z1510⟩,⟨Z2647,(R (R Z7562 u24 24) u88 88),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R u79 Z556 79),(R Z5024 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1893,(R Z6512 u94 94),Z1893,Z1893⟩,(R Z2884 u24 24),Z3978⟩,⟨⟨(R u15 Z763 15),(R Z5197 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,(R Z6982 u94 94),Z2122,Z2122⟩,(R u127 Z3154 127),Z4210⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5660,Z1181,Z1181⟩,⟨(R u49 Z2511 49),Z7360,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u79 Z335 79),Z4886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6070,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z7739,Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u79 Z647 79),Z5050,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1931,(R (R Z6741 u74 74) u104 104),Z1931,Z1931⟩,(R u113 Z2952 113),Z4055⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5279 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u122 Z2179 122),Z7014,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R Z3203 u58 58),(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4706,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5723 u102 102),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2536 113),(R (R (R Z7497 u24 24) u88 88) u89 89),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3508⟩,⟨⟨Z390,(R Z4928 u102 102),Z390,Z390⟩,⟨Z1712,(R (R Z6184 u82 82) u89 89),Z1712,Z1712⟩,Z2767,Z3759⟩,⟨⟨Z695,(R Z5085 u86 86),Z695,Z695⟩,⟨Z1978,(R (R Z6804 u24 24) u88 88),Z1978,Z1978⟩,(R u122 (R u90 Z3010 90) 122),Z4104⟩,⟨⟨Z969,Z5306,Z969,Z969⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,(R u127 Z3252 127),Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21868 ok21868)
