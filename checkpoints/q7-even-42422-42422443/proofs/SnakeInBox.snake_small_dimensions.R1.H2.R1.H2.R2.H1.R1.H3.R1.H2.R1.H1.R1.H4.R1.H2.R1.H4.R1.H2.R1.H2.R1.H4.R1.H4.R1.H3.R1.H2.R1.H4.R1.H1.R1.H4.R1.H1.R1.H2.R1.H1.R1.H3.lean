import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s22170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006115321614434320) (lf 57349) (lf 57349)) (node (lf 131403384971407) (lf 136351925076026) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694859) (lf 105015977771068) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 882808885621522488) (lf 2105595) (lf 2105595))) (node (node (lf 9731956871) (lf 9150449835259330035736) (lf 9731956871) (lf 9731956871)) (node (lf 33539064438813) (lf 136354072559706) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 134155384815720) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 48930482233353) (lf 9150449837458353291292) (lf 48930482233353) (lf 48930482233353)) (node (lf 4899528773) (lf 1004396184787566604) (lf 4899528773) (lf 4899528773)) (node (lf 70926084186217) (lf 666609717644263436) (lf 70926084186217) (lf 70926084186217)) (lf 3195219)) (node (node (lf 1826977) (lf 1135043453861691436) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 14966128678) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 8117414150532183326740) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 9150666003643397701648) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 113262583201856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 107759119622212) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 129749620555832) (lf 8658067577) (lf 8658067577))) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 1135012671898730652) (lf 8855446081551400173658) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282160193960349040712) (lf 990873288056143880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391789)) (node (node (lf 6107389979) (lf 9298167905236374257692) (lf 6107389979) (lf 6107389979)) (node (lf 13490503876) (lf 122604942458892) (lf 13490503876) (lf 13490503876)) (node (lf 16443662547) (lf 882782497342423052) (lf 16443662547) (lf 16443662547)) (lf 3195229)) (node (node (lf 4362346521) (lf 9150666020136072118318) (lf 4362346521) (lf 4362346521)) (node (lf 16443482323) (lf 122606955724842) (lf 16443482323) (lf 16443482323)) (node (lf 16980599003) (lf 5906038822) (lf 16980599003) (lf 16980599003)) (lf 10469531676))) (node (node (node (lf 1138699) (lf 900803493190008856) (lf 1138699) (lf 1138699)) (node (lf 2007229) (lf 9150593972437638709312) (lf 2007229) (lf 2007229)) (node (lf 794719) (lf 115461539430482) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 1062952873401057340) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182728842672787832836) (lf 9298275989428408090648) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231151776) (lf 105014769303560) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 1098976173398310920) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309881)) (node (node (lf 85835946946058649289785356) (lf 12482723884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 981897982089117834) (lf 1004410478975811604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114419) (lf 1098955282677694476) (lf 16712114419) (lf 16712114419)) (lf 3260777)) (node (node (lf 417827) (lf 8855337975369133785142) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 1098976173398417458) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 846770192461004842) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 16913031292))) (node (node (node (lf 24740957888523) (lf 7600878297068635340824) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524816023577) (lf 8265123239698251857992) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668512) (lf 12818645080) (lf 140752589668512) (lf 140752589668512)) (lf 3326217)) (node (node (lf 5838921751) (lf 8264961085922410414108) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 14965997576) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 891820483057057800) (lf 7584211023) (lf 7584211023)) (lf 3227973)) (node (node (lf 8117414157133615939732) (lf 13825065004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1071978770998018190) (lf 1098983322371915796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 801722101290909716) (lf 16712130775) (lf 16712130775)) (lf 3195253)) (node (node (lf 128655344124075) (lf 9150666024534118629430) (lf 128655344124075) (lf 128655344124075)) (node (lf 53332287348761) (lf 12818645048) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 97863514652722) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 85771570872336)))) (node (node (node (node (lf 155655) (lf 8043681215233716191248) (lf 155655) (lf 155655)) (node (lf 1974447) (lf 9298140900131284402234) (lf 1974447) (lf 1974447)) (node (lf 104576584825607806998102042) (lf 1099000917242314812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105535) (lf 1062952873400696888) (lf 2105535) (lf 2105535))) (node (node (lf 11745222791) (lf 7896107267041817853976) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 76968364179464) (lf 7449944167) (lf 7449944167)) (lf 3490077)) (node (node (lf 84628054252200188107210760) (lf 113260167282716) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4899528713) (lf 860290892316508172) (lf 4899528713) (lf 4899528713)) (node (lf 16175194349) (lf 76972793577484) (lf 16175194349) (lf 16175194349)) (lf 3424599)) (node (node (lf 1826971) (lf 7084387489496965791790) (lf 1826971) (lf 1826971)) (node (lf 12470404365078690807826) (lf 134153237332006) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754200477940) (lf 9002893894868871446548) (lf 140754200477940) (lf 140754200477940)) (lf 3359103))) (node (node (node (lf 1105927) (lf 6715317487938654404632) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 131954281152576) (lf 16308953267) (lf 16308953267)) (node (lf 15101305051) (lf 1098986074036666436) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 1098999263142838328) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 9298086838244058185752) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 9298276025712291807322) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 103358119854088) (lf 1925227) (lf 1925227)) (lf 3440943)) (node (node (lf 14698127515) (lf 819750793317302316) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 1098955282677751820) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 1062926485121597452) (lf 16846315731) (lf 16846315731)) (lf 3375457)) (node (node (lf 6510092321) (lf 9150422830154240180278) (lf 6510092321) (lf 6510092321)) (node (lf 16443400341) (lf 1099000916034355242) (lf 16443400341) (lf 16443400341)) (node (lf 16846250203) (lf 103359999082534) (lf 16846250203) (lf 16846250203)) (lf 13087653934))) (node (node (node (lf 9597722763) (lf 1008889885857513496) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 9298276011418640646208) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 115461539561554) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075))) (node (node (lf 1243008891927830532) (lf 900805692213264412) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 680003) (lf 12818251784) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 5906038792) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473723)) (node (node (lf 86322065875085) (lf 1135009369000722476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 945837291984273428) (lf 1695823) (lf 1695823)) (node (lf 2007283) (lf 1098955282677825548) (lf 2007283) (lf 2007283)) (lf 3195245)) (node (node (lf 56628540137479) (lf 131953610063926) (lf 56628540137479) (lf 56628540137479)) (node (lf 103367511432038939215052822) (lf 105015977410616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 7453331375972059414570) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 684626311150501904))) (node (node (node (lf 9887652990688889487364) (lf 9150404799263056248856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 119860592590926) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 129749620613208) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 12282159239) (lf 7084387479601361141788) (lf 12282159239) (lf 12282159239)) (node (lf 118211393167559) (lf 6980100104) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 108857557303304) (lf 16175194343) (lf 16175194343)) (lf 3162439)) (node (node (lf 270363) (lf 16107044908) (lf 270363) (lf 270363)) (node (lf 5302198289) (lf 122606955348006) (lf 5302198289) (lf 5302198289)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975)) (lf 3252619)) (node (node (lf 33538124898317) (lf 105565599039546) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526963769417) (lf 129757338239032) (lf 66526963769417) (lf 66526963769417)) (node (lf 9335178535360133824700) (lf 8117414167024857743410) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 9664036880)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (node (lf 1974465) (lf 9298276008120105762874) (lf 1974465) (lf 1974465)) (node (lf 8191345281055680184474) (lf 909834883244310596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1062957271447273528) (lf 2056383) (lf 2056383))) (node (node (lf 1140973577) (lf 9150485864056349065240) (lf 1140973577) (lf 1140973577)) (node (lf 106115557187741) (lf 8265105228598277226574) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927719) (lf 76971719622664) (lf 7449927719) (lf 7449927719)) (lf 3440927)) (node (node (lf 87971199107220) (lf 131951865233436) (lf 87971199107220) (lf 87971199107220)) (node (lf 7047028805) (lf 1004410478438940684) (lf 7047028805) (lf 7047028805)) (node (lf 7986913395) (lf 765688908372852748) (lf 7986913395) (lf 7986913395)) (lf 3211609)) (node (node (lf 1564815) (lf 8043681231726390607918) (lf 1564815) (lf 1564815)) (node (lf 14698602707) (lf 122606955462698) (lf 14698602707) (lf 14698602707)) (node (lf 17181909236) (lf 1098959680724205588) (lf 17181909236) (lf 17181909236)) (lf 684626310546522128))) (node (node (node (lf 13355901063) (lf 8264843990133075312664) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322962) (lf 8855365002464456196160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853149) (lf 1004418178912763974) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 882808886963765308) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161207443) (lf 8855419023669752184856) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 107764958093380) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 882798990016725000) (lf 16040960235) (lf 16040960235)) (lf 3277107)) (node (node (lf 14698111115) (lf 900819985864507436) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 860280997248581652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867123) (lf 846753701665669132) (lf 68727597867123) (lf 68727597867123)) (lf 3514795)) (node (node (lf 15100813469) (lf 7600923349557583544374) (lf 15100813469) (lf 15100813469)) (node (lf 16443285653) (lf 1004410480989077554) (lf 16443285653) (lf 16443285653)) (node (lf 68727732084845) (lf 1098981670956531750) (lf 68727732084845) (lf 68727732084845)) (lf 1008916280780783688))) (node (node (node (lf 11476787339) (lf 6715398552731947221016) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 123158724870216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 1062964968028889170) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1098986069003403332) (lf 3293443) (lf 3293443))) (node (node (lf 10537345173) (lf 1080949679992438812) (lf 10537345173) (lf 10537345173)) (node (lf 1728707) (lf 107764957872136) (lf 1728707) (lf 1728707)) (node (lf 138554573168874) (lf 134148203675656) (lf 138554573168874) (lf 138554573168874)) (lf 3408193)) (node (node (lf 88521223348365) (lf 1008911876090232876) (lf 88521223348365) (lf 88521223348365)) (node (lf 43435743043599) (lf 990873288258060308) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072821) (lf 81370840088596) (lf 2072821) (lf 2072821)) (lf 3285391)) (node (node (lf 32438747504683) (lf 9150512902146787754038) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116066455) (lf 122609103093816) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 882798992432857130) (lf 139105067049149) (lf 139105067049149)) (lf 83572547584016))) (node (node (node (lf 85771571798154) (lf 9150422813661565763608) (lf 85771571798154) (lf 85771571798154)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 134155384815704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195157)) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 129757338238984) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911055) (lf 129749620555784) (lf 16040911055) (lf 16040911055)) (lf 3195211)) (node (node (lf 221199) (lf 1008923970718318636) (lf 221199) (lf 221199)) (node (lf 7584096329) (lf 14965735462) (lf 7584096329) (lf 7584096329)) (node (lf 2039929) (lf 945837291111645204) (lf 2039929) (lf 2039929)) (lf 3449251)) (node (node (lf 1351112876580225036) (lf 9298023806540972556346) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12691900407449987498056) (lf 882810542942093372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1056863) (lf 9002893911361545863218) (lf 1056863) (lf 1056863)) (lf 8855256889685120040976)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (node (lf 63225610002451) (lf 8265042170506912530496) (lf 63225610002451) (lf 63225610002451)) (node (lf 1810525) (lf 107758515585092) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 115454627168312) (lf 1958111) (lf 1958111))) (node (node (lf 9731956877) (lf 119856968712216) (lf 9731956877) (lf 9731956877)) (node (lf 139100906021021) (lf 9150593980134220103758) (lf 139100906021021) (lf 139100906021021)) (node (lf 135255904018630) (lf 1098955282677071880) (lf 135255904018630) (lf 135255904018630)) (lf 3309863)) (node (node (lf 1269787) (lf 8265123215508996046876) (lf 1269787) (lf 1269787)) (node (lf 7047159881) (lf 945860934504169484) (lf 7047159881) (lf 7047159881)) (node (lf 7718199347) (lf 801717706465624076) (lf 7718199347) (lf 7718199347)) (lf 3342681)) (node (node (lf 2214830097) (lf 123156980039726) (lf 2214830097) (lf 2214830097)) (node (lf 14698569875) (lf 1004410480452206634) (lf 14698569875) (lf 14698569875)) (node (lf 8255332443) (lf 909820588183601190) (lf 8255332443) (lf 8255332443)) (lf 13087408144))) (node (node (node (lf 9740205138888510980100) (lf 783709901133545496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466517) (lf 8855419045659984740416) (lf 1466517) (lf 1466517)) (node (lf 139103322218653) (lf 122609103208522) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 1098981670956761148) (lf 17249050849) (lf 17249050849))) (node (node (lf 7748434236364146507923) (lf 9150593950447406153752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601592) (lf 105013292728328) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 97860293378056) (lf 16040943787) (lf 16040943787)) (lf 3424567)) (node (node (lf 33537050976269) (lf 1116992771199516716) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416439435) (lf 122605479067668) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407239156768882) (lf 9002893890470824935436) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3309923)) (node (node (lf 15100813457) (lf 9298023804341949300790) (lf 15100813457) (lf 15100813457)) (node (lf 134154513055892) (lf 1004423675128807474) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727329366109) (lf 129749620686886) (lf 68727329366109) (lf 68727329366109)) (lf 15033983072))) (node (node (node (lf 13624500363) (lf 9150368770466037219352) (lf 13624500363) (lf 13624500363)) (node (lf 135252682399894) (lf 8043708267617806041160) (lf 135252682399894) (lf 135252682399894)) (node (lf 140752589668572) (lf 1099000918718709842) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211529) (lf 1099008059235991640) (lf 3211529) (lf 3211529))) (node (node (lf 1677910035) (lf 9297942725255005323292) (lf 1677910035) (lf 1677910035)) (node (lf 11953940559313576148996) (lf 115455096930312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16913400045) (lf 990895278289027080) (lf 16913400045) (lf 16913400045)) (lf 3522881)) (node (node (lf 121506572181645) (lf 13422362668) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405532717199) (lf 122605479460884) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896951) (lf 6936741465019331723284) (lf 7986896951) (lf 7986896951)) (lf 3482023)) (node (node (lf 90068884478223274941366282) (lf 9298140897932261146678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1108007568553853078) (lf 12818513976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 9002920928561263624234) (lf 141304224522429) (lf 141304224522429)) (lf 9150269686876188377104))) (node (node (node (lf 3154255887) (lf 7600923333064909127704) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (node (lf 133056612319426) (lf 1099000919389798492) (lf 133056612319426) (lf 133056612319426)) (lf 3375385)) (node (node (lf 31338296188949) (lf 105563585773596) (lf 31338296188949) (lf 31338296188949)) (node (lf 8486430125394151096454) (lf 860268902083624972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 666609713215078412) (lf 1974385) (lf 1974385)) (lf 3211601)) (node (node (lf 1319067) (lf 1117015860944044076) (lf 1319067) (lf 1319067)) (node (lf 1513271053890732104) (lf 122609640030246) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 66528306077753) (lf 1062930883168108564) (lf 66528306077753) (lf 66528306077753)) (lf 3187075)) (node (node (lf 1433647) (lf 9298059835337991585850) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 945860937725395004) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 1098976173398622258) (lf 974959) (lf 974959)) (lf 9150422809263519252496))))) (node (node (node (node (node (lf 155653) (lf 9150449830861283524624) (lf 155653) (lf 155653)) (node (lf 1071961176664260750) (lf 138550948364346) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072629275) (lf 1062954528037240892) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105591) (lf 103359999082552) (lf 2105591) (lf 2105591))) (node (node (lf 13892722831) (lf 9298023787849274884120) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 1099008059235991647) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 48932092846089) (lf 9298023790048298139676) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259987013) (lf 1004400582834143244) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194665) (lf 9002677717688710758412) (lf 7584194665) (lf 7584194665)) (lf 3227987)) (node (node (lf 1269911) (lf 6863008546213539004462) (lf 1269911) (lf 1269911)) (node (lf 50033618214931) (lf 129755190755366) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950812216) (lf 846758100785922068) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 9298239956233342550032) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 117660629778496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1567320846489067610) (lf 122608700686404) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067569) (lf 134148203937848) (lf 8658067569) (lf 8658067569))) (node (node (lf 1812111379) (lf 8265069170114444247064) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004680) (lf 1062930883167813640) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457325)) (node (node (lf 10537361555) (lf 9150666010240467468316) (lf 10537361555) (lf 10537361555)) (node (lf 13490503876) (lf 1004423672578670604) (lf 13490503876) (lf 13490503876)) (node (lf 16443662515) (lf 76971719983116) (lf 16443662515) (lf 16443662515)) (lf 3244381)) (node (node (lf 6509830169) (lf 7084387493895012302902) (lf 6509830169) (lf 6509830169)) (node (lf 14832787605) (lf 1004423674591936554) (lf 14832787605) (lf 14832787605)) (node (lf 16980598971) (lf 6979780646) (lf 16980598971) (lf 16980598971)) (lf 13087506460))) (node (node (node (lf 2885787659) (lf 10200907800) (lf 2885787659) (lf 2885787659)) (node (lf 16443220117) (lf 9298167925027583557696) (lf 16443220117) (lf 16443220117)) (node (lf 778331) (lf 115455096979538) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 1098981670956892220) (lf 17248952513) (lf 17248952513))) (node (node (lf 1243008891927830546) (lf 819740897712635932) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 565315) (lf 122606955347976) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 103358120001544) (lf 1941613) (lf 1941613)) (lf 3326265)) (node (node (lf 85837127663781805736280084) (lf 1008908577555300396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053955576127045770) (lf 1004411578487455764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114419) (lf 990868890815528972) (lf 16712114419) (lf 16712114419)) (lf 3309929)) (node (node (lf 30239724199943) (lf 9150485880549023481910) (lf 30239724199943) (lf 30239724199943)) (node (lf 103367511432038939215151174) (lf 1098983324385181746) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672658288700) (lf 909820588183715882) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1008919579315667022))) (node (node (node (lf 24740957921293) (lf 8043600154838469885976) (lf 24740957921293) (lf 24740957921293)) (node (lf 1405189058262908952) (lf 8855419050058031251528) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 843877) (lf 6980100184) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 14429659287) (lf 8855256896282189807644) (lf 14429659287) (lf 14429659287)) (node (lf 47834057990151) (lf 120952655151112) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 107758045659144) (lf 7584210991) (lf 7584210991)) (lf 3260741)) (node (node (lf 8117414157133615939724) (lf 14362001452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8781650092016033906830) (lf 1098959680724262932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 6936777493816350752788) (lf 16712130743) (lf 16712130743)) (lf 3228021)) (node (node (lf 128654538793098) (lf 9298239977124063477814) (lf 128654538793098) (lf 128654538793098)) (node (lf 66526426882121) (lf 6980100152) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 1062947375842525234) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 8855139796094808195088)))) (node (node (node (node (lf 155659) (lf 8265042144118633463824) (lf 155659) (lf 155659)) (node (lf 16174817455) (lf 9150593969139103825978) (lf 16174817455) (lf 16174817455)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 1098981670956531768) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 8043681219631762702360) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 801717702841434120) (lf 7986815079) (lf 7986815079)) (lf 3522845)) (node (node (lf 84628054252200188107194376) (lf 117658213859356) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57730333745223) (lf 1004406080392364044) (lf 57730333745223) (lf 57730333745223)) (node (lf 17248952557) (lf 1062926485121449996) (lf 17248952557) (lf 17248952557)) (lf 3490135)) (node (node (lf 1237135) (lf 105564793733166) (lf 1237135) (lf 1237135)) (node (lf 12470512451469747699730) (lf 134148203995174) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477940) (lf 9002920916466635718676) (lf 140754200477940) (lf 140754200477940)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 7084252369413516525592) (lf 2617319431) (lf 2617319431)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (node (lf 139103322218715) (lf 1098986069003329604) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 129749620686904) (lf 8658034785) (lf 8658034785))) (node (node (lf 10403094675) (lf 8265105198911463276568) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 9150666047623862812768) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 5905891336) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 12550627475) (lf 864786790262095916) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 1099000914021089292) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 1098955282677432332) (lf 16309182643) (lf 16309182643)) (lf 3408225)) (node (node (lf 10805813401) (lf 9297996782744185028662) (lf 10805813401) (lf 10805813401)) (node (lf 16443482309) (lf 105015306289202) (lf 16443482309) (lf 16443482309)) (node (lf 16846250171) (lf 990895278289027110) (lf 16846250171) (lf 16846250171)) (lf 837769590745808950))) (node (node (node (lf 10403029131) (lf 1080947480969183256) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 113263120072776) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 115455701016658) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 10469343260) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 14965735432) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 120952453529608) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506491)) (node (node (lf 121506572230805) (lf 900825483422728236) (lf 121506572230805) (lf 121506572230805)) (node (lf 5302214727) (lf 1004418175557320724) (lf 5302214727) (lf 5302214727)) (node (lf 16980582645) (lf 9003074034455920082956) (lf 16980582645) (lf 16980582645)) (lf 3244397)) (node (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038389123694614) (lf 122608163455032) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067245805) (lf 846770194340085802) (lf 139105067245805) (lf 139105067245805)) (lf 6715299469142098378768))) (node (node (node (lf 9887652997285959254020) (lf 9297978751853001097240) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 129757338239064) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 14429642887) (lf 7379535384781250838556) (lf 14429642887) (lf 14429642887)) (node (lf 127007486189767) (lf 14966128648) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 108858631045128) (lf 16175194319) (lf 16175194319)) (lf 3211591)) (node (node (lf 270359) (lf 16643981356) (lf 270359) (lf 270359)) (node (lf 7584096335) (lf 105015306240038) (lf 7584096335) (lf 7584096335)) (node (lf 16577781943) (lf 846758097833099284) (lf 16577781943) (lf 16577781943)) (lf 3375481)) (node (node (lf 59927477723179) (lf 8265006138411358617658) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332287234073) (lf 134153237332024) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872510601273245884) (lf 8707709977384637136946) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1116971880478507024)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (node (lf 1974417) (lf 109964048269376) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675162) (lf 1004413780731969604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 111056580591672) (lf 2023663) (lf 2023663))) (node (node (lf 1140957193) (lf 9298059816646293913624) (lf 1140957193) (lf 1140957193)) (node (lf 139101174472891) (lf 9150548944137946316878) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986798631) (lf 990868890009567240) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 10268885140) (lf 136349911810076) (lf 10268885140) (lf 10268885140)) (node (lf 4899512329) (lf 891789698409218060) (lf 4899512329) (lf 4899512329)) (node (lf 7852679251) (lf 9002776796880513089548) (lf 7852679251) (lf 7852679251)) (lf 3227993)) (node (node (lf 1826959) (lf 8265042160611307880494) (lf 1826959) (lf 1826959)) (node (lf 16309215443) (lf 1004406082405629994) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 1062930883168501780) (lf 2056315) (lf 2056315)) (lf 684626312694005776))) (node (node (node (lf 108861718642823) (lf 8855139800492854706200) (lf 108861718642823) (lf 108861718642823)) (node (lf 1548467) (lf 9150512907644345892928) (lf 1548467) (lf 1548467)) (node (lf 139103053766813) (lf 1062972120894373958) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 882808888037507132) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013756563) (lf 9150566928849641881624) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 12818571352) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 909820588183601160) (lf 16846266603) (lf 16846266603)) (lf 3309875)) (node (node (lf 14698373275) (lf 12214255660) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 1004396185324437524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867109) (lf 846753702739410956) (lf 68727597867109) (lf 68727597867109)) (lf 3162467)) (node (node (lf 12953329817) (lf 7896071254737473241142) (lf 12953329817) (lf 12953329817)) (node (lf 134155184259268) (lf 1004418177570586674) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727732019293) (lf 1062957271447273510) (lf 68727732019293) (lf 68727732019293)) (lf 13826023502))) (node (node (node (lf 13624270987) (lf 6862972505321892069400) (lf 13624270987) (lf 13624270987)) (node (lf 104465887019158) (lf 131954818023496) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510321753) (lf 1062972121699680338) (lf 6510321753) (lf 6510321753)) (node (lf 3326211) (lf 9003074065242245660740) (lf 3326211) (lf 3326211))) (node (node (lf 10537345173) (lf 1116978477548273692) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 107758515421192) (lf 1613893) (lf 1613893)) (node (lf 138554573168874) (lf 882808885621522440) (lf 138554573168874) (lf 138554573168874)) (lf 3440961)) (node (node (lf 121506840682645) (lf 1080969471201902636) (lf 121506840682645) (lf 121506840682645)) (node (lf 100949364644899552838074382) (lf 1004423673115541524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 1062930883167961108) (lf 2023543) (lf 2023543)) (lf 3375473)) (node (node (lf 25841543503883) (lf 9298086854736732602422) (lf 25841543503883) (lf 25841543503883)) (node (lf 1108007568553951430) (lf 115461539381304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719085) (lf 909820589123387434) (lf 141304224719085) (lf 141304224719085)) (lf 7895891089861657165840))) (node (node (node (lf 9664831626) (lf 9297996766251510611992) (lf 9664831626) (lf 9664831626)) (node (lf 9224227824150620029082) (lf 119861129461846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 122610311299164) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 13745439023113) (lf 9150422815860589019164) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023109831) (lf 134153237331976) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 134148203937800) (lf 16040911023) (lf 16040911023)) (lf 3260747)) (node (node (lf 188431) (lf 1117010363385823276) (lf 188431) (lf 188431)) (node (lf 6510157841) (lf 105015977410598) (lf 6510157841) (lf 6510157841)) (node (lf 66528440295513) (lf 81369766494228) (lf 66528440295513) (lf 66528440295513)) (lf 3473785)) (node (node (lf 1351139265865949226) (lf 109963645616186) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12691792317210438467608) (lf 1004410481660166204) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007735) (lf 9002920932959310135346) (lf 1007735) (lf 1007735)) (lf 9150404794865009737744)))) (node (node (node (node (lf 106662426919046) (lf 136349106503696) (lf 106662426919046) (lf 106662426919046)) (node (lf 63225878437907) (lf 8855337980866691924032) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057755) (lf 122608700555332) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 990907372917112888) (lf 1958079) (lf 1958079))) (node (node (lf 10805715085) (lf 123155503644696) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 8265123247394833252438) (lf 12953559197) (lf 12953559197)) (node (lf 66528037642343) (lf 765693303332175880) (lf 66528037642343) (lf 66528037642343)) (lf 3162411)) (node (node (lf 3959660571) (lf 9298140883638609985564) (lf 3959660571) (lf 3959660571)) (node (lf 5973286921) (lf 945832893937762316) (lf 5973286921) (lf 5973286921)) (node (lf 111830139851395719213236274) (lf 8707664920497642422284) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3359067)) (node (node (lf 4362346525) (lf 131953073193006) (lf 4362346525) (lf 4362346525)) (node (lf 133605092909203) (lf 945860936517435434) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 1098976173398310950) (lf 8255135803) (lf 8255135803)) (lf 83567380365336))) (node (node (node (lf 9740205143286557491204) (lf 819738698689380376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2007219) (lf 9150566950839874437184) (lf 2007219) (lf 2007219)) (node (lf 16980353181) (lf 1004423676739420234) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 990895279094595644) (lf 17249050817) (lf 17249050817))) (node (node (lf 1220629) (lf 9298167903037351002136) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268288241696) (lf 122605478772744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 846774590507466760) (lf 16846250187) (lf 16846250187)) (lf 3506487)) (node (node (lf 51129237020685) (lf 1135007169977434156) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509461643) (lf 860290892853379092) (lf 129206509461643) (lf 129206509461643)) (node (lf 1675405039932162148) (lf 945832894541742092) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3178857)) (node (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (node (lf 1098999269451923604) (lf 105015306682418) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329366077) (lf 1099008059235991590) (lf 68727329366077) (lf 68727329366077)) (lf 16107724912))) (node (node (node (lf 7453250302387237781643) (lf 6863008534118911098904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558553) (lf 8265069196502723313736) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958095008) (lf 120959097602136) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227913) (lf 1099008059235991656) (lf 3227913) (lf 3227913))) (node (node (lf 1677910023) (lf 6863008536317934354460) (lf 1677910023) (lf 1677910023)) (node (lf 11953940559313576148996) (lf 122609640030216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 103361072824328) (lf 1957999) (lf 1957999)) (lf 3547567)) (node (node (lf 121508719730829) (lf 981894675969933356) (lf 121508719730829) (lf 121508719730829)) (node (lf 1071978770998051014) (lf 1062954525352886292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 7453250299084138692628) (lf 7986667575) (lf 7986667575)) (lf 3539313)) (node (node (lf 90068884532266470469812234) (lf 8855446061760190873654) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798001593970114710) (lf 6376063032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 1062942977796276266) (lf 139104664527069) (lf 139104664527069)) (lf 9297843639466133225488))) (node (node (node (lf 5301739535) (lf 8043645190834743672856) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026797) (lf 138552827412566) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 129755190755432) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 31337759285257) (lf 8043645193033766928412) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466154191170060422) (lf 1004384090159480844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 666609714423037964) (lf 62129856946281) (lf 62129856946281)) (lf 3244369)) (node (node (lf 1319063) (lf 1135030259721961516) (lf 1319063) (lf 1319063)) (node (lf 1513262256589701136) (lf 14965997606) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 66528305946681) (lf 1098959680723943444) (lf 66528305946681) (lf 66528305946681)) (lf 3219847)) (node (node (lf 25841409253391) (lf 113262180548666) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978131) (lf 1004418178241675324) (lf 67626206978131) (lf 67626206978131)) (node (lf 974943) (lf 9003001997752602951730) (lf 974943) (lf 974943)) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 548869) (lf 109960827043856) (lf 548869) (lf 548869)) (node (lf 1581231) (lf 8265123232001670463546) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 1062972120223285308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 990895278289027128) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 109961363914776) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 131956428636256) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1099008066416705644) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 84628054252200188107210772) (lf 109961632350236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 40136939708425) (lf 105012756152332) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657969261) (lf 76969572352012) (lf 8657969261) (lf 8657969261)) (lf 3277139)) (node (node (lf 1269903) (lf 7084369475098456277038) (lf 1269903) (lf 1269903)) (node (lf 63228026183699) (lf 129749620613158) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445145505848) (lf 8707709960891962720276) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 9298275985030361579536) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 119859653066816) (lf 12550856883) (lf 12550856883)) (node (lf 1567305453124927516) (lf 1062957271447494724) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067553) (lf 120953259130936) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422724115) (lf 8855364980474223640600) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 9298167939321234718810) (lf 532543) (lf 532543)) (node (lf 13282196226605860044872) (lf 1098959680723648520) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359023)) (node (node (lf 10537361547) (lf 9298239962830412316700) (lf 10537361547) (lf 10537361547)) (node (lf 1646790) (lf 105012756545548) (lf 1646790) (lf 1646790)) (node (lf 16577880275) (lf 990868890009927692) (lf 16577880275) (lf 16577880275)) (lf 3277149)) (node (node (lf 4362346513) (lf 8264979114614571089974) (lf 4362346513) (lf 4362346513)) (node (lf 16443400389) (lf 105014769811498) (lf 16443400389) (lf 16443400389)) (node (lf 16846315739) (lf 129749620293670) (lf 16846315739) (lf 16846315739)) (lf 100060054863916))) (node (node (node (lf 5033271307) (lf 963853888912719896) (lf 5033271307) (lf 5033271307)) (node (lf 2007189) (lf 9150666030031676768320) (lf 2007189) (lf 2007189)) (node (lf 778327) (lf 122609640079442) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 9003074060844199149628) (lf 17248821441) (lf 17248821441))) (node (node (lf 1243006692703223812) (lf 837755296490553372) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 581699) (lf 105015306240008) (lf 581699) (lf 581699)) (node (lf 62129722712109) (lf 107756703383560) (lf 62129722712109) (lf 62129722712109)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 1080966172666970156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173196812426) (lf 1004413777510744084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980549875) (lf 8707854071681992327180) (lf 16980549875) (lf 16980549875)) (lf 3342697)) (node (node (lf 56628540203047) (lf 9298059833138968330294) (lf 56628540203047) (lf 56628540203047)) (node (lf 103366625961301253300994070) (lf 1098976173398679602) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672121417788) (lf 93464394399786) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1135043453861691459))) (node (node (node (lf 80999653353768227677749252) (lf 8264961083723387158552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1405189058732695576) (lf 9150593976835685220424) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942181) (lf 14966128728) (lf 942181) (lf 942181)) (lf 3244301)) (node (node (lf 12282159251) (lf 9150404801462079504412) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848834) (lf 122610311200776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449731119) (lf 107759119400968) (lf 7449731119) (lf 7449731119)) (lf 3293509)) (node (node (lf 8117414155484147122316) (lf 14630469676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6510207049) (lf 1099000914557960212) (lf 6510207049) (lf 6510207049)) (node (lf 16577880279) (lf 801722104512135188) (lf 16577880279) (lf 16577880279)) (lf 3277173)) (node (node (lf 128655344099466) (lf 9298276005921082507318) (lf 128655344099466) (lf 128655344099466)) (node (lf 48934106505241) (lf 14966128696) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 1098976173398360114) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9150287701274697891856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150485859658302554128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174669969) (lf 9298167921729048674362) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855819) (lf 1004411581708681284) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 107758045659192) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 8265042148516679974936) (lf 13892968591) (lf 13892968591)) (node (lf 68723570745373) (lf 138554572243056) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 76969572139016) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 87971199107220) (lf 119857237147676) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259986953) (lf 882810539720867852) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663541484) (lf 1098955282677284876) (lf 140753663541484) (lf 140753663541484)) (lf 3539287)) (node (node (lf 1564823) (lf 9298023799943902789678) (lf 1564823) (lf 1564823)) (node (lf 12470512453668770955282) (lf 134155384815654) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712122612) (lf 81370840498196) (lf 16712122612) (lf 16712122612)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (node (lf 16308986035) (lf 138551351017536) (lf 16308986035) (lf 16308986035)) (node (lf 123709890977949) (lf 1099000917779185732) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 134148204068920) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161191059) (lf 9150548914451132366872) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 9298276029010826690656) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 129749620146184) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 14698111123) (lf 837769590141796396) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 105013292875796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993)) (node (node (lf 10805813393) (lf 7379562420672666271798) (lf 10805813393) (lf 10805813393)) (node (lf 14832672917) (lf 122607492333618) (lf 14832672917) (lf 14832672917)) (node (lf 16846119099) (lf 103361072824358) (lf 16846119099) (lf 16846119099)) (lf 13087719478))) (node (node (node (lf 11476770955) (lf 1116976278525018136) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508531) (lf 117661166649416) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827031) (lf 122609640210514) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 107759119564868) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 981870486713892892) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 105015977410568) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 6979780616) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935)) (node (node (lf 103914386186381) (lf 12885426220) (lf 103914386186381) (lf 103914386186381)) (node (lf 7449731147) (lf 105013293285396) (lf 7449731147) (lf 7449731147)) (node (lf 16980582645) (lf 81367618863124) (lf 16980582645) (lf 16980582645)) (lf 3260781)) (node (node (lf 10847144912192639614982) (lf 8265069186607118663734) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804116164807) (lf 107764957872184) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180253) (lf 9002857878166480322602) (lf 139105067180253) (lf 139105067180253)) (lf 7084234350616960499728))) (node (node (node (lf 86321394720907) (lf 7084387477402337886232) (lf 86321394720907) (lf 86321394720907)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 134153237332056) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 14429905047) (lf 102265050841116) (lf 14429905047) (lf 14429905047)) (node (lf 113812943986823) (lf 129755190755336) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943823) (lf 1062958370958917640) (lf 16040943823) (lf 16040943823)) (lf 3260743)) (node (node (lf 270351) (lf 16912449580) (lf 270351) (lf 270351)) (node (lf 6510206993) (lf 122607492284454) (lf 6510206993) (lf 6510206993)) (node (lf 16577650871) (lf 882786895388934164) (lf 16577650871) (lf 16577650871)) (lf 3408249)) (node (node (lf 59926403964941) (lf 8855301948771138011194) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769369) (lf 134148203995192) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 9002857882564526833714) (lf 1056891) (lf 1056891)) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 119856431841296) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 7600959383852160712768) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029609626) (lf 945863686705791044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 111057654333496) (lf 2023647) (lf 2023647))) (node (node (lf 2214731785) (lf 113259898847256) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 8265123242996786741326) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 76972793364488) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 10738671766) (lf 138548935098396) (lf 10738671766) (lf 10738671766)) (node (lf 57730333745221) (lf 909804096918732812) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679219) (lf 801717703244398604) (lf 7852679219) (lf 7852679219)) (lf 3277145)) (node (node (lf 8191210140627507527822) (lf 113261375242286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430134419) (lf 882810541734133802) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 1098959680724336660) (lf 8389615707) (lf 8389615707)) (lf 900799095143424016))) (node (node (node (lf 40133852274697) (lf 9150287705672744402968) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685041813) (lf 9298086860234290741312) (lf 12685041813) (lf 12685041813)) (node (lf 16980386013) (lf 1099000917913403462) (lf 16980386013) (lf 16980386013)) (node (lf 17249050873) (lf 103361073053756) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161240211) (lf 9298140881439586730008) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 105012755791880) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 93464394285064) (lf 15906726091) (lf 15906726091)) (lf 3326259)) (node (node (lf 1286173) (lf 1008906378532012076) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 1004400583371014164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 8707709956493916209164) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195235)) (node (node (lf 15100813465) (lf 8265006136212335362102) (lf 15100813465) (lf 15100813465)) (node (lf 120960373522580) (lf 105015306551346) (lf 120960373522580) (lf 120960373522580)) (node (lf 70926889558125) (lf 1062958370958917670) (lf 70926889558125) (lf 70926889558125)) (lf 14362894422))) (node (node (node (lf 11476885643) (lf 7084333434206809341976) (lf 11476885643) (lf 11476885643)) (node (lf 135252682399922) (lf 136352864600136) (lf 135252682399922) (lf 135252682399922)) (node (lf 8657838173) (lf 1098993770618060882) (lf 8657838173) (lf 8657838173)) (node (lf 3350935) (lf 1062958370959196230) (lf 3350935) (lf 3350935))) (node (node (lf 1253525) (lf 1134992876326191132) (lf 1253525) (lf 1253525)) (node (lf 1459221259681833026) (lf 122608700391432) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16108069098) (lf 945859281344233480) (lf 16108069098) (lf 16108069098)) (lf 3473729)) (node (node (lf 103914654638221) (lf 1116998268757737516) (lf 103914654638221) (lf 103914654638221)) (node (lf 131405532717255) (lf 105013293416468) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 1098959680723795988) (lf 8121147479) (lf 8121147479)) (lf 3441009)) (node (node (lf 58827831894059) (lf 8265123229802647207990) (lf 58827831894059) (lf 58827831894059)) (node (lf 999917328870719638) (lf 122609640030264) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224653533) (lf 8117477213021594533930) (lf 141304224653533) (lf 141304224653533)) (lf 8264825971336519286800))) (node (node (node (lf 10470137994) (lf 7379562404179991855128) (lf 10470137994) (lf 10470137994)) (node (lf 9224227824150619963546) (lf 123159664394326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1062972122370768988) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 48929945346069) (lf 9297996768450533867548) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486466157489772093634) (lf 134148203995144) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 129749620686856) (lf 16040714415) (lf 16040714415)) (lf 3490127)) (node (node (lf 778263) (lf 1008926169741606956) (lf 778263) (lf 778263)) (node (lf 7583899665) (lf 122608700391462) (lf 7583899665) (lf 7583899665)) (node (lf 66528440295481) (lf 990873288056438804) (lf 66528440295481) (lf 66528440295481)) (lf 3506553)) (node (node (lf 11068532865973856059404) (lf 8043681238323460374586) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12691900403601495359512) (lf 1004411581171810364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007727) (lf 8707809056576439468082) (lf 1007727) (lf 1007727)) (lf 9297978747454954586128)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (node (lf 11289668611578869858322) (lf 9150485886046581620800) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555816989) (lf 1004423676336767044) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 120952453791800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662170764) (lf 131951596797976) (lf 87970662170764) (lf 87970662170764)) (node (lf 16980123837) (lf 9150566962934502342742) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642313) (lf 81367618715656) (lf 66528037642313) (lf 66528037642313)) (lf 3244331)) (node (node (lf 6107144219) (lf 8855446047466539712540) (lf 6107144219) (lf 6107144219)) (node (lf 7047028745) (lf 1004418175020449804) (lf 7047028745) (lf 7047028745)) (node (lf 16577896691) (lf 9002812825677532119052) (lf 16577896691) (lf 16577896691)) (lf 3490139)) (node (node (lf 6509830173) (lf 136351119769646) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 1004418177033715754) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 103358120001574) (lf 16980599027) (lf 16980599027)) (lf 13087473688))) (node (node (node (lf 9740205143287027277830) (lf 837753097467297816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16443138197) (lf 9298140903429819285568) (lf 16443138197) (lf 16443138197)) (node (lf 1135030266232520860) (lf 1098989367538212938) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018097) (lf 8707854098070271393852) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944596496403) (lf 9150666008041444212760) (lf 15944596496403) (lf 15944596496403)) (node (lf 11806492703664705601568) (lf 12818104328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 97862440861704) (lf 16846250155) (lf 16846250155)) (lf 3178809)) (node (node (lf 51131384569877) (lf 864793387331960876) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314768011) (lf 1004406080929234964) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675407238955417700) (lf 76972793987084) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3211625)) (node (node (lf 319523) (lf 7600959378354602573878) (lf 319523) (lf 319523)) (node (lf 134155184144532) (lf 1062954527366152242) (lf 134155184144532) (lf 134155184144532)) (node (lf 68727329235005) (lf 7453286339975785627690) (lf 68727329235005) (lf 68727329235005)) (lf 16644595832))) (node (node (node (lf 1155085) (lf 7379517368183718068248) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 8265105225299742343240) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 120952655151192) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260681)) (node (node (lf 3691192343) (lf 7084369465202851627036) (lf 3691192343) (lf 3691192343)) (node (lf 1459221259480481796) (lf 12818513928) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211051) (lf 1062952873400696840) (lf 7584211051) (lf 7584211051)) (lf 3178821)) (node (node (lf 6936696433977169445004) (lf 1008916274136809516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 999912930287337614) (lf 1062930883168428052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 765693306419363860) (lf 16712130803) (lf 16712130803)) (lf 3424627)) (node (node (lf 129204361715851) (lf 9150593966940080570422) (lf 129204361715851) (lf 129204361715851)) (node (lf 53332287348809) (lf 14965997624) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527037) (lf 9003074050948594499626) (lf 139104664527037) (lf 139104664527037)) (lf 6715317483540607893520))) (node (node (node (lf 5301985295) (lf 8265006119719660945432) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 123159932829786) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 134153237332072) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 48929945329673) (lf 8265006121918684200988) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466157489704943750) (lf 105012756004876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211053) (lf 6936642381429482881036) (lf 7584211053) (lf 7584211053)) (lf 3260753)) (node (node (lf 1319055) (lf 1117024657037197356) (lf 1319055) (lf 1319055)) (node (lf 1513271052682723344) (lf 122610311200806) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 70926621024313) (lf 7231970434992514236436) (lf 70926621024313) (lf 70926621024313)) (lf 3375485)) (node (node (lf 11142328850567594852366) (lf 123157785346106) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 105015977639996) (lf 67626206978123) (lf 67626206978123)) (node (lf 909407) (lf 1098976173398753330) (lf 909407) (lf 909407)) (lf 7379562399781945344016))))) (node (node (node (node (node (lf 90119) (lf 7896107262643771342864) (lf 90119) (lf 90119)) (node (lf 1433745) (lf 9150566947541339553850) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357895706) (lf 1098981670956818492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 103361072824376) (lf 2105567) (lf 2105567))) (node (node (lf 13892706443) (lf 7600959361861928157208) (lf 13892706443) (lf 13892706443)) (node (lf 35738221912093) (lf 136354475212896) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 666609712007053320) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 84628054252196339615170568) (lf 9298059818845317169180) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7047028807) (lf 122604942196748) (lf 7047028807) (lf 7047028807)) (node (lf 13577380161132323242088) (lf 846753699786440716) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359063)) (node (node (lf 1564827) (lf 9297978763947629002798) (lf 1564827) (lf 1564827)) (node (lf 12470512453668972421186) (lf 129757338239014) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140754200477940) (lf 9002857866071852417044) (lf 140754200477940) (lf 140754200477940)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 702645107706527768) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 1567320846489067548) (lf 1062972120760156228) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067521) (lf 1062970465587003448) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570207763) (lf 9150512885654113337368) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 9150666044325327929434) (lf 516155) (lf 516155)) (node (lf 13282196226605860028488) (lf 3758407688) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408175)) (node (node (lf 12550643867) (lf 9298275991627431346204) (lf 12550643867) (lf 12550643867)) (node (lf 1646788) (lf 122604942589964) (lf 1646788) (lf 1646788)) (node (lf 16577880243) (lf 76972793724940) (lf 16577880243) (lf 16577880243)) (lf 3318163)) (node (node (lf 6509830161) (lf 8855274924974350483510) (lf 6509830161) (lf 6509830161)) (node (lf 14161584277) (lf 1062972119015325738) (lf 14161584277) (lf 14161584277)) (node (lf 16846315707) (lf 134148203675686) (lf 16846315707) (lf 16846315707)) (lf 105557613084716))) (node (node (node (lf 5033517067) (lf 981868287690637336) (lf 5033517067) (lf 5033517067)) (node (lf 134153036513428) (lf 9298239982621621616704) (lf 134153036513428) (lf 134153036513428)) (node (lf 778319) (lf 1004423677276291154) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 891820484265033796) (lf 3162371) (lf 3162371))) (node (node (lf 1243008891726479364) (lf 864776894657429532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 614467) (lf 122607492284424) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 111055640920072) (lf 68727060930605) (lf 68727060930605)) (lf 3391803)) (node (node (lf 85837127663781805736230924) (lf 1116994970222805036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058124478159274122) (lf 945860935041040404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 1062926485121990668) (lf 16980549875) (lf 16980549875)) (lf 3178861)) (node (node (lf 56628003266567) (lf 123157516910646) (lf 56628003266567) (lf 56628003266567)) (node (lf 103367511432038939215151126) (lf 1099000916571226162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852565098911132447113276) (lf 1062942977796014122) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 5756068777307456864272))) (node (node (node (lf 9887580933094851559428) (lf 8855256894083166552088) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 117661569302606) (lf 1531963) (lf 1531963)) (node (lf 827459) (lf 129755190755416) (lf 827459) (lf 827459)) (lf 3260685)) (node (node (lf 14429642899) (lf 9297978754052024352796) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 12818645000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 1062957271447273480) (lf 16175194347) (lf 16175194347)) (lf 3342661)) (node (node (lf 8117414157133615890572) (lf 15033172012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7583948873) (lf 105014769303590) (lf 7583948873) (lf 7583948873)) (node (lf 16577880247) (lf 8707664924895688933396) (lf 16577880247) (lf 16577880247)) (lf 3309941)) (node (node (lf 1053944579064422538) (lf 7379562422871689527354) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 66526426882073) (lf 129755190755384) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513899808129212) (lf 846774592386596914) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9297861653864642740240)))) (node (node (node (node (lf 1138823) (lf 9298059812248247402512) (lf 1138823) (lf 1138823)) (node (lf 1581201) (lf 9150666026733141884986) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 909834889686761540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 107759119401016) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 8855337958876459368472) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 138555109113976) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 846753699786227720) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 87971199107220) (lf 123155772080156) (lf 87971199107220) (lf 87971199107220)) (node (lf 5973286981) (lf 882782499154460684) (lf 5973286981) (lf 5973286981)) (node (lf 1990771) (lf 765688906225369100) (lf 1990771) (lf 1990771)) (lf 3178841)) (node (node (lf 1826967) (lf 109962840309806) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222074355730) (lf 105014769418282) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181909238) (lf 1062930883168370708) (lf 17181909238) (lf 17181909238)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 8043483061248158040088) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 8265069192104676802624) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 945864779774967878) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 1099008059235991608) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013723795) (lf 8265123213309972791320) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 9298276037806919712880) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 93462246801416) (lf 7181262891) (lf 7181262891)) (lf 3227955)) (node (node (lf 12550627467) (lf 864791188308672556) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 122605478920212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007157) (lf 7748479264659274694668) (lf 2007157) (lf 2007157)) (lf 3490145)) (node (node (lf 12953329821) (lf 105565330604086) (lf 12953329821) (lf 12953329821)) (node (lf 16443482261) (lf 882810542271004722) (lf 16443482261) (lf 16443482261)) (node (lf 2072701) (lf 1062952873400696870) (lf 2072701) (lf 2072701)) (lf 13423370312))) (node (node (node (lf 13624254603) (lf 1134990677302935576) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 119860189937736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827023) (lf 1062964973599031378) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 1062957271447568452) (lf 3285391) (lf 3285391))) (node (node (lf 1220755) (lf 1008892084880769052) (lf 1220755) (lf 1220755)) (node (lf 1663171) (lf 122608163454984) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 129749620293640) (lf 139104396091627) (lf 139104396091627)) (lf 3375425)) (node (node (lf 121506572230797) (lf 981890277923356716) (lf 121506572230797) (lf 121506572230797)) (node (lf 5302214671) (lf 122605479329812) (lf 5302214671) (lf 5302214671)) (node (lf 2040053) (lf 846758097832951828) (lf 2040053) (lf 2040053)) (lf 3342701)) (node (node (lf 1400875) (lf 8855364996966898057270) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 122608700391480) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180221) (lf 7453367404769078444074) (lf 139105067180221) (lf 139105067180221)) (lf 7379382255796850196496))) (node (node (node (lf 85771571798154) (lf 102264782405656) (lf 85771571798154) (lf 85771571798154)) (node (lf 138001394393259) (lf 136353267253326) (lf 138001394393259) (lf 138001394393259)) (node (lf 942147) (lf 134148203995224) (lf 942147) (lf 942147)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 8264979100320919928860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023060679) (lf 129749620613128) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 6980042760) (lf 16040943791) (lf 16040943791)) (lf 3162443)) (node (node (lf 778273) (lf 1117005965339246636) (lf 778273) (lf 778273)) (node (lf 7583948817) (lf 12818251814) (lf 7583948817) (lf 7583948817)) (node (lf 9150697582724241866934) (lf 909808493555810324) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3424633)) (node (node (lf 59927477723149) (lf 9150449853951027707962) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526426767385) (lf 134155384815672) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056879) (lf 8707746006181656166450) (lf 1056879) (lf 1056879)) (lf 7084369458605781860368)))) (node (node (node (node (lf 1597579) (lf 123154966773776) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 8043681241621995257920) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1062960569982206008) (lf 2023615) (lf 2023615))) (node (node (lf 10035172900632860393480) (lf 117657945423896) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980091067) (lf 9150566958536455831630) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1062926485121237000) (lf 16577781959) (lf 16577781959)) (lf 3260711)) (node (node (lf 10738671764) (lf 9150512887853136592924) (lf 10738671764) (lf 10738671764)) (node (lf 57729259970569) (lf 1004413776973873164) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435)) (lf 3293529)) (node (node (lf 2214830105) (lf 119858445107246) (lf 2214830105) (lf 2214830105)) (node (lf 16309248211) (lf 882798991828877354) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 9003074038853966594068) (lf 8389615675) (lf 8389615675)) (lf 900799095143686160))) (node (node (node (lf 9739988966106397196292) (lf 9297861658262689251352) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16443220147) (lf 8265123235300205346880) (lf 16443220147) (lf 16443220147)) (node (lf 15101304989) (lf 111063492919370) (lf 15101304989) (lf 15101304989)) (node (lf 17249050865) (lf 1062952873400926268) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161436819) (lf 8855446045267516456984) (lf 14161436819) (lf 14161436819)) (node (lf 11806208975238779568160) (lf 122604941836296) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 93465468026888) (lf 15906726059) (lf 15906726059)) (lf 3359031)) (node (node (lf 51129237069845) (lf 1080963973643681836) (lf 51129237069845) (lf 51129237069845)) (node (lf 129207314800843) (lf 105013293023252) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 9002857861673805905932) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260771)) (node (node (lf 12953329809) (lf 8855301946572114755638) (lf 12953329809) (lf 12953329809)) (node (lf 134155184259220) (lf 122607492595762) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926889492573) (lf 129749620555814) (lf 70926889492573) (lf 70926889492573)) (lf 14631329882))) (node (node (node (lf 13624369291) (lf 95667712540696) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471084095537184) (lf 1098993765584724050) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 129749620686936) (lf 3178761) (lf 3178761))) (node (node (lf 1286293) (lf 95667980976156) (lf 1286293) (lf 1286293)) (node (lf 1459205866317692932) (lf 115461539381256) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16913375466) (lf 103359999082504) (lf 16913375466) (lf 16913375466)) (lf 3506497)) (node (node (lf 121506840682637) (lf 1135012667535654956) (lf 121506840682637) (lf 121506840682637)) (node (lf 113813078204559) (lf 81370840555540) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 765693304271880212) (lf 8121147447) (lf 8121147447)) (lf 3457393)) (node (node (lf 58827026554891) (lf 9150566945342316298294) (lf 58827026554891) (lf 58827026554891)) (node (lf 1108007568553951382) (lf 5906096184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653501) (lf 909820590197129258) (lf 141304224653501) (lf 141304224653501)) (lf 8855121781696298680336))) (node (node (node (lf 10470162573) (lf 105563317338136) (lf 10470162573) (lf 10470162573)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1098999263142862940) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 48929945346057) (lf 7379562406379015110684) (lf 48929945346057) (lf 48929945346057)) (node (lf 7896134315035445444742) (lf 134155384815624) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 1099008059235991560) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178833)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7584096273) (lf 122608834625574) (lf 7584096273) (lf 7584096273)) (node (lf 66528306077785) (lf 81370840236052) (lf 66528306077785) (lf 66528306077785)) (lf 3539321)) (node (node (lf 1351139265865949196) (lf 8265042167208377647162) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12691900407449987383320) (lf 1004413780195098684) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007711) (lf 9002956961756329164850) (lf 1007711) (lf 1007711)) (lf 8855274904083629555728)))) (node (node (node (node (lf 1409359877) (lf 9298167898639304491024) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357227327522) (lf 9298059838636526469184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605853) (lf 107764958167108) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 6980042808) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (node (lf 16980091037) (lf 9150593984532266614870) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 846758097832804360) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375405)) (node (node (lf 6107127827) (lf 9150593952646429409308) (lf 6107127827) (lf 6107127827)) (node (lf 57730333745161) (lf 105012756414476) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846332147) (lf 846753699786588172) (lf 16846332147) (lf 16846332147)) (lf 3178845)) (node (node (lf 2214797329) (lf 8265069182209072152622) (lf 2214797329) (lf 2214797329)) (node (lf 14832787653) (lf 105014769680426) (lf 14832787653) (lf 14832787653)) (node (lf 16980599019) (lf 107756703383590) (lf 16980599019) (lf 16980599019)) (lf 10469269532))) (node (node (node (lf 9740205143287027277828) (lf 864774695634173976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1548437) (lf 8855446067257749012544) (lf 1548437) (lf 1548437)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 9003002003250161090620) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182728842672787832836) (lf 9298239960631389061144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705568800) (lf 14965587976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 1062947375842476040) (lf 15772246187) (lf 15772246187)) (lf 3277113)) (node (node (lf 51131384569869) (lf 900822184887795756) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398212802) (lf 882810540257738772) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1675407239156768868) (lf 1062926485121859596) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3228009)) (node (node (lf 352291) (lf 8265042165009354391606) (lf 352291) (lf 352291)) (node (lf 1761367) (lf 1062972119552196658) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 9002812842170206535722) (lf 68726792364093) (lf 68726792364093)) (lf 16912449571))) (node (node (node (lf 24740152582155) (lf 100065759117336) (lf 24740152582155) (lf 24740152582155)) (node (lf 66524279136281) (lf 9150548940839411433544) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564941984) (lf 122610311200856) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293449)) (node (node (lf 5838675991) (lf 100066027552796) (lf 5838675991) (lf 5838675991)) (node (lf 13423386818) (lf 6376062984) (lf 13423386818) (lf 13423386818)) (node (lf 7584211047) (lf 1098981670956531720) (lf 7584211047) (lf 7584211047)) (lf 3195205)) (node (node (lf 8117288054694580748428) (lf 1135017065582231596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998050958) (lf 1062972117538930708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 9002776801278559600660) (lf 16712130791) (lf 16712130791)) (lf 3178869)) (node (node (lf 102266259726474) (lf 9298167919530025418806) (lf 102266259726474) (lf 102266259726474)) (node (lf 66526963769431) (lf 122610311200824) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104127525053) (lf 97862440910898) (lf 139104127525053) (lf 139104127525053)) (lf 7084252365015470014480))) (node (node (node (lf 9731956875) (lf 8855301930079440338968) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 134148204068959) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 48932092846101) (lf 8855301932278463594524) (lf 48932092846101) (lf 48932092846101)) (node (lf 1646665) (lf 122604942049292) (lf 1646665) (lf 1646665)) (node (lf 7584211049) (lf 666609716570521612) (lf 7584211049) (lf 7584211049)) (lf 3162451)) (node (node (lf 1564833) (lf 1135039055815114796) (lf 1564833) (lf 1564833)) (node (lf 1513271053890682896) (lf 12818645030) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 66527500640313) (lf 846758099712180244) (lf 66527500640313) (lf 66527500640313)) (lf 3391869)) (node (node (lf 11142328850567594819598) (lf 131953878499386) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398212635) (lf 1004423675799896124) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 9003074055346641010738) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p22170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32335c6cd0cd5198636686608d6b1b3435a46518e4e194238bc7270e2d19a639386688eaf1d643ab46a38eb21a8a28dc7710a351c263b887088ea31e043bf46c78f021b1a350c7810d411cd63c587348ca71e2c329471b8f161c6a383c78b0e0d1b163c586c48d6f1e2c35b47398ea21d92392c7510e491c563a887148d7f1d4435f47238ed21c8a37dc7690df519963b486648e231dec38846f98ef61be2349c7790d25191e3bc86468dff1de437f45ff8f1e17fa39bc78d0bfd1cd63c485fe8a371d7428d44718e6e11c2399c73508e11a4e39984708d231ce423841778d2605da346c69102ed194e3468176801b194c00646518ca20032326c64d0019191e323800c84d70a9c135440988861022202c44308090f0e22283c2878f11141e343cb888a0f2a1e2c44507890f2622283c886a7111c1a9432f858e0cba199c2c706650cb6163832c871b0b241c644578882115a789c1a91e2533661578cd89d13112c744446188921182781c2ad1e053b9e2268ee69e0b0abc7824eb18c663ac2772c4af1dc93b1e1678ec69d9f14ac7674eb9859e3ae2748c2c31d213ab60d88eac9d770b3c75d4eb788963ada73dc2af1cf539b62198e6c84070acc1014363889e0d8a16fc2cb05bd103e225840e868f0b3c1a34341859e0d0219fc2cf067d0d76227835c86b7113c1ad4361889e0d8212ac2b104a90966158825884ef0abc13b4271855e09c21cec2d107390bee16682fa87b711341ed43d9889a0f621ebc44d07ad094e158825284af0ac412b42fd859a0bf217cc2cd05f10bd616682f485ef0b3417b4343859e0d0a1a2c2cf06890f4e22683d287ab11341ea42c1855a0b0220bc44b082d104e22584128823112c20844158896105222dc44908b51166224845888bf112422f4e8d889a3a32749c2b11d2519f63b8867c9e47034c087468f8d1e05da790c02705b51c2e398870a8d731dc435c4f1d9e3a14ea78fc53b05b63c7637287669e3702947874f198cea1d9a78bc4cf08f13c562d1859d04610226044808500350b6e16182da9e271104319845688bb10d422e468b8db61a2a783c1a91e0d33662d18270994313a427384788edf1dc43b74c9399b2324c09e813f190d324e65081391925336664f8c8f02763362788c6030c161782787c2c3004e031477182da91e7251c48088f304f6234a786c44d0ad20bbc1ec4f0b910221c413d884c9e0f110431984571d6639aa4a3cf0712aa09f44a34273855e09ca784c181031e043274cce990356060c0b0422183820882783c281050e27ba782c5a304e53c0e31d82c09e03123401684a300763bfe3a1865f8e4e197a77ec2ad03660a7416041ff80f207fa13ac2af04e93bee15785a304e93be609381629def12fc02c81e49deb11fc25144f389e613bc23c41db837e010c0ed44618c821182779c805120a018c4ac464983da1922778c3ef14b929961f383e107ca299267fccff020603f467d4cff9a4603ec67f4eef862e11fc16d4eed995e355c07e8dc49dd7182c300858e9dd329fc546841b15093b9e07183d685bb009416e4ee5837e011c0ed42dd89060b72324c483095a0b0c0df8043004a1922372c7270dc919d639386749dc71b9c33bc6cd0ced0d7e224808306bd3b86156864503760b0276fc64508bd3b7627182ab00f207f215ec625054a06a414482bc9db7189c15d42d98586120c16c4ed9859a113c22682fc9da319147684ed781fa031276ac20300a602341a146ad8ef21ab2769c967098e2a22768c4490376118208bc0830139044e089817b022d3b3e05b839c84a30aa41284ecd8b221b7a758c2a51d613b2e01082d89d930b34017808d05f93b1e02783409d8b1134075801b02460652761c37706d62042760c6cf0d4b1e2c3524ebf82fe064404e472b8e561a0e3c086829d7b167c2ce84789d77013c1a145eb889e02342f54eb9809e0d1275bc5a5072e104a75ac4bb08f13ace36b872f8e621cba758c1a9057d3abe15785ab09ce1872756c449086e11720b3c54b0bc905960b2817902cd3a7e2388e9f0999196605280c68b231dec32c458d8b22180c2c64eab82b601d2754c6370bc13a9e2dc84cc9d4b007404980689d47177c26c42d585860b52750c4711d3f1d1c3bc87329d3b16e429e4e9b85860b7274cc1ab02213a5e16c84cd1d2b1b843a5c7690e951a6e2dd853c8c93076c34d86490dba0b72749c56d01da095a748c485004e0b72747c0a7018d3a362b680ed07ad19ce3a886728ddf1bbc3bc86628eeb161433f87310ee93a2e25b8479002e0792744c5a108253a1e026806e9d0b11242304e8389561332740c53b08d6128a73fcd6b048235ea73ec241046635a273dc5ab04e139e635687790ebd1c1625186958e0a1a522f5c4f506bd17a62f486010bd539de018801a9ceb113c1af4e738ef21bba374c6490dd11c163bc873a8d871de434d46558caa1b0a327c64f0e090b9e24682e68e7b128c325c64b0e791ac632786b08dd7192c37546af8ef21a5234ec6af0ed21a72738c48f094503ae07380eb003539be07480e5003539b62d08129082539ae15282bc9cd305ec0c181629ccf227c54383e114f114d623e85790a6938c67338e31063238ca733c3130622336a732c6090c02049c1394e639c0e140c7044e6194a20ddc4024e5f86e20d9c53542d785860b5a72ec1a90575) (q (ReplayFast.packedGroup 6 0x3c643b84b8388fa2e0a376c64f0dd93fa61f08aa29713111c03e81768f971f2c12e87cc9707145455e4b7f96fe2e0c636857918c12e0e2bf857b18f92dfe5ec8be10aee2faa5b9c4b51d712dbe2c38e6696d7040c01d42e5891a0b925b3c047095e0cca596c5df02b60a8257ec31105b52af62bb853a93df0a1449e4955855e0ac4463c0b70a5608c2461c5af09a121b6522825f136d215646188c516ce2dbc15786090562185c1568b7f10aa2cb41228239047e2e242c48b6b16e615e44798269135203444f7825b1e15215646188c516ce2dbc0c682af02fe0ac415680bb10aa21b411d824116d62dcc1348abd021a03ec42d883d04ba0a24785854d10e521b605d8b7f118623145b38b6f031a0abc304817f0c2e0acc5c485890af22af408680fb10b221340e8887090ab02ec46188c516ce2dbc0c682af02fe0acc1568abd021a03ec436885503a220fa462c2af05663f82461cb6f031a18240bf8617055a230c11f8241165a2e244628b7f0b1215e455e810d01f62202462cb7f15fa230c11f8b2d004609045c4823316d62dbc23e8fe891872bf45b782af02fe061c15882ad16e62e0c4aa8245165a057409c88c3118a231c12e827f11e6153446a495595fa2dcc5c18b6f055e18240bf81870562185c1568955165a057409c88c3118e09742c488f292ab2e2457e8b8316de182430b8b7f0b1215e415782ad11e62554068884c970707bc0f48b8292ab0ac4156893992aa096c49c4b8397062d9c7f5c2af05663d227f4c515014a3f9c11086b30d5a19d43af80c504c214ea7f3c25d04b63f960628f190a753f8e021806a9fc301340ef4fdf831a05fc08a4fdd81fe03127edc6090c2e163a7ecc6090c2e162a7ebc5150a753f5606a81109f830f9c7e04fd3854e165c39a4fd18b2e17127e7c6411d393f360be8e749f970c5477a4e77832a02c473b4fc9826616b42094fc780fe020400d4e97886e18fc74b475983761d627e2c63f1d093f0e21081449f83037c2aa83c69e73230443882851e713efe20d8a809f7339bc00d822704ad08ae11582729daf067408e841d1dae115a365c19d0d953b4e7698a849de33bc4715857b1cb53bc62bb857f1c5d2a7e53288b9111a0f8c4554a6594ca3bc454f48899f722222466c41b084223327dcc3eb1f713ef607683da9f77106c41b4a5f83460422444cfbb14be0fb44444fbb87be0f844484fb987d20f7445640b587da399a058c0b50162065279ac11d1e693ede1c883d29f6b2284210882c9f67035c0ae4fb1855e049c0ca4f5f811613ac7af4faf824e09d27d6c0351ead3eae460841b11653ea631784c70b2a106c2e24fa7835e3c0a7b2c1e309da3d927d2c36b14dd3e8e27a808d06c13cde13d81d11e6d3e7e1358f9f1cd53e860d48edb83a209ec2cd81211db609ac7cfc6c70da13e760268f9b896e078a7ccc4e304f607440fa869f0d461a9436a81fd02da3c027aac2991ea93e5e0d48eda9dbb166c76e46cb8236166c20e826b0d9605127cac6bb04a13e4e1c883d69f2300ac0e64f8f806a04227c6c4bd03c93e2e2ca85c49f1319fc35d4f8781ca094a7bec3910c16104a76ec1d11dba3df41354f85824e058233dc67b02813e0e30086051f0310547bfc1851ce9281e2cb8595140d1e1e3c381448d971a243654f7d8d8e1a9a79cc11b0b2e3ce40a24f7b830a10527bcc64b0e653dde1c88e8c9eeb19ac3734f738c961b7a7b8c1ad022d3dbe0d8845a9edb0ba41ad4f6b8372116a7b4c2871eb13d9e33e86d3057d3d9625f8e749ec7190422c445d837211727b0c21309b13d7e17683609ebb0ba41904f5b842213627acce6b028a1a2436b45278a4e15ba326c6b10c99048e091812500353d5e06e81089eab049c77d4f53824603340b04f51899a1d3e335874e9e9f159430e4f4d89ca07f27a5c5ab04e9117631c845c9e670a2c7994f49896e07827a3c6411d593d163138f439cd617147a0c7510da13cfe3668404887318e421c4f3d8ab603841e44f3b8d061a3a79cc5c50f0f1a2c3c34f3782423cd62cd826a845f08bc1294f338c4e39aa798c12908293cbe0c2809c9e5b047420f84078b2a101a795c1b1086e116a72ec7530d4a1b1472e81fc9e5304cc2d684149e4f0ba41ae4f2585d20d8430983d89e47066c780c6311cd53bbe0dc8e84887310e474b4edf9cd607dc35186d49db718cc7354ed78e56051276ac6470cde0312765c04f00e93a9e2d084148eb71b643ad4e9d8372117a33dc6830cf53a5e0d8845e9cfb19fc36b4e5d82e209aa3c7c6e50d211e360bb87368f17121478f41ab83563c8a3c4c4eb0a191e0617483d88eff0b0c74b477b861a3c023bcc2cf1da91dc600f8ed68ed3120474e476589023a9a22ec44908b91d760108eee83ff0aac0ff475988923b7a398c2a51db51c9e1618eca85cf0b141734659804e19620b3c63502cd1c7611f8e7c843b070410e42bf854a0afa0fec2ab03f907660df81d8866b0b1c19a42e5858a0b920e6c1bd0399072e0de81ca86630b1c19842238382088a10fc1c1043d1b6e1528e5c85770a9415d42b9854a0ae215bc2a5056d0b5e01382d687170b241c5438785920e1a1c7c2c9071d0e261648388880f110c20346d98db61b62355c6db0d5505de39881768d131cc434446f58e621bd2366c7310e3919b6398866c8cff1cc433f400d8d9a) (ReplayFast.packedGroup 6 0x2dba060cb59018203f45754b6f96de0304224844d18ca0f9c1f68a7496df030407886070892113430a8b6f18c93136011813b0191308e0f6902697371134225844f06820cfc00a84770739218e5cd86e68183030443180d516b12bfe225844f00b212fc1a3486381763c24060d0570b5e218c57f8449089610f409a889b18ca41541ee83ab075e0e846118b59189a009c16b80a701814166224844f20b1415e82b86190c0e1124286905b113641761b5889ca0b7113c44a50579142218c2ed9056a0b3228c1ef88a6a0af2bfc82ac6070892185463285871fe9414e7a085c0a0a311342259044a09b1134225844f05ea0bdc239800f068d320612285e098e715442f24be59e3214f2431cc730c0e218c5f2860f0bca0a7c640844b2097226420e882c9903112444d4be598e61124303861510c616246408be5209a413c82588b8a09f106c450504d8896181c30a88630b1232045f288b3209715ec632486398e6112422588630aa23eee7dd904b115e108445a504b883a107c45d486397ca31cc0c0818910c63eae06b816090c7063c30a844b053e08dc14d82571f56218c43d825d0a9e22ca7d5c44908963eac43e886504ba153c45c4fab8836220c435825d0a9e3eaa824c07d1e9940f6226844b14e6106c53d4115831e060408a40c19dc60302593c7110dbd2bfe57f821316431134409844d089e2c841b68a66964311242268a7495ff11242268a7515fe1134227836b14cd2bfe2268a76956f18c415c45c39e82170a455c18f089211340c08ab707c60fa41f78fd511552ade632831d15c129962b88449089a0fb4532475d964e11fc81e8b210eba412416d86e70dbe192c3308ab7164e1124226844f15fe123c01584a1007600e41f683e706de2a42824c021156d1d763ae8b26a08f02b41ce503f8e721d023aec2c3207e1d0c372875d156d41161688ecea087112c2279041896a0cfa81fc47f15fe123c251903d862e2ada084c55501be18b413082bf0da619f4384876f02120f241868584a07716b409982749e87189c2ca8f42a0730a5c7824fbb905e3eec41850378c7a163a81acf730941407618a847f20393cbe0bc8f2e957b11f455e503383723f12461c4f91185409602290248ccf19cc3334fe78c261432750cea10ecd3ef62bb83f09d1f04e47474f59896e135a785c4b709a93a462b48478989f01140344c4989561d9e28184ca8ddb123c01581ca8ceb01142558330871b075409c87670cea3a3a173c38d0dda0b9a0edc4ad03da076a601c5a30bc52fe62478f9097a70c7428184a0973719dc0624b6180ae016413a4b5b8ada3ef25a3c32705e92cb615782ad16592cee32986ce9663066c7ac4b1984962f9a584c0a90a320e3257cc0fd0075283625a84d694131b643bb49879412283420e88f4930318b415f4949851625224a3c46b0441148e015901883af191c33741c583ae08e481a89550466148c0e28bcd166e2f4c4a38bc8838b148c11981d7047608e481a895510aa06f40e28b0d182a2fc446282c90a2607545ca875f095a1a4c2478c1e838b21540de82c3038a2d1c57c8b3b0a2623142dd8b310a7a12b43af8693091e2d520e2c2c30c12130c30885e30562185c0138b191892144c0538b09118a16245d28c0103d616ec0ea89870ebe26040e2825d12752c265848947928e07524c3c2b105660ab44c68fe7130d2c6630484c30c22178c30b85790b122d6c2898b1917f223142dd8b9b03d626025adc53b128f1d9c3728e908a4708ec11c90350a45075e11d8239206a075c291d03316c231f42918beb15e60c4407d8f0e83af08e481a8955055e182430b82ad0a5e40dc0eb8b5b189e009c053851317ce08cc6018589128e31ea0ebd03503ad2b5e2c4857911e5075e7f58955047208cc0eb8b3117362e3c01380a715ae031407d8ac095af19cc3718e9083af2b5c59b8bd3004e144c05382c310aa06f45f08ac9091e1d7401586dd0d5e191c34981d703952b5e7858b3b17f2029c6008acd15ae0c5c78749478af2251c29d8f19018d3c2e297818d0c1205fc30b8589021a3c2c6248b5515ce029c07d83131e1d3c2e15782ad0af23c2c56b8b471572144c01083171e3d2b5e2bc802701f62b5c28983111e3d40de297818d055e18240bf8617055a08e41198b3f17e22f3460f858915a204342bc80fb1e1540d681a847d090a307a81ad03308fe08ec63e5033847630a2818c01500e540be00780728a47027c291502d802a01d249ec02b0626406234dc02b01f600da0eac5130d35071642a81bd055e0ac4156892f127a07140ea8692a05711dc26b50298af214ea813c4ad0ec940961fc8332a0470acc1568214a04300e480fceff094140762bf84a298ab3154010801d161931565688025156926b64d6825f1439148e05382af05622554118852318a9406e0218045172a4004607501980420b6c7668038a02f029459b50158dba0b6a809c0210dce1b7c330864b0076097c77a50118cc200ea807c25f04c224ba806c47309ad402e23984d0a01313e426a500788e61352802c02d0075400e0218068a0030abc15981e7897e01640f34fff8e161cda7fecf7909453fee2568692816b3fd453a80b5112d3fe625783309fef227c7f8cff113953fd61df8e6707be0f9c44d4ff387f224327f8c25b04be28aa7f7c32505bd3fb60528b830ee3))) (q (ReplayFast.packedGroup 6 0x2bfc46681ff17422e64012847b0912123c5b441ff919a0f04060847b15fe06fc0ff846f08d6143c7f48b21068e08f460d8c1715fa1cec25182ff06164134606423d8a1e3fa4235847b004a12246228519047a2eda244c3151f963dcc16d434798e21d9463c41ff919a0f04060847b0c1e181c30a81ff0bc2161c1a389170f1d0d1e25681ed037e11ec4558c1d185a16e43e28e9e83ff12b40df847b068e3fa40ff8c1711561cf41648afd209a1cec17f84a283ff12b40f6804308f610fc0128b870912122c24788d316f60c5416d877f0c921b7437385b70b660a9c361866b0bfe076480186ab03fd0d1e25681bf08f6112c227847508ee14841a3800f1db21cf45c3848f091a2dda5c3c47b0f1d1cf660b88ab18363034164873306161cf23c7c2c3095a06fc3c74b21895a06fc23d8b8705862c844698c470a261e3e3c782dc970f12b40f681bf08f6305c4558b87183923361e088cc970f0b242dc85131d3d2b3e56786e0919b2bfc06088cd0aee2e8460d8c5f16430b0c6118e9505b92336466824518e12336060857f17be030457f82450ec9126e25681bf08f60b0c16d86dd0dc21a4c3a5849b09951d9623d8c2d1752009418a82db03da12b4373877f0cd63f8c09a88cc87830304303861507620eb42c383c118e2299463c80c10c32181c224850d0a06114c55543c18c2a0ec430385870c1e0eb42f08aff018211241e08ba3174216e42bb845315590f06307860707620eb42f083a715fe030425681ed037e11ec02e860f0302062411f82391f6609d453283c10592144c29d875f0ec61a4c3a5876511a50f06224844b17f6311c5d985bb04d2261a1a0c0c116be0d0423f847d1826309a1a0c0c106562d7c5cd8c5315fe2e9c5908b870896113c19f84a90682309c0129015059206fc349851904722efa1a0c44b089e0d04007833f08e63b64619860f0c0e112422683b1075a178463a8c6b078240f453a4c13876232125c3c48f170d2c8617f904d18660c2c6354afd895a1a4c28c8513176208f46164acf8e961d9a4bbc97b083a25da466c4490896107c466897492df08fc60447eb862e1c9a359c47f15f90cae359832b164225bc3f583ad01823a0c6138e9b17d21b743578b8715e22fe4247802b15870c5c809496f8d66017406086190326181c2248181089e140c2868a6d150a0db404e88188fd70eb44b746b396420cac1d687eb12de03041d68e830746183c0c486150d6608fc12282391d3614b413986dd0dc61b7c35787390c962b0c5f78bc7171a2bdc1258bf8958703041d68e8314ca03046098ac3062e3bd4235853a95872b3c0f48ac29827030430c844d0c2a113c25b8e8b03ca121c24c800f09460bfc17b46b3875a0e8c60982c7008a305c11c8bb118b22dd456a81c101521acc01586509d0711fc23e8245185925be012801d15a91fae1958b21075e017406081930c0e11240c08615089e162404e8a6512de25e41b687ea98cb12dc0f24c59982e2ec40548519179e08841258b74987f06a431982bf1d663c4a61ac1c10d26146428a8b4b07422d92590c05d0326063c224818115762d3c087809d01261f4459083e1102d2d665b783ab16ca2d3c28985771ff92a660158a988c9f0c5c55d432b80ba06040c4864f06562d4c0af8b5896df123c5974b5996ca030430384490c2a2d3c2c38577186a2d1e489841d150d0e0e18f8aba8657193c5ac832b07062d1c1d386070c2a161c5b78449089a30d47338a8701a610744894c3588962a025b7c44b188a0fe45404b4796b2193c1958383074e03045a38577188a0fe402e81930302112c570809d012620525a3c449089631c462c83f914fa113422583df14e5299653285790aee2f72532cc710afe2fba1c1c0c1187e29941c185771871299630386150b0d0e0e61c844908a62a1a171c38305c6191a455c48f16e90cae327832b01822b545ba8c1b063e30b42bb847d091e128c3a0873916de0eca195c6150c9e181c2c38b59018211fc532832b0aee2dec570802b11562a6604990188657245c1954a65818229942478b8c94cb03046388315004a11fc74d86e70cc21854303858706560ecc7f4847515320b841908a65200a2bda54cc44d089e2d1c61a491788fe11ac2478b8d004a3c7474d432b804a11fc161844d0896319461f8c711d361b747398e8307660b447678bc703821a4c5408449089a113c1958a99152610741f0891701a641627f4c44d0896411a741c44d089611b42879025208e3162632c02508fe3a6c3718739076611fc5b7c44d089602b41ce850f0a752d6632780c1187631e4022847d11a62d645b78c1d1d361b7c3258c5f0aee3f2a5b7c0c118f211f43038615074e311c2c38c5f0aee2dbc18f8ae496df234c163844908962dbc5be8ae5037a00ac251873b0e86191c32f83831fd200ea5b7c44d14f12d6600e8ae491a7123c5be4747896e134a327c05d018206040c4824516a6057c327854f04822cf459c813f169e15fc469464f848a2d4c5a2864f16be090459e81e9166612dc30781890476154413986f389a608240f0464f818211ec3278b4b074a2d040128e9b0dc21d2c5ac8c648c9f12ac06083f9204a1bcc739864f0e8e2c2459a8b6f03de31961208b3c96df11ec74185bf046e2cf25acc5bf03de3a0a060c0c118c92bae224844b0bb610f2060c0c1048a) (q (ReplayFast.packedGroup 6 0x1f1e18e83091c911f16188830119d51efe227808303291e3e0d081048eff107422b4767833606940d087c68ecb15c47fa8a7507da225a3aec1a9034222e239ec4ed08f11bce3068e748d6706743198f688d23181430685e08d0b18d42c3464f835e0b02324c54f0b1916de12e825b117116ce28a82208a6b1134225841d14e51406226890a89f70b8419244cb8a96161a087c4cb08fa2e3423f8b75028e02ec55f818f03020eac0878b7d16f603f41d580bb089206040c4844b0a01132e55f814716f603f400f84cb0ce2192c27d4501848215440b08fba89f72afc18f83af094615fc5b844cb818a029c05284cb16f214ac5b644cb889a112c04f80a7073a2de224dc0a71fb912362c88670891702ec0a344878dc21d2c26443af828e063c0c080bb0222123c5bd8b7101fe1854303858f0afe11242268ff511590e0e007807486571abc32b41c18056128c34a81ca82b3112c2278ec6828f0564060832b0706051c1d78b5f07562d04327847f07422d2c5b7844b089e3b1c5a284ab059208ec59a81c10a321a44372872715750ebe1d58b410c9e11fc1d08b4b05922dbc2ed823b09b2135c59a84f90952070428c8f790941051e060815907060cac08d86070c2a16245b28b390af211f45b7841908921134225844f1d8e2d1416383af16be12ac243827902b601d40268b33037e122c5a0864f14f2244c54382d5033a051c08a86dd0d0a399c44f83470e12037c2898511078d122e1cf82df16960bfc5ac448796be2d943078607167a178c2dd8a8e875f2d9459c857908fa2dbc1d7815b048e41445a585130876136427c84718a7640fc24f43af8c1e181c22481810312112c21e80750bbe013459e82c104ea23ca0acc3830656030430384490302062430a844b074605641d79043075a08fc5758239087a01d4741858920720b042d7800f009a2994479896f17f62e4c5fb85130a7e0b240df84af0ebe1a4c243848d1db22fd21d7c32b0706056430786070892112c21e83af047e178a1c1c32b02360e0c57d43c18dba0b521c1c75d075a2c421a3c1bf08f63fea195c60f0c0e0cac1a38c81068e0cac1c18245047e0f046428c790b7e30221e0c3c10b7216f411f8c04878331d42dd823f17fd0e0e1a3832b023603043038615048a16241c18c7917be15e45ef818f0c2a09645be89e5049608e45dc4383847e181c30a82450b1203041e080d7070511be1fc8bd08707060430382c1048a112c1c1846f12362aa451e828708e22f2a237c3830302181c160824508de2fa45e581eb17221226026807488df1124237841d14862ab414384718af23022237c18f0c2a240c493825d04b2239a1e0c449030206242258b2b160e058c2bc8aad1552107449343478656046c060860f0c0e1134225844f15f62dbc5af8b5308f60d1c5b285e10b723b1c5a282c709561efc3e08a8307f22d2c7678b350a2a11c439c853516710e0e224844b12ee23521a3c32b16be046c57d8b530c1e181c22481810312112c11d8241166a09cc0b08b3d0bce16fc4c38269166601340ef82071d0d0d0606b80768657046c225832b15f62dcc5a28341068e0e0c5b280c10c1e181c0c081890c2a08cc0b08b3d04ea2ce41608ad6870703045b2847d166612bc0df82c716de063c30384490c2a2cd428a87330c962cbc12b8b390b1215e412584a3093e0dc44ee434782362bec1a080c10c1e181c0c081890476090413b8161167a2ce4160854f169e15fc47943418c1e062425b804d03ca0d1c139823b06810d1e25b804d03ca3e6c14b829509a608347434341896e183c3038181031205842f28e870426134a195c60f0c0e062411f832b096e08e412282730bca1bca195c32b068e0e0c11f81890c1e09d406086070c2a091411c85890bca0f045808b0b16562c0c1a08b068783035c7b08076870703043038449089a18541d880d50b12317c5328e6686570304188832b004209145328af708fe0b5437186df0e72192c7404347847e062430782750182181c30a8b99183a2fcc1228239185a16242f28bb1179e0d062de82690af22842195c0c10d660c4436f864b048a299423f8ef508d6123c78f8b8c82370cac821811a861707a40ffc13f00d5046e08d8b4f02360d0419580c10c1e181c30a81ff16ca161c2bb830b16a617842dc8a8e86172bfc59984ad037e2dbc23d82cf06160e7c1c18b4b05922d62185c44d08962d041dc82c305ba3b3c36e8c35166907fe195811b01820d040ff83a116960b2457f8b33095a07b423d83ab16822b3c16e41ff8682046c5a980c10c32181c224850d0a06114c542411b81820d0423d832b15fe0f040ff83a3068e046c5cc88ab182e06fc0f684ad05923a8208dc0c106560d041e081ff0616046c57f83af175211ec012831505b61b7c32585770a06129a08dc0c1068211ec012832b078207fc185831505b61b843a586e70cd61b7436182c3068e1064303843f0c2a112c0df804303da12b41d7849b03b601a43bf8fe309961a4c2c382a704ce281c08d8285033213ec280848b02861a2c2ff434786160e8c2368347062a11bc2898519075e08e45e3446f88f6009416d86e10e962bfc5ce81ed0ecd0c2e1d1830b188a144c1d78c70868f0e8c60b8513075e30b2185cc1b15fe2e84161847b037e12b416e86dd0d26123c5bd423d9ee63bd20ffc3c10182) (ReplayFast.packedGroup 6 0x294a6dac0471ff132de4688952996300ac5884c59853a31ca3c5c0210f153126289853c96cb396452a4a1b943632c41888cb694370c7450d486184ba21824f5c72700422d924d8c02d005636d24cec4ad03da010c7a8806891cb239447e486590ca23dc4a5828113cd20c64188c48927f098444d44cb927220fa15bc6050c26132c15b48eb92220d9c48448e593d60a044a8486590ca0a1c13e893e90cb232413d88ea856f2fec15b483b84be26c2414c93910762132362c82911c90ade6e888650aa20a7c14b82790426081c1078e810c1a18142f08419056e10bc51386c510ee0fb451546c584f20a5c14f8c49144e28ac514862908ae1ca4362894d131623e44f48a2503a23cd215bc6050c1a3a042f08419040e084c107842f0c260adc36788311d0e31644ce8a0192d60fb4421499d9d120fb45408a011db62672744c89910de3b6c42b4c598d8a3162743c613056e1b3c3628f0718b3259c53e89fd1e6e2662432ce8110c9312662c8c489d0709f414389409ba318147774945850227a2468c94511a209ec478482984c220a25ffc5510bc127760e8904890cb18343028bfe856f20c415b862d1cd516de2db89dd04c22192517c631057d27061b58a4a90bf0974130885e937b27041b589bc93b7276c12d88b694370c4c6e84a15945e286c1b8836b1429286e50d8365146128be51f8a2f14313a061098bb69cdb289c51483711425399e1f683ef1431250e3ab8506919f250c477827b119d27de07e8d6a8eb718c4283875b1e012516143827d1289250e143827d1285264e4c981d113ed2dee66c8b7b1e0925f60bd818b01390ade41882b712fa30744798f971e022aaa4bec8e513ba3e5c143893910990ade15b82bf0c6225f241ec28704fa20f272cc3ed11090f0e2aa83c292fb248c143897c9cab12742834e4b859a0b2c191483198b206840cd883091cb239412d88349c9306840cd883493bb16dc4ee4e47883e3e2a675cfa5151513de24a84f699d310bc2f04ce187de2b5a083c3ef006a041a642c0d702c9320621a85e4885b10b47984c138cee1d12446c62d1119267e03d8079133d30166028a2c8fbf06840cb87de91f7106c47d48038f8a20123f9c225182609ca3c3c7871d091fbe1bb8a288f971fcc3e5826104be1fba3f9c8030fb2096c3f940ad815a0eca019c2ed00652e460bd8258914718343098b90905320ac12e8828911b188452148879146221c44648a386e20d9c45142bb8c5a0aea63cc41d144931c624a82fc93c3020c1ae486790ce097443f486d93c221b2635ca8d0842244262cc1a9033a068c4154c53930e3ee254fc903083a28f2444c889153d312643e819711f931165148a2706d6288261ac483203130ce0258049032930b625c81e2984f01540ca4c23846609da068c0d11d31307611290391827060c12b4c0d85a20b2c1d94b818aa22e02575c42b1f9d1cae210872b15d5151e2a38690980b107c512488786d6221a5d4c43117512ffe2a885e297f703540894bf382f6117a5f4c1cf04ed2bfe1388aff04e52dee09781e28d1b2dec3464bd387260f5a5e8c1831d112f2e25884d2977f049c14a822504e52ede25884d48e7b13c439e4bb3845a09ca5d8c25b12752ea61cb87c6974f04cc1504ba1845209522a1c6050c26150c2c449319296096c4984b9d85a20b341e94939a01e24e20a7c14f00e92e6e1c983d2973306d42304b9380a2078a5c8c41703060f6a4cac28b119d10ce2198f30878f26641b68994837706ec23040e181c20f1a5c6c6050c26161a395c72b08ad2786130825b13c11efe0d687be96b310841458b589713037446643c98aaa0f225c3c0dd020919ee0cb867b02092e0614f85e4945f0d9c51743eb87d60fb450e49718aae097c2c244f785d213da2ddc5bf0b7638a2076c0ed04b10c1667a8e4f060a39523c3c17b07b105ae4b88972821704743c38f8a820f042c0b5810696f71ae44664b79910a284c1308a5496ef286c4e0825b111d2dd614a807496df131c5164b6d898e295a5b4c13304ed2d96766803e8eeb155c3ba8ad692f3123c37686958d2a12823c6c55701ba1e32422c84907be21124b8c3ed07ce25c24b9c84d12f20f844b9483b84ba20ea136c26d03c92d7e0ad8076861b0c3418b8e4a96b33c4c75986da96a73bfc01c4b4b8af23962058c0b107392cf67668726966b049c1394b33809a01ca597c96d128209fc4a641d783ae031a595c2751f5e04bc03a4b2180420c5c01586ed16230cac01c4b07835a0572581d03505b52c0605285b295ff01540f14afd88fa40a2185c04306152bee23d8bd282130f8c084438d89020e32575c19d1f852b5e0cf8fac8ef30acc3bc477f833a1dfa567c48f20392afe0118e8e9423009474d4a0788f631224fdc2ab171107660f681d8930f03a412c4977850e3c8a4b7c29b1f4d249e0cd8f3285bb0b0c16e46db8c661b6a48dc63b1df9245e2258e6c91ab043c5c047eb88fe1faa469c9fd06da27ea0ecc043095a0762455c431115523362ab825091570e443e3c129082514b6309860d0a5a328217bc03105ed0c0618083130612391a180cce90602338a017c02f03291f163e2881706d229aa3e2c37306ca20421a9c35306e60dc440c4353902e0dd4542407d80fa13941a943078f8e22ac3e2830719c922ae45587c786261f1a455c7c519c1)))) (q (q (ReplayFast.packedGroup 6 0x1bc16a800b088e110416f832508da0cb438f8c5d15be10b404983a706f6310c21186f6865b11b416f832500161c64330832d074e10b45718b5118ba024c3d8432d8e1e1bfc1c387130df6111c220832d15b111b60058419075a0e7c23680930e461c7c38787190dfe19841c38b490f6303f400047239886144c1c386ff0ebe2bf45ed46f18dd21bfc0668387185d1bae25984b5081d11b656f8ae30e3e0e7c387842315b110b61658419084b111c221844508820edc212842d14ea299c539845905d60e5c7c184b508f110b6223844305d20e4453444258886111448b432d81260dea16acc6915de002c5848445088215dc1f8806f0e1e1bfc1c38c510e320e9c5ae8661003e03f401d802b170901be584806f065a002c23e82d48783142430e432d8016111c22284410e4610b4212837b06f2023c27c84d5176e12a425a83c100ee0cb40318ef312123db448543c18886110421c843314f90cb623e844708862c541968e730781109623e84248713013c1c4442d801611f4223844109b213e4236406f864e01ba19ac447088611142208a9b05d22a5217cc45d09b101be6128b0915d62c3c03782f909aa135c21c821300ed0be62238443095211cc25984b1096a12dc6088b97008e0cd437886eb019a302c17c842d1dea29644ad89f50bd607444c842f980ee0e0c1af82f880df2ac42238443087e111422087b114c2296c4ae8a5d164e12cc25884b5096e17ac73a8b971326020c0248ef500dd2c9e26a84d709d618dc2d0861d0aca3a42575c44114a2111c2218aeb096612c425a8a4b149e0d7c2168ef295d7110c26a84d70872293c5758ef296130c6418e8ade95eb13ac569c63d0a19245e5268391149d230e1d68b568e47111c222896312b23d744b0471f888a11047de46fd809e01ca16ac2d50df91c0e21284470882140c1bc42d5888a11042bb82d5164e0fc237ec44708820b5436f86f906f2140c634446d86f2109637082d4870f144c2218445070d0e3e2218441071d108e2898443088a1bfc1c343f387e6306418d8ad287e70c4c1878ade871f16e42114389842601ca197c0931e69027e222844101fa0fcc04f82e58dfe1c3a005caf518fe002c5b1870305ca1bf438a832e867f01240278e74865f11142208c6f01fa0fca172c703088e110c222844106f20dec27c8503011e024c6418b2900ee136426a8f2b0b3e29f44558a74819b111c22282e4813f110c22280a70711002e3818b8b1856027c61e800b0dee111c220837b15ea2e2c61583ad18ee027c61e800b0e3e110c2208425026a023c04980771651002e2238443088a39cc37f832d065e11b4005838f074e315a04fcb8b18560eb40668c83067e2e2c61583a7013e3f24221844114fa3d8c53f409f819a027a381cf6715e9027e6378c83088e110404f8c7f0a060c645298a4b14a213463208788813f2e2c61583a718ae320c221844509a21c041c3850f013d134617f844708821be41bc833f8a0631fa04fcc57190631dc221844507122c2404f8bc5046a08c460385e91d1a16fc53d40cd98ee2e2c61582cb0886111425a82df05fe0e9c62b80cd165213441c3850f08f20cfc7e480d70e050cfe2218445067e29cc179856907a51c0e2218c5716122f1422283870a1e0e2404f82350462301c746813f12151346223844308821c0438186f90e460de44618422819b2e2c61583a705be12d4165804f16e63aec03a80cd122e13447af801a97172bd463f8bed0fd62b0c5c54f67863631ba7a8c51904413cde2bf831f094d3cd600e80389587123c01586dd15861abc7c8468d81460284052868c9007200c528836d149510ae21587589e670ac42b1861c8eeb0fbc3ba497187de25c278fcfcd08b52f760da845a8a5315a41ec426f84de3e32292c5290a4a18721bfc37f0dc31bec3704bd98a3e147430e4a5f83320a3403181448abf168c13b4517834a0fee1448e6a85cf2f745ec8194805b18cc0d482bf0da61dbc2aa858501be157c24e82610aaa18cc0d48441054a0dac27f8c3f057e1b4c367867d0e121cd43c783c91f82145c1fd80a7005a0b9a2afc26114bd15762af855d08f12b5e0d2825b1ece2b5a78ec43508b1161e2b085869d6315843c0c2e90f02062c1b046ef989e1bbc33a4e7d8da63ac252fca5f1cfa3ac21e4c0df07ce0f22782c2e906493ace10a808d09ea3acc2f54efd8536193a01fc19f1f1d00f61748fa2800300fc000803c9deb0a547d74edb8c7e1162767c4970c393b3631f845e9d673bdc1014e7783320a34031810a8d8f1834300850c8d4f10d43ac41718aa217a20b6c54b0d0905a613d81d10c62138c0b481fd02da05c47cf41698d4e1a9436386cf04d605a478040c9836a3f12061c0c90006030a317c62f0c4a291a5e9c8fd1486107c51b469b803e1a6a0eac48103a90e36011838c911b18ac44647df833e1f7a5d4c56517a52e6e2b38ba09713097c5c449738aca2e6a422c5a5175110ce2d0843281db15b407642e3859a39da162c2c505c505ae4b9816b10893a865458a8507da22725a3cb4715013a7e4b0896706d625a2741c94d1d06232a72fce9f1cbe0d945364e9f9cbe2a12475c8eb12093a5609d80c70016019a747c8e51d170c3c18d8cc49d1306e408b4e8781be0f12472ccc9063a387a467c8cf11c93966443888e8213068408449c19382) (q (ReplayFast.packedGroup 6 0x10a4005852f0bee05bc2f8844517ba3dbc44b890b04c20a2c1c3905305750d5e0da80570c7e111453c41b582ea1be402b417580ae180c005844306ae05d41ac86f1071e191430181b5072e222c1308a1686b31104221805706ae05d41ac84451536180c00583db115e3b9c1d4811287b711042218a61088a2a6c005825f13aa3a341d283f286b3110c2208445072e2a6a0bac057088611142208359153605d41cb8a6082eb0d641ab8057088611042088175154a18ec31b8a37070e2a820bac41106ae108c3bb86d90ed61adc1ac80570c02110c0b781750882109451b83db0575109602b84430882190c55084c712e910461ab84230ee61d5c1ac8057001614bc2fe85f7088605d42f884410822395455044118c6e190c5528411146d108e005852f0bf617c42c183190b011046300876b0eda1adc3a885c107b709e4145827f123228147328bbf042e23344ea43598de2015c320844306b20f6c1cb8a6287b7015c301800b071f0fcc1d283ab08220f5a1c3c00b0a5e17ec0b785f10a061c0a1acc05708860e5c52780570c8a0d5c005852f0bf6110c0b785f1093a16043bb86d9057e28921abc057085a19141ab83590c06110c31f8a3b036a22cc12d80ed13ad06d607181b517ba04441d18ee686af015c1ab8359888611142208a9b0c7e2a721abc35700ae1814221844115463ac45308be306322f6a1abc057088618fc54040ab8a92002a037c35b06ae39d202bc00b0df602ac03783590a42147402b842305d20e1c37983d6870f002c22184410e26298202bc00b06b21484055843f00ae0d54374435981560d641c3843f071d0e1e16882cf059a0e1a1c7c73d067a14a41bc8479066e39d40c884f10c390d6603780ab0df6002c221844107420eac37482e907e62982037c44100de1bec212409f874a0f5a037c0ab00de0e441c7406f815601bc0c283591efa0f6a037c3370156002c04f806f0a3e1c62037c43f001602ac037809f066e1c66167847880df14842098183030e01bc5ec471586f211e419b8414815702ac37dc4590df610a437846fb88b23a140bd817d0e2a3c9421486fa8e2b1164005871387560fca387c17f08bd1c0e15f8a090b0113c630583cd06ad0f6e0c8818b087e18741ed82cd05e60de21edc3db081a0d6a236c9db147d027e27882f306c1015e5ec85210a3a06341eb400b88da002c02b809f001611b437cc60308523e4c208c17b08b50e5e30286030f010cf623a82f30a510336214845a813f111c2228a67013e002c23684450852303422c845b1f0619040bc817d03720cdc75b8361102629dc23c837505d6293204fc00b08da181402bc42908b1002e38180570df211b4165800b013e0bb41cc839700361cf419c80871ce9027e1658399072e0e7c39e841106c20ce4066400b80ae1be4005846d05960bfc631832515d2312c04f82ed05d62d5c1bc83ad071e104c19c812c80af1be4236800b088e11142208a910f861c0c02b82ff07220cf4177837918c62ba4625840f013e230a02bc703088e11043e1844515221be417f846d00160e4419e82f105de0de46318ae91896027c5ab83ad0826015c096c12d00351c0e19386f8867b0e444b98fb707aa182c2b4818301d611e419e84168a531cf41ad8361066e062c29484788de7060c0c586f3082d1be60058c6315d20c6c2208a5086af06141ab841688db110423684248dd30f541e9818b0c260d822b2c25f0ee911b63788447088629a42b2846d07ae05ec74286410c0a062c5ce83d308860ba473a86e90df20cec07546f99d723a222b2c6030c263a140be85651cea1be22b2c46d0c063a140bd83d5059a3bbc2b485650c26110c23c84b50df20ba428686e888db11b4378c443088a29ca2d2c6391e3911b6223846d085a169417486f08b4b169422d8701873e0c8a2d2c447088605ec0be83d90c261c02236c42d088611b432086e90372116c1cf85a5149d1c061b08a688b4b002c2d2446d885a11b41688443087e11147778e850dd205fc37c84eb0a4a39d41b08a73079a0bcc75a861c8df7110c52746f9888e1bc62218a688dd3293c40a837514fd1696631830f184111b60be8e850c82110c2368a4f088e110c1ba8a6901062052236c44314fd10b62208425888629f2211c35b06ba184c0c583da88230d6c1ae860d1ef50e3e20784110c1a3dfa1c3c8a306b50de62d285a908f10cd62758e74865b121450842d581060d82055c445088229d2037c61306aa0f6a005c0ab161201bc281800b088e110416a8c43070e1c0437c837885ab002c2bb82d500dd02ae037800b015615dc18c82d58a0611f438f87150e82129a055c00b00de02ac60c82d5001601bc0558c190a06111c220838f0e421be41bc82ff05bd0b561cf8c5c815711f4188870280df2c2403782d5065a002c23e80ab073e1c8c2bb871f0e2a1c443a08761094611ac55e40cd8116006a055c2cb0016108c2bb871f0e1e1bfc1c380cd076e2c6c37882df066a1bac21282ed05d611e42d28eb7081e02ac02b801a884b10b475d840f0822182c0c183d6819b002c211871f0e1e1ba4066857705960e9c2368425162511b616582df064a0cd41cc8397072210b4176873d067e006a216c447088a11045498edb15210cd6223844316e60cd422c86050c7e3c7c54b44238596002c16f83250e460e9c212432d9612) (ReplayFast.packedGroup 6 0x64625d840b0689047e02c84bf03c5042e20f810a8223096c7ab40d1896a0e2426a400d81a22ed400682391699003600680d1176a255405d823b076d00360688bb5001a08cc5fe400d838e003410d818d032218240bf81870562185c156811f0386319c1d688c505ce162c0888b9f03d605ba0e1c1c7023e070c0688bb5055e0ac426b84d908ee08c41099030823f047c13c81c701a22ed44aa8c41001a086c0c681910c1205fc0c382b10c2e0ab458f81c918ce0eb45a6815d014e008c09c8abf0cde3fac173858b02222e7c36281e90086087a0e4c1c718da03445da89551882003410d838d075a2d3208fc00d04360eac08f81c38c120abc30b82ad0876162c5bf88f2823f047c15782b1055a070c4d18283125d070e15782b104fe0a24496411f855e0ac415689b9135609ec49d40d1801a086c0e183ad10aa05fc0c3818d0322070c173824b0c2e1824122858b18da047c5fe8611055e0ac41568c5b0bca16f44f289b91356098413e886b01a2239a0e1c11f17fa21540de8611055e18240bf818705620acc5a680a503fe316c0b0813d03922e7c0f38feb118a30dc63385e7163e0b1c02281ef0b7e008c0ec88e711b2070c33141c990aa0634157819102fe061c15882690392236a0ffc11f042e071c12341d9808a07fa0e3c00d0756086a08fc855031a06440bf8187048208fc6368b4d05ce1454052824b0b661ab43af8afd18c1003642a818d032205fc0c382c3001a319c7f58b9f023e009402181c7169a07645da80a505ce0d5c56e41d9838e0b4c11d89550771071e08f800d18ce3fac5cf823f17fa07a411c8bb504d221540c682af032205fc0c382b103b1047e0068c671fd62e7c1698855031a0abc0c8860902fe061c1588617038a2ed408f8bfd04d2071c12282e70b16092c5bf89a8838f00346338feb173e0b4c0e28bb5023e2ff41348855031a0abc0c8817f030e0ac45a682e70222092c42d80fb15b9047e169800d18ce2c7c120823f165a0ef2006c00d18da047c11d8bb4823f047c5cf800d18da071c42a818d055e06440bf8187056207ac13481d9925a072612582e6838f09045fe411f823e00944628b1e823f00346368245023e2ff415982af03ce30dc5a680a5118a0b0c42a81bd163e07bc022813900d6198c323802b15b9047e006824118d9003624182c3055e0acc0e38b9f03ce30dc25588c5163e009416e80450dba1b9c3718e730cee1ce41998675001a2d3437f84ab10aa06f455982a3023e2ed44aa8c410a26029c1c58c4908020b14349853b018a15541e485b509223ffa08fc6ad037a145405286930c8e07242d9400d90aa06f455982a304722ed428a86930926124456e802b001a02a408f853b0a7a18842d885b91e7e1cda0e3c1c7176a145424181d91d36008456e41d9895a120c1618855037a1b74349848f18c1071e256848305a60b0c42a81bd047225540e28b4d1882009402182dd014e144c36e86470d861a4c0e381d88a3f11347a7451d8a26029c7f244f187a20bf21afc04f1ba20d7a266c86d1179132e44d84a1a0ba2252223c18304e51116313811d083e2cc2220c5a7176510b6015842588fe108e18b9018882739140f68dcc80a3077c0288c2688231e7400d43f381523d421edc6b50e890ea66a385791a950e3e01282db1eea019a1c3c38712da09fc4a04387851209ec501416f82de132a1acc48308fe121472d433d929a25ac1308842844f089c129421f90aa06f415982ad0f4e24ac0e1c1c30c8d086e42a8359175e307c5688bcd091e00ac12581cd0d2e1ac410d821d043e029428a8b3f048a30a210dc33d118a2e5442a8c1f091e0d645d78bcd04962b4401581cd0d2e1ac410d826917e209042d98c28867b215460f848f06b22ebc5e6824b15a200ac0e68699067a06f41588b0d18aa406c1c3821b0ca20b1c3d28c0f03a240045ca421b90aa307c1ac8baf179a2b4410d80a5167e0914614857908fa0c7405f4387961a406c62a8855183e123c1ac8baf179a092c568802b039a1a640de82af0c120ac430b87ab0ca2029459f8245185216242bc89a886b30d645e6433d90aa0ac415982ad179a0cf41ac8baf04962614494827b17e208fc5688bcd031a05fc15882b3167e043407d885086b3215415782b1118e071411c8c1520362cfc16480a700462b441abc1bd005603ec76a433d979a21540c682af02fe0ac415982ad13062624125825b175e214c11c810c8443096c42541cb9266253412e896a82eb123c250416f856a20a20acc1a1034a1f52098c4ad099902fe247824b09461cec35786ad039a0024110406195ca01840a3801f02ea04c406083af02de056461d8b7d17be0b1c0de80fb0076195c33086af0c8e1d140e5804715f607e45d18f9d18e901860a3801f02ea04c4245816f03260604591809d012600e45ef8f090cae197407d87910f9219cc3c980bf00c2191a121c48d007506d633380c482eb00ac5be416f98be0c6c5724131814e02945dc9051188d04b62e085f50a0d03362a0847880af090c088400b8016111c2218a69088a111c0058057019a0e4453340cd819a05e421484130c021162055c131025901be11d827280af111c2208a6b0017015c301800b173a05d419e80ab0c0a18041c8806f066e11e2005c445088229d40ba80570c8a18e43208445036a0d5c53b8a2314f6))) (q (ReplayFast.packedGroup 6 0x4dc4fd820d132d18661ef86b50c1e1acc30384190aa217942258667090e038c1b68297083a232c47687e11f42083446b448798f223e2239c6b30aa2096c130818f0c2a0f7412c89ca87bf05a407186070c2a112c243861907f23bf41ef8261206e11ca30cc4190355121e071821101c6106430c86070302062422580d70356057c0b0848707be017413c86db0da21a8428684c303ed170e06b839a84d7207420d88148357183c3038b8082d309ac0b480e303561ad4272820911ad09ae13581ab831e06aa280c2130b8511ce7df8a8e87bf289420d8a2c84d705a4071818f0c2a1acc135891307be084447c825d04b2237a1efc16901c60f7c1fec21111f10f7e35984190c1e181c1ef827918e50f7e15285010d6609ac48985550c560f7c225890d0c32181c21f844f0db61b3c286873520820ff461c426b8c2a152c1ee416981c604d420e86b508960db4109881481c7038c06a816901c602ec224844b04d6259c53e8a85113604740cb8473144e25dc14386d70d12046c0a0447382d204d435b86b284d705a409a826a82d305a406b80e287f3413c44c41698892112c35a8473121d038e20c81810312112c071815f0d6a11cc20c81890302038c0af86b3028e18640c98449089a112c227896714fa2a14487813d02762c2c362904107062c5c1fc83fd163a41441ce8015053a40e45138c6513fa05a410189988d8b10640c4818101c6057c37086b38892112c1a58a8914fa107c487434b8de2245420d890c84d7112c36440e38696112c02e84190c32064c224818103121b8477486b31da62a244b38a7d083e1654487816104f20e6c0718a2713fa05a41358999039e080a359c449089610641a586e11dd2112c22786b308361b12359c44f0d651bc620e842115051b86307860717fd1b2623986b48d8b0dac53446b78c1e106433346b386d629c2243c965083625b21a5c4190c1e181c26c834b0bca0a7c1c1834b08321134225902d090d11ce1b58911083a29fa1c1c47709a90d2e26c844b083211340c081890bba13540b0847308ee40b41c1839d1db210640c0818902c2112c2278ec70d660d2c5a18bf5186204f47f9434b883206040c4816106961ad6224844b089e29a4535841d12111ace0c4841903020584224844f168a2fdc09e86b1921e24241b589108d3b00ac0874535853e058228bc5350a010b3e167850c80f701ec7a640e18ab60382139c2730fe6095c30085168783142c1e0406f848201ba28ec0fb0a391a5e4a381cc8817165420f840a8cef05f4742402f806200ba33ac41f1ced199e31d8c58894f022c00d40c9852a0322217c3911f2610bc5e844a58b42178a231c4a708c6129224ac01f15f1033624a8ece8027004c066465180261c521bcc01306f102ae00980aa8c9f004c76241238026048a2aec0130ab9190e0098c528c5f004c39e452d802614b2312c0131f8d13ce00984f28bfb004c78b45fb802632822fbc0131d7917c60098e6e81d7004c075401b8026006a23cc01308f1179e7a084448b930c4411e44bf883a1aca0cec19d097d171e2d08ce88b871f1440144f1892e13c20acc1a902b1089e07282268b6b18cc317426f809a09ba0f3c4ed03cd022600980888b07008c74a4565856a1b122a4c25f19c100ce04580328a83048476e453b810639d228cc25504a6180c28bc17b058106ce0d98f028977152c2c644918c4e145a243c39d076d11a60d28a2e888b17242f685c6888707442718e5d0a0d09ce3058603051e1244139426b8242166c13581f50d461b2221ecceb150d105e2a5860b0d09088e1f08222882311a4243440b8c4e170c15c4401872e1e221f2c48505b50f7631e858887ab18342f243b58ac609621c5c0791e76297a1b1c2910c9d0c8e01084ba8603182c2f242e58c5212742b242d1834228ba167c4c31e890b3631c8e9c859718ac3bf422381be1e3a071c2951f090326112824680270c0400982cb05a20ecc12283b481530a2c22240198a3202a200bc2e50715004e00980e3077e0c8a009ce4b01c6004c3d783e301921ef2009ce4b0032004c00b87af07ca1042071c7b50816038c111853b0032004c00b83dd0821088e1668b9d059e0b441ea81830c16105c09a8541087a038c00c8013002e10441118197059a2e7430982cf05a20f540c583630306182c20b82a902f6180c20587bd0f6e1ecc3e08443023a18842ca84611dde1eec3cc840100f61e322a0c43501c6006400980170822102c1eec7b907da1ef2191c7b905960b343da83dd06461eba29dc4370f45088e16682d116b61eb20a1c19b023a050a054c0a904d2088c34e8ee48a53176c26b44bf8c4a1caa180c2cb059a0c0425f4447844a0954129860b088d148656187ea897f392c3d7440189c613843d484010f6512ee59e803a8963182c300858a8927182c2f1449182f20b02205c56117390eee06b83ba81c70b3416880e307a9100627a82cd059e02341b143b9830605ec0b0439b835e0a6c0b0438d8baa173430e437d8dc20df21c4c4b1096618721abca0112cd079e04381e686772d2c72b42dd8c76300a162c4bd04e50a8e24b856105f908f601282da81cf0b3417780e7047909fe28a8222847b0f5c1cd8478843f00940ffc47f091e2c0a0f3c33b1ce902fe28a80be83b30c5c11e87ea83930ba416a41c78b5609da0e1c02b16d5) (q (ReplayFast.packedGroup 6 0x166a067c0cf003518ae305862a8c9b029428a87691cf209fa322c42111f518ce036864e8c57130420a461d8b5a2da2266c1550999063e0c780748027139c00944a9801e12a230ccd3d0af235020afc1ad02bd14962e885248c2b133c31b85cf0c1f105407146078ac605b20c0c63503011676259859b8b4e11e22c5c51f0ad211e22c4c449149115ae1b68a2086570cac01d448b936a122c520456783461f322b0c5ab08f111062208ca301fe33c219dcef10675153e67f8c8701fe3242292c5d901c5147667f8c8c8a2f348c2bb8d2686a30d4412f89ae882b15ac2b3847886f30de4055c0ab0829004e0098b8c899b40c403980ef031d13161d5858c8953005407744998b9e175c071448b84be21f2227c28d110510fe21f840982061022186c8ff050227b2182c44f060a390c2bd8e34860b15e42bf8e38818f2f940634303860a0c34673830319d9121e26b859d08f111ce2ae858888e3032c312446f9af2333c07e8e20889f382c70385771c0502fe2bc847d017d113624c85f6832706540c984d6854f09d42d582a6882f105c1be444b99b239ec26b44499372097c4414441820603ec6c7443f993e03fc66b440981f635fa1f9ccc313ee380a0a7ccb501f63572025c04b029d0b8e1718e3687cb28a412d89c886fb153431a85e2830b120c1be872682c306140be816087bf0f941ef88f687cb0a24143890687bf0a3450f43cb88fe2c0a1e2c02b091e40821e0c18f00e50ebe04d809901a90e261b88388874702bc07743a190da219c266438d9466096c4e8438986ca273a0dac1b51ae20e7c6ba41b5875a0e9c70d412f804606d4627412b825e04ac00d435184b609844e5434d8c4a027218ac09319bd09ce112828f04e50226044820285cf11f473842e385ce0b8c72042e79c820c7c66e42e385c60b9c3a187450cbe19547048cdd0206098c6d7802b049612546f582391b090b9e70482e305ce391423e84a3091e36ba173c2e3048a08ec6c28deb01fe0b9c360865f19ba007c0e18dae85cf098c1258dae85c715fc70442bb890a3c82127c6591dc60f92121c6451ddd08de0d781270522057211ac95916da294a02bc5610b1d00be02b802e819b015c066420d80ae0f020cac0570711064e02b838c80a3015c028418f80ae30ca0c4c0570a49060602b8f32828f015c171411580ae3ec2082c0571d5d038e02b861c81ab015c0ca40b180ae1494058402d84c200b2060c0450c990186537881b06da2a1a02bc1470312064c060818f0302015c5ea82e7020a045456580e305fe007c06a80a7018a19c42c8849500562dc202bc105022a030407182ff17de015c0308193031e06040c483a320a20e7c59c8bad05ce2f3c06a810f890a3c6a071c193031e181c224844d0302062430a858b0419030608280c114ca051c08286150c0e162406080e3022a015c030818f046a03ec440884d046e090c604823304ae2f1c434824b021d090e1438289106a10ec4604237822a041430a86070b1211240718147046a03ec440875d117218cc22688ad003e030402b818f08fa14743bd810f04b221a4127855b07961c1c39480b508ad08d646a80c1020a2bdc23e83af028e1854303858901c604540c781bd04b205bc0d582370592144c57e84710ebe1a4c25484c520122bc20d5c51504962c0473c8afc81c7045408286070302185422582c1041e0a3c102821104f208fc0608589028e06ac11a80d501c508d63ec8859116621344388541117906ae53281058182015c03083a1028e122c15d83ab046a2f3c0d58ad5182e03fc082849b0d3a090a15dc10f00ae01841d08193031e06040c482bb0d3a0c5c3f586e71586198424a82e68577009c5658adb15c22b3c609849a854f110423c4237889a112c563904515b5041618a8104846b015c03083ab1835083644482e6835706ac0138021157506ae5a0801f15a905a612583f28243009c43182d6823703fc78740e38326063c0c0818901c5041618e8ad481c70b9c57080fb169d035607e80ff1595015e20c860f031e11240c081890c2a112c0828a7d01aa0e04828811b04f2015c81c81ab0cce154410689fd121e289c0718257138e3f5412d889a81c71124303861501c6162454340e3833611242258a7d0b360a9c2278a6b089a29d421f85550c5a0aec36b86cf0d9a1cd41a6840880af0414224811b04f203548288381089629f407186b31512035c14d8295144e27f4090805702d23c2444d4169854a11242258a7d0b2a113c535844d14ea063c21f861501be05a40d082350e62096c12b89c6846b1b4c36b87090d9a05dc1e283510811015e8288193031e11242268181031218542a78a8704ae015c3b2885f05cd046e20c81810312046c7d586b28237183c3038c7281ab10643078607046e31cc11b81050892112c53e844d14ea038c0c7861504f2083414f829d121e289c2a883df0176035411a811b1136095c06f81690cf60f8612d89c687bf08dc20c839b8aa20eda11bc1050892112c53e8419031e06040c48615089e1acc06b839b02c2057c5138ec7076e08dc2a78a8704ae271c12e846f17a9083608e8121121e0a644fe416981e21134224861507ba02d2082c3df0a2e112c0b4904b01be0f8435986b501c6106430786070892199c2a888310bca09e424384730db61b4c36b836d0cfa041430c890d102a) (ReplayFast.packedGroup 6 0x167413a4415882a096227bce291c3a15dc71243d389ee0f4a414c2ef07a51f0e3e18722902b33540498d2e8f4f1e9c51447d3980a23e23e1c3190636336a066c0cd06490c5618a8d36816f14ac05b873c8f271e4439ec0870c5e39d239bc0fd09191ca631c85f719011c6604383608a4f125c29340ad87660e7405683bc8a5339d43c8448d891a00ea0a9c1530f850f8e1f783e30fa5129e2718736810f021c253435386a614a21eac60507a90c0630183008a533984529430f8a520f5a0a9c31b061e0c64672414b82a6052c06a471580b603aa387c5f70bc9163e301860b0c26162a294c60b0c26185c2c544e9819a11e2239c87707f23c1a1f4c719128a23e2114c2290e790f7e77881ef06090bd62bd857f1a9108a61148a43051a23f2114c289050e2482045c9bb1426097452a405797f608a427483e90116015c10fc2410b19022e32084cf08e61c54294870e80af0fa432084e900ae084c10f8229064e3b842848e9700ee40ac806857109ae12d43c9808b05ea0c1c40a83df1de634cc6478d2d1a0e123c0ec444f889e20a4415444f850e113a274c58f045214241f48211043e190426784e90c9d163e19382290a12084410f900d2056135c25a858f01160bd41838b788b1f0844429821e89d3183c20a85cd17e60962114c22907d21904274422987d2084410f86410a1a1bcc11442a38546163a266c3df0e51087e74784cd064e084c27c821e90a703b432744cd87d2084c7a3807687d319241f442fb80e6003c266408b9cea1eac04582fa90a3213c5d889569093253412d893287c30f8451345bb8b7638bc2de8e269083287c449825b13891dae3b58a42904f209c4244829851220da413c95104b624d240ac9311081159603184118aca2374415825f12010fa61f48411064e08445bc43e987d21f0a208c3e909f23a3c6648da11c1a104470f421f843e20122c4c2ed03ce006a1e5c28d050e162210fc8150796024c662821f194d0f2e6468d2100420f2c6824815999a024c69343cb891e349c1e58d209027289c49f8a868f7b259c4b0836d0fd108a63278255045217ea34ec387165d104601081fe87330e643e342db85b610441e54105820a182c7d743e98c92084c19382110f7a22241f480ed0d391ef619387bc900728ac51383ed10ed1a7624587cb06e61a7442e825d11211ef674587bc8a8b151423c47d98bb613623eac63909b107760ee82028f93192c281846285ef03b417a82f7092e09623e2c4f50f811f0e3e18cef0622338a3e1c31d062639320f6c7c303da376c0f48e3683db07bc0f68dca8f87344469f81eb1a611f0604682028f7b2d9452847bb84260d023dcc28904f621ca3dbc0e3019a15ba3dac41504a91ece23f84831c551ec6010802719391b8644e84c711411b6e36d86e11a511ebe5b78a288a7f02bc118453983de1472232c53f08ca14e2246c48d018519d626386230ce9048609086e70012404228bc5171a551eb6317853a8cb3332c2dc8cce87d30fa432c47ab8c5e0d6a3d4c4f304051e9e3ff836f14410f1e1e387ec889b1a4422647a5944621dc1f38a2a80f7205c4cc807b14d51e8e03a84a9031d18ae0aa814d01a902ce309862a815f02bc059430d91a20c3465b477f8efe13620afc1290862057a3c8c7a30f210d9672c8887114a0d9445b47a39d8620641b68a6c8f1b397c3c6479d8fa222743ccc37711351e4e1588563032910de21b8c848e531ca44a5460f8562183a3c8c81714d60dbc542478f92d6210c1f389628f1b270452847818c5e0d823bfc5d3032a13523bdca8f14560a2c489477592d21fa41bb8966849f009c127422f81ca08ba278c03109e10e2e0cc838a8d1b0aa4346402d87ce00b21bfcba706fd1dce1b688948edb1db41b68a6f07da22523b6c7d107da206a2b5c7ff0ad6289a2dbc415174211e2245c5b709151dae45d825b13bd0f861f0889a816702cc06a45fd8842295a1f5c0eb07ad0fa61f583e910e9068e0d188768a3f18dc2fe85f70a3d162e2c580e28ecb15740b6473d8e7a25423aec06d00351cae395883e8e83066c15f427d84fa252239ec99512f51cc6065801a8e57213c14588268e53257c14588c88e47335c18e8e34825718b415c4123824604aa2a3c5470bf513a6286801389d2004a390c47d07891ade5d48c7088e30f7c35b81ad160e11c408a471f8372027238cc27b050e23b212bc06d04ad1c56267850b0aba11cc2e5820c84af0ac42f8801b01aa02cc12b47139c06348c0f48dc48e0f3cbc0af47039cf23f5a37fce3103d6286a37dc47b091e19ea30dc6090c36143234ac48f0d2a2fe237cc01f07891bce3018fe6830b0c4c0c2437f8542089413b423d86fe08f2378c3df024e1ada095c12b05411b8668781eb1a3d1b16178801a83c312f40f046c18d821b14474828312051b6e36d81ef03d2371a36dce0903da3702364c2330c391b1613d828911e90e1e1c389e9050628b2360c287051a0a044f846b78d6e287c14189e68d6f0a2413d89f88d6b173c25984d68d67293c4c78a5114263e844f9469d935a096c13089c28cf7407c000465990fa399c520464f9fee0d4442f887686a30d447f843e987d222022a7c0ff0206326a28ec54f0a3909b661182a080ab015413645858c5216122b0c2770b4e1582237c44108dd166e0268b751fc1041615780e3020a))))) (q (q (q (ReplayFast.packedGroup 6 0x99625a84d483b70fac5e9413d8016131c31484e30506165c09e8575088504f62cb86291fa61d4c3be85070af21702098c2df02a5048606185e509ad030e259848680d732cc061812100d6373c18b8dd6824336640618dc3047236f41228dd9017e375a035c06b1b85030e6e18d5b1b3200ac047869b0cae1abc35680c31bb208ec6de824b014a1a5a061cd5b1b32023c34d86610e8a36646eb831d10b101ae0358dd2814304e4465406b876237642bd83ad1baa040c18d845307ee1c443b0823f1b9216f42324065827a030a02ac5630d0900de0328d1d006e37fc02a8ded03de091c0358057075a37ec2f485bf12d901ae01b8dff1bfa33046cd848f00d607e4090406b80d637f46f28cc1006e37fc0328d1d1b3614846f8801d08f608540508247075a04c20d7c093112104c668e8ded03de2f0c6fd85bf027e18444658dbf035e230a050c06b042a0ad46fe8cc100ca34746cd871d0126379407d869b0cba1afc050826480d737f46f28cc1006e37fc0328d1d1b3614846f8801d011e081c0358ded0e3a03ec34d865d0cb619cc33280c50b06029c6fd839f1bed01ae247801d08f607bc098806b15f504c624781bd0056007423d8dbf023e37cc16384ab008a313c37786630d5e39cc34986470dda2fe419983850b32156428d86a920910196032805580aa1c72032cd9b026200dc1238ded0426023c6ff8de5041e37f4660847b091e0194281831d15f637c433d873b075a1abc6fd85e917f216fc12d8a4682630d0402a8d6882431bb4357873b15f5015601b8dff1bca330400f80fb1bfa366c18e848f005600ec77f8afa806f00dc68e8055048e1eec02a8247006e34741a08055048e37b46cd82071002083c6608dfd00ca37c41d682df08963fbc06b86491bf23dac1f4816a80cb00ac047842480ab330438e80371a3a379407d80d117f6015426c8383053e175c03b87ad1dde132a02ac0371a3a01546f882df05fe1c746f280fb003e084c03b8135091a00ac6cd40558e3a379407d8055062e37f202ac01f02420b5a01bcde500aa36fc01b81e91bda1c7466080fb00ca13e40498dfd063a0004330874508c602862bf8df880cb33046f280fb1b36076c32e86731d4631346fd40379bca04c401b8cc11bfa366c032871d014208540fc86ed0d32197c0edc0930d35028614e84d880cb37940988cc11bfa366c2908df1006e01546f68247075a37ec431813f1196032c044821512de04c426c4037826201546df8de5178a2f0410782071982366c01580a11bda00dc0818df8806f00745fd808f008620fc01b865b0cca0194225883c814300ac00e8bfb011e010c0df82790e3a03ec34d879b109620fc41c86570cb607ec32386650142028c032819b16763c8a098c2131982024c3f44055896e04c40ed8ded096e01547a4903909ad076e25b827902621f0426b413184121352035c0430e761d0c39f86c30cd21d2c0ed806b050a04c2110c21304411ea628985151be91e1e31b850c8927180c249474f8ffe0dd451446778f5208520b1c163024a1cc2308cfe30e9e04c2236c6090c2217921cbc31d12f10d862368360818f145405280c686c30ba41cb867706c111b617486050c261e1a0d4c43d07da132a0d1c1a3144e068444d41a38352068a1c4cbfb042611b2110c95317f6084c110893686cb2fec1098365142a096c3d5838913791eae5fd821306ca096c4ed87ab137d231631385c4897b294c402836f1495078e2a48f891711077e0f181df097a2cd2461ce691df201420a5c1ad02c6032c0a542f984260be245dc4d5096a1eb245cc911116f0dc448748b3864e08d2456c04d1ec922965fd80b49127224c4ac4747850e31122ced00b0e8e1672186c3710619228e0d68f2f02b905ae5fd82131d3e0ba40b5489392ce0dc44b440ef806203ba448c5030789222e4d89018910f29ac824899890fb0fb47694879951e131c54546e197f6084c370487593de255a226c5e11e221132439cb1117f121c624781cc90db2d4c251414b8c4a052a434c6050c1a178a2f9c5f30b010b165c982c500a1219e0158cc290c314846d7462f9c0a37a46d58e3f017e38ea2a1c5430c5d21166f78e531c9e36cc05f8e10907732a466f8cc3017e32ea359c6b312b120a61ac88291ca21204727482988f611f472948018f821d1a2d4c207023d103e08b82130f1907967e48ef703ca16a420747ab86ce2732387c4d9200e1c3a3c0c13b084d13a60ac84e882e705640b9819f100105ce0ac84e910f9025e0b980968c8b211432843eb8c8a2a7a1cac015072a0faa0abc07702ae0f023b3d00707062edc2b784988acf0ba43d544e9834e159a0cac19509d10bb600882ec8e2b1d9c415456990c221e2135c26b102d12e6145830488630bac3c0438d8e2a0e321fdc56910510e66218839883bb189c1fd4085810a077216ec29305b9080625c820088e309e42384257835a095a1c5c2ab0715137e1898c3489bb137426f86928e3305bc1e5c3cb08211c56130883a85db0bb438c418b8306062c38a486387aa2f2a42fc85d027e04f467d485d9ad6381409d8d1e8fdf0fa474147c1896e2dec7a445f78fde1ffa294d00709b217dc2948639190114a626a84b509b22edc2948f0b176e1e443e082148a533c0c0be8528840308045c948598af20b9a429cf1908c900ce07480328b3b) (q (ReplayFast.packedGroup 6 0xf6c25141878436028402b9023011e2fec0ae8feb058621540de80210056061c5f08b8f17920c5c59081e903a600e40e28b050cae2eac1ea90170c8d061e10d80a11fd6015c811808f17f62154015815d084a30045d281e9038a2c941ea8186844300ac010847f091e0c5c436418790aa0abc1588c0104422e920aecfeb10aa0abc15882ad02ba061c6008ba517c205bc7ec8245047608865aa8bbb01f6092c134885a830f10b442a415d90aa0abc15882ad159a2b24560816f1fb208ec562824b04d224b2050c17f030e0ac4156847500ae408c0478bfb056611945668ac902de08847ec805d048a05740508ab884430ab41588465159208845fd821b038a140c1f54465811e2154216821a87d72154247847f05620ab45768be708ca0c5c0b7857104610ace10d885508da07141598aed08ca0084015831710e50ace23f8855055e0acc1f58ab5159a3f840f58ac088db11fc42a846d03de0fac566448788fe172223acc7b0436215402b8ae7204611c6015808f09bd11b642a8aed0a422f9a232c85516322ef2227c01f0e6d10d63188740863f00ac18f857708690c7e18f8494888700ac18f85771e6a10d677f82e685930b2405381d6886707ac0f78d12821f0c4c087442f8b722a32215c31703fd108e18e80d282af012c1d7815688370c4c39343eb8056108a127cca3197e33dc1278ce6829301b40a485f1075d0f762f685f28687084c16b84d8810f3a7c10987bc80a7014c04383428783013475541d5814e1dc40ea42d78bb60b5a0b9c17307731144274439d87362cca042c4ef01090e6e1098f0a85b711ec16d43938de211c218cc1ad0c650bee227872a856b16544044293832e06640cd87cc8397217c42e8d25027235d20e1c1cb041e08440e141e783a20a0436541cd94ae106c52741cb841e3d6c4ac880504f20a4c4f982050422263c52983770a8229442158a4e83873b841a9415987420dc4245415586360c6466640b1816236246528d951aaa14846bd40c99d6e1942058cca51b2a055468180c91b2e35ec00e80b11aaa05646c8831f0386195c3578bf904961c746c381e91e16357a0accd7b1b2a3644089858d0afe040c42640c99b2a140c06441559b2a0324058850302aa365a064cd911b2a02c46bd81130b1a15fc08188bc816332940ac8d030192357c0588d9709f2082408f8d8b1b2a35546bd847b056a07bc6c3871d04962fe4357873b1e6e36420acc0c91abe084c59940c99aaa329410880b11b2e13e46ca86f31af611ec18e817507ba1cec3578bf90492092c38e8d8703d6072a058c1cd1a06130c109850b1b2a08446bd805705be01dc03980b117f63ab42c684d703ce018432787bd0ad615f4064826102b21ee476f41cd9b2a329400e821309f20c740498d550056123c01c86570cc21abc3a281cd08c6084412485711af6044c3e542ef849600da15ac045056a19ac75242b59aaa123c3a28afa82ab0b7c06884d90706095c2d28151a0621e4a066c0b105be015a058c3270162133c06683b1075a1d9411f8239190a18dc2f285a30b4208447b182ff088503365fd81550a12169426787650c6e0ad423c80cd05de0c92066c5a50eca2fec0a884790aa20bec82282470b9e033217dc4790b42033215ac63703120e4c0a841558aa22fec1db85df048e17342d284cf0eca18dc28482b50c1e0c94293820d02a302d400641219aee008c69340d381261c82058c21300ee10ec058818702fe1eec29a40b18a12084c03b843b01620b7c3dd8551077902c6193821300ee10ec31b807301a20124219812107820554058815101a63a642ee83b682ab10ec267851f0b1e0fec24c83a7077105461098121078201dc21d82fb06820ee2090c21300ee034421984cf087640c431b817b02a2055409084751e1a0e741cd42fb842601dc30a82fa82431514090430d919e0c344324333866622d21f4c0e904a50f66505825f13490f5602e83d5038a086c3dd82452046023c42a83d907d22bcc2908c7c87d3215424283e9158a2b9c18880be87d324f442a43d987d221521eac17f0c123a1400683d5031a185c1d383d711490f561228fd886bb16ec7058e050b723822199caa904be2762142c61b204508c63828bf884030d6c100835c831718ec142416784ae3cbc008405b90ce3672008c05b05ae0f340b3830104ae084c80383830e1e13547858729066618ec25a8f4b1d4e321419282ff05fa25f43f7825900220c14118843480b70b5c1e683d50602095c10981c9085e4104785818b072a18941ec805b0d890f3612b82d70426173c2eb8ebf064a0e0c0ca83eb079a08fc1db43eb84ae25f475f84bb042608cc129876684af095c14f85cf05ae199c2eb8eef17f620c41098383066609e402e84c309763114232862d08790fa65f0842d1591095e16b83e90c02081c7ce861f01363c0c16b846d0b4a026418083eb048e01742618bfb04260e0c1998b2b0a7e261c12b88310fde119674f8edf18890fae04d8f0305ae11b42d2816706020bfc11c80d704aa33641f5842f08871fbc1828435968e18ba1f5c09b17f61e8a1f4c2130e1d059e2588166870b2fec10984cb188a098421e4333842622ea16bc4350876177c2ea85cd04260e0c10984d5096a1eb478590070b1a0a1416b87ef054e2cac79742d7860a10f215ac30f031a162a142c1b70581) (ReplayFast.packedGroup 6 0x2be42184c7005a066c43b828d015e3d142fa875b124e1b443a884450a5e1b5c39780d911363c4c2bb858d113d036642184c7005a066c43b828d015e3d147a188990c4e249c36887511fa221bc2c985af09f2136421481b91c7a3ca422f8207023e18fc1bf864f1c4d02be20c84211ed6226a02fc4291ec500fe0668547006b03343c3402d807e23e40dd81870c5a00d4016890b0342042415f89050da61c2427d83c8807f232c0cf81e3030e00b448585550c520aec7708205051e235c47684e300f207440fe86ab053a0aac18f8597122900d60c3803511f2017c46f803f1222081413988d711da232c09e8915041e1a9c1d9405f830e097c0dd403f87fa00d60c38261037500b60168905006a243c1b988b904261f8201ac0af04261f840168905030e082c47c8bfb105a098431681a1057e1b5c1f780350da619f40838023007e036c06c879f0f42232c02f81d6815f00b4482815d11be15b448883750fc223ac0dc80830e3e3a4c4c3835f015d082e01689051da2243c1b881e3842224420aec02d037624140c3825f02ba24441f78557093a16143bb86d905a223e4172819f841e1f820aec18701ba0aa410987e10a92067c0f18679042e1a940ae85ef0c5a188447c89150416235c465807903fa0d0c0e781d10232157c476415d830e084c3f083ef15ae0ff2016c02d0fc20574487836d1e0a24220aec5a502b900b6109802d0c0a0724358845d02bb24540ae88ca805b061c10989110c522fec4168eef0d62072410788f9056e00b20ddcbfb1059061e324891282bb061c4888213173206ec2308f630c821f840ae88f902f610642148491054a189c144890d0d9e16541a5831b09b60b3a1a5c55304870f5c1cf8326830f0d84484824311f22fec0c3882c84870d84484824306de1f820c3c4c703420a241b787e11ed610642148f43121900b60d08261145e1b5c397890f116e0fb41b58457069600b4482890912160ba41c886e8825b188c096876f030e16043c285f9128504b631187550f0604b21d9c7e105770ddc487418997f6084c471883304b623fa034c08f008601a2056c3b3031202b20b7c16f05750ebe1b981cc84fb3cbc13a417f898209f2005c00b02fd0e2e005838a871b002c346437980161a3a0bbc00b02ed0d0e0058652863f002c2ff431b80161cd218cce270a06389218bc8130ad6018413087730fa107160e2826484af095c16f42d9804a0b62035c083055a3dc2021c043008a01aa177c6c71d510b160d68731048e02be057801a858738bc6bc8de3199e38ac7f68e208577322464c8c87192a322c0d58c8c82df345467d8d271fda34aa0a4c16f0aca1f2a006c00d02910ace00687be829700340a542b1801a0b12157c00d0f6d02be00680ae855b003418c4293801a18aa142c00d0efd09f6006858a84d30034292418f801a063a0c9c00d032508c600683ae805f0034017420d801a0832028c00d00a106260068188828f00340a340e3801a038a06ac00d01a9087608e84be84371b0410d41118342044210dc8cb04fa21d2100c5010f1907a60cb8b8683a71f4444e86a70f31066e0cd8bfb10ed06561ba83671021062e31a854b0b0d055e7d1811f0401000664f8d83020a361428181571afa35ac23d82df05fe35fc08984090afe3cdc3a1865f0e2e00041fa83f7077e11441b680b5112a2bd444e415783d2327a0a8c151193e023c0828d851ad60bfc6c18d4f0a06102437d4151993e2fec10981051b0a35fc18d8d830a06223c2048d6a820b327c0e98cfd0436034416f839d1ab2055c6c08d6b02a2084c285850900ee40bc0398ead067e021c0668209201a0f1c082837903a2234c135415181a20e0c5db84d90b4a12ec0a885a501a214ec0c5838482af00341928157068601dc818843b20561364806873d0a16030c2788194843735f40f4cd831ad614846a741d39b06353c0158d6b003a0c7404980390cae1984357874517f2216412580b10476358a0a1c36f1b69025e2198ddd03d2352a01ac0350cfe19b404b803e825f107c2ca811d03361b5c36886890d9a1d440a18145080e101446280a7098e04ba0c6c899113a20b43e886751141061e1ee85c082ff0aac253410d891e08c2050c5790161003600682df0141034e2818174813f061c7b0400d831a05fc06983d5021a3f6c04f800c821f0e342b488a6813f0ac4156864e801b034c42a818d02fe0f540868fdb021e0bfc050861717c22b2459b800d063e02d404f8bea830f154412b40d381a60ac41568b051fb605ce5fd864e81a73afc8118187003a3afc42a802b021e002c17f81bd05620ab427c809300720a1432b86611fd61abc3a28fdb17f605cc3e58be1171e034c1e28bf90dda118c02181fb17d6119c32382450d1a2cda0e2c0cd1419061e15882ad1fbe3f6c3278ac882bb0a4c3ef8714821f18240bf8e848143043c573810f01422b2411f8ab910aa09041198af303562b12087c057021e408c02e8ebe821f028402b9023043607140ae8b2517762f841ea824116aa31f407d810e82bb023c42a802b00420c5c11080390cae198435786e717f22154120823f02ba0bbc5f5415d857615e459b40a18142086c42a82af05620ab47f580572046023c5fd815d030e2b9c5668ac9158211fc24781e9038a2ad456283d5049609a455c89a310b602941888261043a))) (q (ReplayFast.packedGroup 6 0x1bac34e81050112193c01c816b1986016c227408987d205747c3873c809b192416f80170022084c026900d2056084435a820d038a02242b78bfb012302d401c8317044e1cf2044c2df002e0044109804d2056135c7ac820904221ad410681c504f2159c2b687bd00c222345fd83c7055615ac030864f03460ae401c86d30dae1b3c3b686b90d4a29ac40b889b138e267c4ee80dd171227f40bb82170232071a026c0cd002300445db82650112013400b801104ca0e0c04885670f2102460488f0b002213648038bb7064a025414e8214812b3b24101409189b200442a88528811313640088100809b024478f8352802309945db853b1ec2081c1078bfb1e1611740d18055002231142658087054a013401c80051dda03d407e8cc71996114c5358a8513320d3c51781d10dae27f40bb8f55026e00b2026c4bb012900461d8801101d63cba008c01105bd005600a804d0111000e0b080a301fa000a051c0fb02c1027e02a82cc812b2fec10984cb087a09841078c44812312f40ca8a6d06d22062004c6ad0d5e092c2d9800910e101a613084488063172c018406782ca324c01640558bb603342ef82d70a51011e17f82df1d1d01165fd8884808301d4254818e807713642b1828500a900e666480039c3e3684001803b1c420b1c194802b037a0c7402280470072023c0488095008238340ff87eb06de1b743578e730dda36d40fc8f9d1b8901061a08005008e2f5c16f807300ee005c3248041024a04d424681d7059203cc05180a51c320d0c6ef839f0d9e02dc2e18061130215aa023c01f004200147068043068100e60158003058e0c7401c8657037a011401d8e210d5e1bb40fc8f9d1b8a011c32381fb10e219843738e730fd636d4706834905be027c1a080170c922fec40d8817000a1e4410883b90719011618e8003058e00ac0de8d23003a024c02280390cae196c33086470cca1b9c03384871c1a05c470e83ad073e01a40024171827604fc002823f1c05000e70981c51c26123c7108afb014e1d0c69186e500061fac70640038dfa000c16f403b895600ea053c01d08f60c740d7403b891e00ac4728afb0e86197c01d832f1a4500ee2478afb0e861b943f58e0d08f6140c39f874b0992130c01d801f000a0eb4122823f06b900ee24780a715f61d0c23d85030cbe0e5c39d88e50d2a00ac0de83c50076023c04a80dd068200140b8804100e505c67398559058e191c1988219014627ec7ca40a7858e11ec24781bd0e66192c57d4069814e3862021cf610aa203aa001c0431a460c9c70f8cc905fe084c047820f1b42123c04f8e2108f6140c57d83c50e76000c00f86ad000a08e41d68245047e377c1ae8e230bd2380c13f897f04f6291a021ce1f19920bfc109808f00ba00746d0802b091e00e432d86610cca1d1457d8e2107360994021806900ce1c4c11f8ea3000a04ec70e416b87e605aa0b7c18d108505ae43b88a1081622620b1c345032210340f2877882c332e407f8cbc80cb01942de8852828701b42f88292818b05bc69140178286033476882f9064a0c9c0a18f6308c205f428486410326125c30581b100ee05e41d684f908a20bfc7ac8a0d066a0e7c13682a70756192410d8001060a206c18a88150052005c0b040298046007c64740178002029c2898017077e0bf401480c50ce2192c2c88463092a336a062c001014e031424d83f2802f005c1f841619c7236a471a8d310846335a0a1c16102863a8c3ea845882c3136431c85db08b1050e17c8528822b1364080c7d90bbe14a2075c21301d503de13483b681d7095c26c40b381660952071c01f049603ec0528019818a19bc35786ad128e3e42002cd77003202c423e80e31ada00140758cfb1a9a123c32482df02260e746ab80d11ade12bc16381bf05fe32746b9857705ce227c7fe810d0e76040407b85130a2a144412886af1ce606d435d86ed1b6a2d9c1ff89fa803303ac67d800501c635b40688d6f073a355c2978241074a08ec2a88e7f1ae2358422584d9003208441c3400581c635b400282de81d732746bb80931a9a03ac2218d7281d7038c6b68d4d01260c740158f350cae1abc37681f90cb619940758d79003a01740588e7f075609046ba81cb0616019c6ab80411f3503ae18e8093003a140c23d83c51a99038e64e83131aee11fc0718cfb01260582071cd7708fe03ac6bc8c9d06261c9c36e8e730d5e038c08a80d102c2355c0a18d6e82c3148c6a64115993a3e740fc86ed1a9903ae07185031aed038e64e8d77004210ac6a640318ba6038a002cc9d1aee35e4281847b05fe353401581750e86197c1928005065e33ea002c2ff1aee35e4281847b1a9a05d439f874b0c9235cc0028a071ade013c7658f2b02d601ca002cd7305fe35dc6bc850308f635340ba87430cbe1cec64e8695049225e40fc848f0056192408980051666355c0f58d6b1cfe2d7c2bb8160800b32746bc82ff1aee023c04c809b007200140188d57068e07ac6b58e7f046614546b04031809a3f84244859b022a077c01880eb07450586261852f1aea16e454782ef1515057674982fd092e0952083c1ad1ea61d740b1816481b7036c14f896f087605c42a88c8501ae091c0b083bd076e14ac12b8b330ced036e14f843b019a05c2057c02d108621dc313819b098e0a3476f8063015e1f4206cc58d0c9d) (q (ReplayFast.packedGroup 6 0x6669380bb016e346400c8d3c816f08ec032cd4900ca34f200ccd01014a03fc64a8d09003e0062032cd270af6041c68080ff192a342405b8d3300ca350c1cf8d3b03aa00446a3410784723464693857b192a3424081824b04c60e9c35e8d3b0d5a05a2082cbb706b5040607a857919ea03ec6c940f5816203ec67b40f39a7232646a48d2b1a1a2b0c20d40eb823a0e2a074c0bf197d0396457825b13a9038e4ec825b11690386778833b0071035618881fe819b02fc64540c99a0e02fc68b40b7847e08cc68080e31a3100661258018815f01bc10d400980121cec24f40a39b4e028c66840ab9b3a381c66180a71c11028e71780a71c5902564b487e906ea2562044c021085501f611f8241016101e62ee83cc80d70ac406a404582962c1a01fc63f054500be11282528017114401f807904262fec01785a100fa01141078e6d0016096c5bc806b1375002e03c821308a2106401f802f00fa002c482820f1cda294c022820108a610d43698709056e154416a82e1011202ec1db838107223a1c5264089807e114403c8453001601f40228213120a083c7368a53086a1b4c33e822303d229347bb89ba80fb114403c821300fa01e45fd821306e22274017803f0112272412d8e7d00f2084c1b8803f005e02244e48bfb113a1154229867d0e121dbc0888bfb0426227418e830912e23cf4545818b14ed02261b885a1042602247bb8a7681132fec1098371113a0424545806b856e0602017c00b00f2084c017837118d500be00585fd1209002e03c821308a2080401f8453083204a4159800b05aa18343e388ab07320e0404480e9112601ac1b88a771392038438686d901b600bc546406b88a2080403c800b05aa106401f81290c1a0e6410988930566022407487c7070222ac22989bb149a038438686d901b6295c017c2bd00f9002e2288201083200fc03c808300d60d540d68129005e041c19b83390426002c1b887310112057c16f839904de16b4449816313fe266c0e88a1a801710642288201007e01e4041806b08aa114c005406b9cea1834798400b8426294c0d68129005e0b8410082b306720cdc1aa806b011229341cc80e50b2626ec0b18f3d0ab6263c385800a81131d747b8407988a20d4c02bc00f00ad00fe228803f00f20ebc109826a807f00fc107803f042602241b88a7f083a00b40d684510402020c20c8e6d040e224c4cd8fa113fe3d5414c88ad1df100fe2288419007d0226527841d01b600b201fc03f06a501f61078e6c80f311440e683711dd1014e43c896a807b11ec086403581063c9c7928ecb12f9005e01a889d007a228403e80af00f2226c01a889d06d600f44508035113a005c03c8035112a1e7403c889b0112073c03e8877035a014c0418f970da21a8404e805d03ea210a044c089035a025403c889b006a22741b581171129025601a889d007a228400b805d00f201f40d18877113600f44508035113a025442b884305123e640ee886f0da21d447d48899052a40ea04ac207011300d403c879c80fb01e401a820f0f3901e6795802d00f200f401a84d90fa201f444e88a1108605bc03b84c700c610a46a2407d807a228479584190eb200d4057889c80f33cac016803d11423b4443b828b124e00d444e808f1ed604bc214889880a700f403e88a0807b00d444e803d110a014c1ba845d0fa1014e01e8885006a22741b8889a807b169401a879d0976154401a8053016a00f426540538976227c029802d1136210c03c8877006a22744bb86d70e5e0a1c1658f071132106404484a0807b00f45db81c881131684421807910ee00d444e8053005a25dc36987090976227c2a882b71f02072417682d50672225c17080cf07860e041db403d839200f417486130d2213b438083d280f300d410781d280a7154421c829f056e014c0d68083022e0bb403682c480a7132c01ac21100f200d4324864f00a603b405a4053806a192403c821300a6033431b8789062d014e42188a10112003c03c889b10ee084c3e8836d05122254783847308323ed4094832105d6032201ac0791136084c3e8836d112a13ac01a808900f2226c43b8095187e106410987d106da22547da83f9064e04a475b8f5f00221b1c055864507320cdc0298430812b01e444d80890426025405a876d08020ba40088320812b004c31e80890a1a02460088326811301e444d82130fa20dcc442407d8512210a03cc079112a01ee03084d080f3003c03c8327110901e610983690fa101860088056809b03f40024017898e210a007cfef04221924008800f0de6005c3208b991d0a2e443274017801e0844109864905be2fec3278017062d003e01c820904261924008804d17323d8c26886411d0a3ab4286817b00ee139c2fd83ab073e0c3c35b852d0f1e003c1198c2d0db5013601c821104120b84109864905be2fec0d180b510060d5c17480ed054a01843b683c70c5a260444d881714d6271c03c84e50da61b5c367855701ba0c6c35c86f502ee1a945c4807d0806277403d821714fa27f40e7861c802f0bac11385890b6d004632480110422013410982df0a1614240668a0d09ae2fec8158fef0966005c044809501da024204ac2af0c9e159c01c87bd00c215ac3b6830505122a22044c011042203347f782df20563d645fd84d7141a013417f852f076208ec1d583a50896) (ReplayFast.packedGroup 6 0x131c2c6893880fb2fec109858d0741014e10782a1047e026c120805d003201ac13c8231023204cc091805307d2022c03e80bd0182232c0c484c71b26328c6b3831d017e354a060c213032e050434386830d461b4449380c1125e26dc26381f68183065c0a086870d461a0438d868b0d062fec10982a901ba0de406083a114722e347968329069e14ec51840c18c4603040fb810b129d030631182a90212140c1268d64817b2fec1098851014e065c0a086870d061a8c36881f70152291c4dc85031aca092c6a840a984b63c044f1408b811601a4053c15f120501a65fd806910a203fc07d80bd0152029c12d80e313ca08748198160814f084c5238a49147a14148198ed702c1022e07f80fb0426022c05380bd033a030408080a881832fec10981610182131c81983a0818340cc49c40a9997e33d467b827f08fa1c0a053c8cb11fe23742638cbf049632b2045c0ff01f2096c13086270116232c0c484c71dbd022e3138e6b0dae1a245fd80a9028a067420c80e51d9a275a029cbfb0426014c43f88bf106602a4458405397f6012c0298883106e18c459884191ed63eea029cbfb0c46131c0fb86a30f0a1b54029882b1c8e21ea029c4c70c462fec7358977106220bc7c584191d9a0fa4208404b9196211c41f80a9109d00660458019047e0014120806b011e0144765804b1c5e33447168da708f6140c18e86f880a3026c11f8099048201b40ad814d1fde051c1db404b8032022c0298233047e0904107806b17f60a84133805100960f041cf8231064a40b4059856107f603ba028c00504260144161850312d2192443c842f09ed014e16f808a80a33784715864d1c490066045820f00d625f4120823f0466081c0028053023e01441508267014603340538005003233346f081211b46030470a40cd9a5236946678de31c2e008c060c1bd0056029413f82c70181029e1098503007216342bb8a8a8147028c6954051835a0a540284053811608cc11f8f2f12fa083c02982a1035a1c1c1a6839f0171014e119823f04823cbc03582770c0212c4777803900a60b0a003ce8f000e027e7088d21198a367c0538e0e811701ac047808b1c2238ac6d2842d199d022e1098e8f11650226747809f1c2101ae10984d900d63a040e2853a80d701541668031040100ee3248027804e05ca017cbfb04260e84045815906ce3a24087402792fa2fec10980270076094c076802f025e08e4119888911460c343914027804e00ee38f808100fe089c00d402792fa105412c82270c260e142c482d4804340cc09740078f66027c0b386df0c96001c66680d3194d001e16987b3013e059c36f864b0426023c01084df0a4627ac0038da31a0a0e3c281823d030a0b6c231845107da0d245ac83271429002e01d82ff0062002c035847f004e027c0f78503191a0224682409f811e333c2918da480d7023c0358cf51b72351c2918359048a228c04f8d9280d7023c24181ef1a12148c64a402780760bfc018800b00d6009c64481ef1959009e01d82ff0062002c0358027048a08e406680e919ed033623f82d303de03340794027914604e40f780d5004e321a09ccca3192e027e09c802c80d711fc047802100d6035411081951532092c1d4823b1a3501ae23f82d3011e1c9c4f590190dc61b7c07d80070e72192c04f824500d615e40ec846308d6140c29b8d0b051a0e3a04fcd5303de33e2035cdbb03de03ca005c2d3011e002c055847f013e14844f5806b01f615e40a882451b61027e66e8ca9191e009601280d480d711fc29087271b5e1f2436f403b85a625f45fd821300d638c4005847f013e04bc01d83b516ee140c4308cdc80770b4c718812f042600ec0b48477096a1eb4088d03306c9027e6618d1f15323672035cf2f12fa01ac0cd804504261b0404f830c80d725f403586db033e068c1c9812f022221920d1c2d306260c4437f8cf4833f3cbc4be804480d7081c797897d033e00b40d68b07047201aa0cfc213050e0a34736845d1459066e109839b1df61672055c0ab1a3d06660328684801b00342f8818e81ab140c06a415997f6084c0ac812e832b32c45fc403b842600ea0c9c59f0b560a820c8cbfb002e336c0c88e068017336c7198bfb0626064c0188e07002e070c50981031ec20154166800a8327390471983130906023c2918dac82d701840b54191820638d20c6c06115a5062e13c821b05f61fcc1e58938830f018426c400b801629420c0c01b04720fa20bec2390f6905de00d823307d105c60cc81a511ed05be15a880e8013123c004416d946a274c12d88a882d713642d282650f2213542f584b3022a199c10a41698aba05b4269400b80163c1a0b3c2d90e4e3232088c6350221059651388871d8225da0b0cbfb02c2209a0b1c30304660904422824f1052222a0b0cbfb0712131c3b54053842604dc43e805282bf096c473415d800a03f400b414f9c9222020a5c0b50c9e00e209bcbfb002d04be5fd8b788253153c0a741258fb6207c1f68824822f00e42bb8cd0822315342d1829706fa01542f2410585d20412084c4fd0b620c7a04bc109012e34da086c6c90541042604b8412820f1f2c1d0836f021d02de21f83f2810f154426c4079810e1d1c35840319ec215440188f6105ae01e418040319ec20adc018816680cb0c0402a849280330064680824500c9)))) (q (q (ReplayFast.packedGroup 6 0x1c01140d3800e05ba068c0070249033e003874e819b001c0834095800e0252065c0070df9031e0038114818b001c0a440c1800e0d0205ec0070ced02e600387748167001c2fb40af800e14a2055c0070f4d02a60038352814f001c1f140a3800e1e4204fc0070ad501ce0038072813b001c599409b800e3aca038c00700e101de00380768133001c10a408f800e1f5a045c0070f2d022600387948107001c3fb4081800e1fe203fc0070ff501f600387ec80f3001c3ed406d800e1ff2035c007101501a6003881680cb001c40d405d800e2032028c0070fe9013e00388248097001c3f14045800e1f72021c0070fc900ee0038820806b001c3f84031800e208a017c0071031009e00387e68043001c3ff400d800e2072005c5e7156d001e003802f00162fec10786490c9d002e5fd800b01b6083c00b800d114601b4321860b177e1a7405b400d835a032c1a6806d0019002e01a803b004230744c380430062105c15b820f005e002c5fd8385002e1fbc00480fb004e000419f80ce8043008401a40438076083c00582130086111c1864043805e083c01a803b0c0e1f0c097403b806a083c017800b00760564020c54d033100ee0188035041e00bc5fd84170c9d00d601a8041005e083c2a1803b1d9614ea01ac035041e05cc01740358082020c01a8009041e00bc5fd8207030e19240c8831d025e00cc00b80fb0002009c11c88ad009e033a020c02f0c92083c0058384806b083c005821300f2083c10d802f17f6010401a818b0c2614ec38c8207044a047c1384035841e2fec17d800b04521dec1f6825f04c200d417082130b6a086c41885a70b5616b40ed84570e5a1c241e4847905e6111c4d940419dd6083c10d8035008214ec5b085a904ea01d479740418c1a0d5427684f515fe08b43d64035841e086c005821300f2278416a81571d96183413e402f805e0b7c01c800b17f600d43248042806b00c40208007041e25f47978045015600d420b8eeb015d00d601880071e5e25f4022803900162fec01a80b4808300e4017800700162fec16f80310b1a02d4025897d1e5e011401ac0350081012e017803900162fec16f858d008702d4018832505e20ba404c82ad0083001c107800b17f6084c03c8e631d4100be01780310016084c0478007041e3a3c0208f2f033e066c1868d9d03223804004847f0a450106018800b01a23a0429d8200805f3a3c017832700a500be01780510a06383c2388da2807f0a447328362805f33342818cce80431544032400b80820b7c02080071dc2010c744871f0102002c747830705ee00fc017400b8086001c770804100420be44ac800b013d010e0218e8f0082084c52980071dc20be4731804b087208d4028ce2b1c2211fc044404b899a21942d184891655010e0a980218082001c770802080830c9c0189033000e3b840dc845d1dde3cac30080411e5e0d3401380ab0456086a020ceef0c02187c7b5841908ba001c7708bfb00ba0eac1d684891656086c05b8305109a1b8441a814f1e7100260258cc30012010466e4009998606440288043197611ec0348cdf0af2002465440698f8601440c88cc319ae15fc23187450caa010c65d8ca90496091405b826280a7015c52940518322140c66e8cc300960106020816a8097010c65d81911986012c00080a519a638c423f811b19ad012e0218191048a1f0c41d40438472044c05b801680833a04018806100820994107897d0a76009c1da81108083010c0b540238f9e0f9c4034019834e05c47958a18800f2fec003809b0096006414f804100d600640258007048208fc14b829f01360adc1038fe100a2008c0c78fef07a20f3c07b405197f60b3431c8ecb0ba205fc0204023864e0adc03a833f0401001e1208007036e0144120858d00d6090411f8007014600141038233037200642d78bfb0426023c01c82c309020314011899d00a63a8401184810632140c09d80c71bc1014e01c8bfb037202d40aa8297036e06b410985d90b8e1acc0168ea106ae00d40d48164800f3cbc4be801900d60274040807f041e08fc1208233053e006c05c858d004e001c02986030c722fec01c83950169014e025801900d62fec029860b03261744166844d081e039c0a54053873e1782025c04b00d602640a18233091201d4027c04f0165012e4be823304a50066120804b0032083c028c58d004d012e11980990032083c5fd82130096099c1508143002e0f945fd820f0096099c150809b02b601ac04c81430032193c76683e10482005c4248571047e0534028805300da04d404784c706e2058c07a824f108a051c3d4878a80a701b45fd83bb028e0c1c19288408097026400c820f04f2012c14a8143140627a402e8213026e096c49681a104b6189c76f84c7134d012e120805d0032083c5fd821304f20a840298183011601a403e8489021a09b40258593096210441d08623098e07dc35187850daa1714493841f10f501f65fd82131106214445f883710d625dc12e86d111821a842588be903e101a6029808b0306026402e8019041e2fec109827900fa21440538207032e01a40e788ad03e205b434f86a30d4a1b5482480a9131901a61078019014e2fec11f824100ba01ac13c810d04da01a425880bd023a0cca045c183041e1224136860b04a901f611f82410032083c035807d0882) (q (ReplayFast.packedGroup 6 0x13404c80a30f8a17ac14b8ef6800304d4056806300de013443480410132005400080c3050e02c40464015802a01c2026c29d009a06cc00b404d80de18ec05685e305ba02a417f8063009a064405b8205018208e40f0809701921b6a026c06f015a18ec2f18493094a010416e8063026a0a04160820502f6078412c804d00d60f64061837700ad01be03180ad026a091409b851d09120904053804d016e07ac220406d864a02d417480a280d703048168f15048d015602a8098809b00e436d800f0182013202ac0551da2266202ac07d06ee0152003c00701290136081804c80cf11ec1914007800e026202fcd271a0a34ac23e80de8003026400980011a3d007e06d800f1a56349c682801f090234a200fc09903f2037c067801f0141011600b805f04be09cc03a83770089017e06a804280af016404780ab00f6079c033402780be009a00ec2dd1e06168c0bc806e8037006c04c40018026001c17f81f901b606440048057003a01ac6d78001019d01ae0c880130012015c00e80290082001c17f81f90002033c0358503011d01ae0c8857f1b51000600981910012015c014804101e203ec00080c480af001c17f81f901b634d4683847b0a0625e2014cbfb00d600a43248092805301ac0c88bfb0c9200a4327800180ae0002035c233001608fc120811301b1015e113817d010a0602014c0090026001c17f81f901b600a407d80cf1b5e01e4683401b800e015c00d864e80270304089801300a700e40ae800e8027030400986490196044c10285eb0179004e5cd84f3002a01ca003c131000d002e1138177010a1ed2003c205000e004c144800a800f001c009400b813a295a003c019000e014c2b8812f08d21b4435080bf06de07cc0e787c51495001e05f80190ae204bc029806d01160224071806b0b4a295c144812b0daa1d5c01c8007018e04b427085310a66137437b837a800f04ac36c85a514ae0a9402986290ae613fc2bb831f0016034c20c845908b62f74301817b1f26001a071c451015102fe04f809d8b4a02a2049c21b088e0f2a00cc6490031017644082891181012604e82368033012400c837500c900660548ed10152169452b8019099a0a2474b8a1c803302a42d2809f01b60b8c02980a90b4a295c311809f017e087c02e8a1d0032024c76f40bf8b4a027c06d800f19ea32b412080be81bf02640fc848f038102fe06d809f015233dc05f8cbf04663b842c6812e806f091432b86610d5e1d145fc8859049608e401b40dd8226005a06dc0ad0b4a061a04ec09d052201da04ec077024e0d8c300809d04e9017e490837700bd03561bb8058819f1bb4015832a81630ddc520408f80b2018c01d4087800a02c4050857b1b19012e02584c7004d01e603c8063106e131c043407980f2131c047409f94ae131c029405780ae027a066c1f90131015e02b80da8037015c00d40bd80ae033204ac057012902e602b80b88153015c05440a380ae028a04dc057013502ee02b8ed28133015c04c408f80ae023a041c057010502ce02b88f08157015c50740a580ae2472025c0570095023602b8a44810f015c419407b80ae268201dc057007500d602b80348063015c018402f80ae00ba03ac05711c5019e02b8aa680c3015c555405f80ae249202cc0571245015602b899a8093015c545404780ae27fa016c0571519009602b8aae804711ec34a4011807203f4007c025198a00446678ccd0a0611ec023800f0046332c11f82330482001465c8cd10a2a029432c87690ebe1d8c356874b04fe132413384ab0059011e657800f004600946628011008e196402a4047801e011c024805584823342024c025198a004466784ad090201542644047801e1d3439c8039048208cc6688ccd170632e2007c025198a0044667800f198e12ac0118ccb001216fc666847b0a0613243a4864b194e011c0ba400f809200140118ccb004a33140088ccf001e0ec466885e9085e01562818ccc8093008c05d80cb00cd008e0128cc50022333c6668503004500960128ccf009201540c34049809200940c38cce809301646688ccb004a333c05684510b5e0124646832d0dc61c942138781027e001411f80088093009466780ad087216bc02c8cd1090a018406084890f6201d43ac80491d361b8c39c80bd0a1e14f202cc025010e333a016cef7198d00961698ca7199a331401280c10f620352012ccc5191a33340128ca6804713141d5800f022e2a2a010c0930a06003c017401380261694011401380b2004c0118209131600cc5118b99002e253406f805f005a28b40108a250fa603aa02cc0231e8e004e00980590059004e0c38135002600cc010894d00ee1ebc0318d3f17f61e92009c07b0132004c0c6407b841228a44a680230c7e116474b802d004600842d28429145a19d451240599e56008a019c0331452008c03d8a2100420da406e8a1308c23d8c0bd82428067008c27c80ab019e0d845094023944e008c0108a2706e6284a011c0230165006e01984f5011a080c2f5809b00b208bc00d40a782523bb2003c0a7000d00660d2801881bb018437940c78c52141a056c0ad030d030e28b82f50c3102be016896b00c60192056c061200e004404384d5176e030c25a80a9014602bc06381051f02175c056408780c2021a06dc43d04c2132a050c0a10009008e0078326800f) (ReplayFast.packedGroup 4 0x1d41418519002308e405b400f800a00e414d8241046608fc02c8003810e03ec0018cef195606ac679400b800a00e4056800b12de0a7448f825f000e2382005c039015a002c00780110176004e0708245088100460028039015a018455684c7088238dc11c8283007e282a007c005004e029448f813d04be23bc13988e080170014056829b0482009c052891f098e0382003c04d04761462002cbfb0042006c00380cd00221924005801f002600e400780910b4a0bfc002802507be035c05740218036033400885a50016004c21b802880370044324800b00aa006c00fc24500a5006e01c85a500a6035c465896b12da1e3c25c8032800b0bfc002801f004207bc070805c8023001c00d86490021006e324801b00ab192419e40418a7202da010c00f0322010468f80211c1100a601480548027004c02a405f83f2078202dc1f91fc1010600781911c12380402d8066802301b401c400b847e044c120858d013208cc005801300c60102002c0110009010600b804100be0a5404d80a280c7090411f801700823cac02fc0af06a200440434057863a0cba026cf0309262e42000c13500ee018c09b851d048a08fc2c680c300010096061805e80030004031804d051a2ab41bb8024809b34c400481031a3d010628e80dc802b081402a40018002))) (q (q (ReplayFast.packedGroup 3 0x131c00880348037001402882730a3201fc11c8281016d004e05680b9000201a40078007013e0dc40174011800a000c28c828d0021000e01c8241046608fc001400f8072006417f81370c92013c01d84c71cae36dc2208cf1018200dc01580571a7d002e0f5805b014d001e00980388003001405c80150c9202a4000813701e201b2000c005026e0004056803900160ddc007896f053a016412f800700e9003e000813700160ddc17f80ad001e006c0118025050600b2012c021008d008e0c88e37001236a400f8022804300140248239007d007e01c80b71b5208e41258de68037001401c80f1004e0164022825f0166) (ReplayFast.packedGroup 2 0x64021808105fe0a040c88e37001236a400f803c800702e40008069000600341f68136801b02b400c813701e2003400784c708de09142c6806c801f1924068400d8c9200ea001c137000a02b405c8001001e001c00982ff0006012c14d8021001a008c018828301050036263800c800700e412f80030036)) (q (ReplayFast.packedGroup 1 0x2b405c800100d2000c25d896f1236005c00383ed00c9001e002891b002e18ec14e801d0012001c00580c1048a07b402f85e2801702dc00580408013) (ReplayFast.packedGroup 0 0x147688005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22170 : (runProg 6 (evenMask 217) (s22170,get4 s22170 0) p22170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4855,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1171,(R (R Z5678 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2312,(R Z6522 u116 116),Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R Z7633 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z331 79),Z5010,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1508,(R (R Z5809 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z6708 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩,⟨⟨Z583,Z5146,Z583,Z583⟩,⟨(R u40 Z1819 40),Z6044,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2870,(R Z6898 u116 116),Z2870,Z2870⟩,Z3699⟩,⟨⟨(R u79 Z746 79),(R Z5417 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z6284 u83 83) u116 116),Z2083,Z2083⟩,⟨Z3093,Z7124,Z3093,Z3093⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4901,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u26 26),(R (R Z5717 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z6559 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R (R Z7680 u92 92) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5028 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1550 u86 86),Z5863,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2670 u20 20),(R Z6744 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3528⟩,⟨⟨(R u15 Z634 15),Z5189,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6084 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R Z6972 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3743⟩,⟨⟨(R u15 Z764 15),Z5506,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2168 106),(R Z6332 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7338 u83 83) u92 92) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4155 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4942 u86 86),Z194,Z194⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5748,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6654 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7730 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z481 u42 42),Z5056,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1655 u92 92),(R Z5970 u68 68),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2750,(R Z6817 u68 68),Z2750,Z2750⟩,Z3586⟩,⟨⟨Z692,(R (R (R Z5354 u38 38) u86 86) u102 102),Z692,Z692⟩,⟨(R Z1919 u102 102),Z6132,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z2994 106),(R Z7030 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3797⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5614,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2191,Z6445,Z2191,Z2191⟩,⟨Z3199,(R Z7423 u92 92),Z3199,Z3199⟩,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨Z255,Z4983,Z255,Z255⟩,⟨Z1413,Z5779,Z1413,Z1413⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6678 u108 108) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3359⟩,⟨⟨(R u15 Z531 15),Z5123,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R (R Z6012 u68 68) u108 108),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6839 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩,⟨⟨Z720,(R (R (R Z5382 u38 38) u86 86) u102 102),Z720,Z720⟩,⟨(R Z2028 u104 104),Z6166,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7095 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3843⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5650,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2249,(R (R Z6482 u92 92) u116 116),Z2249,Z2249⟩,⟨Z3224,(R (R Z7575 u92 92) u116 116),Z3224,Z3224⟩,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5701,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2321,Z6532,Z2321,Z2321⟩,⟨(R u127 Z3252 127),(R Z7641 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z343 79),Z5015,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1515,(R (R Z5813 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2595 49),(R (R Z6715 u68 68) u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3456⟩,⟨⟨Z590,(R (R Z5157 u38 38) u102 102),Z590,Z590⟩,⟨(R u40 Z1825 40),Z6058,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u88 Z2889 88),(R (R Z6929 u83 83) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3719⟩,⟨⟨(R u79 Z750 79),Z5443,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2105 u42 42),(R Z6290 u83 83),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7136,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z3880⟩⟩,⟨⟨⟨Z88,Z4908,Z88,Z88⟩,⟨(R u90 Z1265 90),(R (R Z5722 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2375 106),Z6566,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3269 63),(R Z7684 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5035,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5868,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R (R Z6768 u68 68) u83 83),Z2700,Z2700⟩,Z3539⟩,⟨⟨(R u79 Z648 79),(R Z5314 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,Z6099,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R Z6980 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3758⟩,⟨⟨(R u15 Z768 15),Z5596,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2172 106),Z6348,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3164 127),(R (R Z7348 u83 83) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4948 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5752,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6662 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7738 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5078 u86 86),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5982 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),(R (R (R Z6824 u68 68) u92 92) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3594⟩,⟨⟨Z702,(R Z5362 u86 86),Z702,Z702⟩,⟨Z1977,Z6147,Z1977,Z1977⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7035 u116 116),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3811⟩,⟨⟨Z937,(R (R Z5622 u38 38) u102 102),Z937,Z937⟩,⟨Z2214,(R Z6450 u92 92),Z2214,Z2214⟩,⟨Z3203,Z7436,Z3203,Z3203⟩,(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4989,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,(R (R Z5791 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6683 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R u79 Z555 79),Z5127,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1796,(R (R Z6019 u68 68) u116 116),Z1796,Z1796⟩,⟨(R u127 Z2837 127),(R (R Z6851 u68 68) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z2037 40),(R Z6236 u83 83),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3854⟩,⟨⟨Z1084,(R (R Z5654 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2259,(R Z6488 u92 92),Z2259,Z2259⟩,⟨Z3228,Z7584,Z3228,Z3228⟩,(R (R (R Z4790 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5707,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2343,Z6539,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z7650 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u40 Z360 40),Z5019,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1529,Z5824,Z1529,Z1529⟩,⟨(R u49 Z2607 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3463⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5162 u38 38) u102 102),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u40 Z1830 40),Z6064,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2914 49),(R Z6941 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3726⟩,⟨⟨(R u79 Z754 79),Z5468,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2110 106),(R Z6304 u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z7166 u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4917,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1287 u81 81),Z5729,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2381 106),Z6580,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3273 63),(R Z7692 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z447 65),Z5048,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5915,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6783 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3559⟩,⟨⟨(R u79 Z659 79),(R Z5342 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),Z6110,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2966,(R Z6987 u108 108),Z2966,Z2966⟩,Z3763⟩,⟨⟨(R u79 Z788 79),Z5600,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2182 106),Z6412,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3182,(R Z7352 u83 83),Z3182,Z3182⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4953,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R Z5757 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2454,Z6667,Z2454,Z2454⟩,⟨Z3325,(R Z7767 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z497 90),(R Z5085 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z6828 u68 68) u92 92),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3615⟩,⟨⟨Z708,(R Z5369 u86 86),Z708,Z708⟩,⟨Z1990,Z6155,Z1990,Z1990⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7065 u83 83) u116 116),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3823⟩,⟨⟨Z1025,Z5630,Z1025,Z1025⟩,⟨Z2235,(R Z6464 u92 92),Z2235,Z2235⟩,⟨Z3213,(R Z7450 u116 116),Z3213,Z3213⟩,(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z5000,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1495,(R (R Z5795 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z6688 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨Z1800,(R Z6024 u68 68),Z1800,Z1800⟩,⟨(R u127 Z2849 127),(R (R Z6876 u68 68) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩,⟨⟨(R u15 Z732 15),(R Z5404 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z2047 40),(R (R Z6248 u83 83) u92 92),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3071,(R Z7112 u92 92),Z3071,Z3071⟩,Z3861⟩,⟨⟨(R (R Z1097 u18 18) u24 24),Z5662,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2263 u42 42),Z6494,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3235 63),Z7596,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4873 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1251,Z5713,Z1251,Z1251⟩,⟨Z2348,(R Z6551 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7673 u92 92) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5024 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1536,Z5833,Z1536,Z1536⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6730 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3505⟩,⟨⟨Z618,Z5183,Z618,Z618⟩,⟨(R u40 Z1835 40),Z6078,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2932 49),(R Z6968 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3732⟩,⟨⟨(R u15 Z760 15),(R (R Z5477 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2116 106),Z6312,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3136 63),(R Z7299 u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4937 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5744,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2390,(R Z6612 u108 108),Z2390,Z2390⟩,⟨(R u127 Z3293 127),(R Z7726 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z455,Z5052,Z455,Z455⟩,⟨(R Z1628 u24 24),(R Z5958 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩,⟨⟨Z688,(R Z5350 u86 86),Z688,Z688⟩,⟨Z1912,(R Z6124 u92 92),Z1912,Z1912⟩,⟨(R (R Z2988 u26 26) u42 42),Z7000,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3773⟩,⟨⟨(R u79 Z793 79),Z5607,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6436,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3194,(R (R Z7395 u83 83) u116 116),Z3194,Z3194⟩,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4964,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5763,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6672,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3352,(R Z7848 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z513 15),Z5101,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1735 u38 38),(R Z6007 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z6835 u68 68),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,Z3619⟩,⟨⟨Z715,(R (R (R Z5373 u38 38) u86 86) u102 102),Z715,Z715⟩,⟨Z2019,(R Z6160 u116 116),Z2019,Z2019⟩,⟨(R u63 Z3031 63),Z7071,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3830⟩,⟨⟨Z1046,Z5646,Z1046,Z1046⟩,⟨(R Z2240 u108 108),(R (R Z6474 u92 92) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3219,Z7467,Z3219,Z3219⟩,Z4749⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5004,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1500,(R (R Z5805 u38 38) u102 102),Z1500,Z1500⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6700,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3432⟩,⟨⟨Z577,(R (R Z5139 u38 38) u102 102),Z577,Z577⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨Z2859,(R Z6885 u83 83),Z2859,Z2859⟩,Z3690⟩,⟨⟨(R u79 Z742 79),(R Z5413 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z6272 u83 83),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z3086,(R Z7116 u92 92),Z3086,Z3086⟩,Z3866⟩,⟨⟨Z1129,Z5671,Z1129,Z1129⟩,⟨Z2300,Z6510,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R Z7626 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1181 u83 83),(R (R Z5679 u38 38) u102 102),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2315,Z6526,Z2315,Z2315⟩,⟨(R u127 Z3249 127),(R (R Z7638 u92 92) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z335 79),Z5011,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1509,(R (R Z5810 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6711,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩,⟨⟨Z585,Z5147,Z585,Z585⟩,⟨Z1821,Z6052,Z1821,Z1821⟩,⟨(R u40 Z2871 40),Z6900,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3701⟩,⟨⟨(R u79 Z747 79),Z5431,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2096,(R Z6286 u83 83),Z2096,Z2096⟩,⟨Z3094,(R Z7125 u116 116),Z3094,Z3094⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4902,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),(R (R Z5719 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6560 u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),(R (R Z7681 u92 92) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z411 1),Z5032,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨(R Z2671 u20 20),(R Z6746 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3531⟩,⟨⟨(R u79 Z645 79),Z5190,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6088,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z6977 u92 92) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3745⟩,⟨⟨(R u15 Z765 15),Z5587,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2169 106),Z6336,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3154 127),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1333 90),Z5749,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7731 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5075 u86 86),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5972 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R (R Z6818 u68 68) u92 92),Z2753,Z2753⟩,Z3587⟩,⟨⟨Z694,(R Z5359 u86 86),Z694,Z694⟩,⟨(R Z1920 u102 102),Z6136,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u90 Z2995 90),(R Z7031 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3799⟩,⟨⟨Z934,Z5615,Z934,Z934⟩,⟨Z2210,Z6446,Z2210,Z2210⟩,⟨Z3200,(R Z7426 u92 92),Z3200,Z3200⟩,Z4636⟩⟩,⟨⟨⟨Z261,Z4986,Z261,Z261⟩,⟨(R (R Z1418 u20 20) u26 26),Z5780,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z6679 u108 108) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3372⟩,⟨⟨(R u79 Z545 79),Z5124,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1783,(R Z6015 u68 68),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R (R Z6843 u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩,⟨⟨Z721,(R (R (R Z5384 u38 38) u86 86) u102 102),Z721,Z721⟩,⟨Z2029,Z6167,Z2029,Z2029⟩,⟨(R u127 Z3051 127),Z7096,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3845⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5651,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2250,(R (R Z6483 u92 92) u116 116),Z2250,Z2250⟩,⟨Z3225,(R Z7576 u92 92),Z3225,Z3225⟩,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1217 88),Z5703,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R Z7642 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),Z5016,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1516,(R (R Z5814 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2596 49),(R Z6718 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3458⟩,⟨⟨Z591,(R (R Z5159 u38 38) u102 102),Z591,Z591⟩,⟨Z1826,Z6060,Z1826,Z1826⟩,⟨(R u88 Z2900 88),(R Z6930 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3722⟩,⟨⟨(R u79 Z751 79),(R (R Z5455 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2107 u42 42),(R Z6291 u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7151,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4910,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1267 90),(R (R Z5723 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2377,Z6567,Z2377,Z2377⟩,⟨(R u63 Z3270 63),(R (R Z7685 u92 92) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5043,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5869,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R (R (R Z6774 u68 68) u83 83) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨(R u79 Z656 79),(R Z5316 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,Z6100,Z1885,Z1885⟩,⟨(R u113 Z2958 113),(R Z6981 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3759⟩,⟨⟨(R u79 Z785 79),Z5597,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2179 106),(R Z6402 u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3165 127),(R Z7349 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4949 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,(R (R Z5753 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6663 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7739,Z3320,Z3320⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5984 u68 68) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),(R (R Z6825 u68 68) u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3595⟩,⟨⟨Z704,(R Z5363 u86 86),Z704,Z704⟩,⟨(R u40 Z1978 40),Z6148,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3003 106),Z7036,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3813⟩,⟨⟨(R Z940 u20 20),(R (R Z5623 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2215,(R Z6452 u92 92),Z2215,Z2215⟩,⟨Z3208,(R Z7439 u108 108),Z3208,Z3208⟩,Z4738⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4990,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1471,(R (R Z5792 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z6684 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R u79 Z556 79),Z5128,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1797,(R (R Z6020 u68 68) u116 116),Z1797,Z1797⟩,⟨(R u127 Z2840 127),(R (R Z6853 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z2038 40),(R Z6242 u83 83),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3062 127),(R Z7107 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3858⟩,⟨⟨Z1085,Z5659,Z1085,Z1085⟩,⟨Z2260,(R Z6490 u92 92),Z2260,Z2260⟩,⟨Z3229,Z7586,Z3229,Z3229⟩,(R Z4797 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4870 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5708 u38 38) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2344,Z6540,Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R (R Z7662 u92 92) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u40 Z366 40),Z5020,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1530,Z5826,Z1530,Z1530⟩,⟨(R u49 Z2609 49),(R Z6727 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3465⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5163 u38 38) u102 102),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u40 Z1831 40),Z6067,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2920 49),Z6945,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3727⟩,⟨⟨(R u79 Z755 79),Z5469,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2112 106),Z6308,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,(R Z7170 u116 116),Z3124,Z3124⟩,Z3975⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4918,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5730,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2384,Z6596,Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R Z7694 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z449 65),Z5049,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5935 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6785 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3560⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z6112,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2976,(R Z6989 u116 116),Z2976,Z2976⟩,Z3765⟩,⟨⟨(R u79 Z790 79),Z5602,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6428,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3185,(R Z7360 u83 83),Z3185,Z3185⟩,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4954,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5758 u38 38) u102 102),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u40 Z2465 40),Z6668,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3327,Z7768,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z498 106),(R Z5086 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1712,(R Z5991 u68 68),Z1712,Z1712⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6829 u68 68),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3616⟩,⟨⟨Z710,(R Z5370 u86 86),Z710,Z710⟩,⟨Z2003,Z6156,Z2003,Z2003⟩,⟨Z3018,(R Z7066 u83 83),Z3018,Z3018⟩,Z3826⟩,⟨⟨Z1026,Z5631,Z1026,Z1026⟩,⟨(R Z2236 u108 108),(R Z6470 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3214,(R Z7463 u108 108),Z3214,Z3214⟩,Z4745⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z5001,(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨Z1496,(R (R Z5802 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R Z6692 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩,⟨⟨Z567,Z5136,Z567,Z567⟩,⟨Z1808,(R Z6026 u68 68),Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R (R Z6877 u68 68) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3666⟩,⟨⟨(R u15 Z735 15),(R Z5406 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z2048 40),(R Z6250 u83 83),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3079,(R (R Z7113 u92 92) u108 108),Z3079,Z3079⟩,Z3862⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R (R Z5663 u38 38) u102 102),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2264 u42 42),Z6496,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3237 63),Z7611,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4874 u38 38) u102 102),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1254,Z5714,Z1254,Z1254⟩,⟨Z2351,(R Z6552 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z7674 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5025 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1538 90),Z5853,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2652,(R Z6733 u68 68),Z2652,Z2652⟩,Z3517⟩,⟨⟨(R u15 Z621 15),Z5186,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1836 40),Z6079,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2935,Z6969,Z2935,Z2935⟩,Z3733⟩,⟨⟨(R u15 Z761 15),(R (R Z5478 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2125,Z6326,Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R Z7331 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4059 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4939 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5745,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u106 Z2393 106),Z6616,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3294 127),(R Z7727 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z459,Z5053,Z459,Z459⟩,⟨Z1629,(R Z5960 u68 68),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z6807 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩,⟨⟨Z689,(R Z5351 u86 86),Z689,Z689⟩,⟨Z1913,Z6126,Z1913,Z1913⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7024 u116 116),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3793⟩,⟨⟨(R u79 Z794 79),(R (R Z5608 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2187 106),(R Z6438 u116 116),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3195,(R Z7397 u83 83),Z3195,Z3195⟩,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨Z244,Z4979,Z244,Z244⟩,⟨Z1400,Z5764,Z1400,Z1400⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6674 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3353,(R Z7852 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z517 15),Z5115,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1736 u42 42),(R Z6008 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2806,(R (R Z6836 u68 68) u116 116),Z2806,Z2806⟩,Z3620⟩,⟨⟨Z717,(R Z5377 u86 86),Z717,Z717⟩,⟨(R Z2024 u104 104),Z6162,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),Z7074,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3832⟩,⟨⟨Z1048,Z5647,Z1048,Z1048⟩,⟨Z2241,(R (R Z6475 u92 92) u108 108),Z2241,Z2241⟩,⟨Z3220,(R Z7481 u108 108),Z3220,Z3220⟩,Z4750⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5007,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1502,(R (R Z5806 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R Z6702 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3433⟩,⟨⟨Z579,Z5143,Z579,Z579⟩,⟨Z1815,Z6032,Z1815,Z1815⟩,⟨Z2860,(R Z6889 u92 92),Z2860,Z2860⟩,Z3691⟩,⟨⟨(R u79 Z743 79),(R Z5414 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z6276 u83 83) u108 108),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3087,(R Z7117 u92 92),Z3087,Z3087⟩,Z3868⟩,⟨⟨Z1141,(R (R Z5672 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2301,Z6512,Z2301,Z2301⟩,⟨(R u63 Z3242 63),Z7629,(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4859 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5698,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2318,Z6528,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7639 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5012 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,(R (R Z5811 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6712,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3454⟩,⟨⟨Z588,(R (R Z5148 u38 38) u102 102),Z588,Z588⟩,⟨Z1822,(R Z6054 u92 92),Z1822,Z1822⟩,⟨(R u40 Z2873 40),(R (R Z6920 u83 83) u92 92),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3703⟩,⟨⟨(R u79 Z748 79),Z5432,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2102,(R Z6287 u83 83),Z2102,Z2102⟩,⟨Z3096,Z7126,Z3096,Z3096⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4903,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1262 90),(R (R Z5720 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6563,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z7682 u92 92) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z414 1),Z5033,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5865,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2672 u20 20),(R Z6747 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),Z5191,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z6090 u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2952 113),(R Z6978 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3746⟩,⟨⟨(R u15 Z766 15),Z5594,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2170 106),(R Z6338 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3162 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4263 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4946 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5750,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6656 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),Z7732,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5076 u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5978 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,(R (R Z6819 u68 68) u92 92),Z2757,Z2757⟩,Z3589⟩,⟨⟨Z695,(R Z5360 u86 86),Z695,Z695⟩,⟨(R Z1922 u102 102),Z6140,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z2997 106),Z7032,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3800⟩,⟨⟨Z935,Z5616,Z935,Z935⟩,⟨Z2211,Z6447,Z2211,Z2211⟩,⟨Z3201,(R (R Z7429 u92 92) u108 108),Z3201,Z3201⟩,Z4731⟩⟩,⟨⟨⟨Z268,Z4987,Z268,Z268⟩,⟨(R (R Z1420 u20 20) u26 26),Z5784,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3375⟩,⟨⟨(R u79 Z550 79),Z5125,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1786,(R Z6016 u68 68),Z1786,Z1786⟩,⟨(R u63 Z2826 63),(R (R Z6845 u68 68) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩,⟨⟨Z722,(R (R (R Z5385 u38 38) u86 86) u102 102),Z722,Z722⟩,⟨(R u40 Z2035 40),Z6168,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3056 127),(R Z7104 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3847⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5652,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2251,(R (R Z6484 u92 92) u116 116),Z2251,Z2251⟩,⟨Z3226,(R Z7577 u92 92),Z3226,Z3226⟩,Z4766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1218 88),Z5704,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2338,Z6536,Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R (R Z7647 u92 92) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5017,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1520,(R (R Z5815 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5160 u38 38) u102 102),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1828,Z6062,Z1828,Z1828⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6931 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3724⟩,⟨⟨(R u79 Z752 79),Z5463,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2108 u42 42),(R Z6292 u83 83),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z7164 u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4912 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1268 90),(R (R Z5724 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2378,Z6568,Z2378,Z2378⟩,⟨(R u63 Z3271 63),(R (R Z7686 u92 92) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z441 65),Z5045,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5871,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z6777 u68 68) u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨(R u79 Z657 79),(R Z5340 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),(R Z6106 u83 83),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2961,Z6982,Z2961,Z2961⟩,Z3760⟩,⟨⟨(R u79 Z786 79),Z5598,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2180 106),(R Z6404 u92 92),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3166 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4950 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R (R Z5755 u38 38) u102 102),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R (R Z7760 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z492 106),(R Z5083 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5986 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩,⟨⟨Z705,(R (R (R Z5364 u38 38) u86 86) u102 102),Z705,Z705⟩,⟨(R u40 Z1980 40),(R Z6150 u108 108),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u90 Z3004 90),(R (R Z7056 u83 83) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3814⟩,⟨⟨(R Z941 u20 20),Z5628,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2229,(R Z6454 u92 92),Z2229,Z2229⟩,⟨Z3211,Z7443,Z3211,Z3211⟩,Z4740⟩⟩,⟨⟨⟨Z275,Z4991,Z275,Z275⟩,⟨Z1481,(R (R Z5793 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z6686 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u79 Z557 79),(R (R Z5129 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1798,(R Z6022 u68 68),Z1798,Z1798⟩,⟨(R u127 Z2846 127),(R Z6854 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3647⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z2039 40),(R Z6244 u83 83),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3063 127),(R Z7108 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3859⟩,⟨⟨Z1086,Z5660,Z1086,Z1086⟩,⟨Z2261,(R Z6491 u92 92),Z2261,Z2261⟩,⟨(R u63 Z3232 63),Z7587,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4804 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4871 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5709,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2345,Z6546,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R Z7664 u92 92) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z5021 u38 38) u102 102),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1532 90),Z5828,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R (R Z5164 u38 38) u102 102),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1832,Z6071,Z1832,Z1832⟩,⟨(R u49 Z2921 49),(R Z6959 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩,⟨⟨(R u79 Z757 79),(R (R Z5473 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2113 106),Z6310,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),(R Z7171 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4009⟩⟩,⟨⟨⟨Z159,Z4919,Z159,Z159⟩,⟨(R u90 Z1320 90),Z5731,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2386 106),Z6600,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3291 127),(R (R Z7724 u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5050,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R Z5954 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3561⟩,⟨⟨Z671,(R Z5348 u86 86),Z671,Z671⟩,⟨Z1897,Z6120,Z1897,Z1897⟩,⟨(R Z2986 u42 42),Z6990,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3767⟩,⟨⟨(R u79 Z791 79),Z5604,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6430 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3188,(R Z7368 u83 83),Z3188,Z3188⟩,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4955,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5759 u38 38) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u40 Z2468 40),Z6670,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3328,(R Z7794 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z5087 u86 86),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5992 u68 68),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6833 u68 68),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,Z3617⟩,⟨⟨Z711,(R Z5371 u86 86),Z711,Z711⟩,⟨Z2015,(R Z6158 u116 116),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7067 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3828⟩,⟨⟨Z1038,Z5643,Z1038,Z1038⟩,⟨(R Z2237 u108 108),(R Z6472 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3217,Z7464,Z3217,Z3217⟩,Z4747⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z5002,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1497,(R (R Z5803 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6696,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩,⟨⟨Z569,Z5137,Z569,Z569⟩,⟨Z1812,(R Z6027 u68 68),Z1812,Z1812⟩,⟨(R u127 Z2852 127),(R (R Z6881 u68 68) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3686⟩,⟨⟨(R u15 Z737 15),(R Z5408 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z2049 40),(R Z6256 u83 83),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3080,(R Z7114 u92 92),Z3080,Z3080⟩,Z3863⟩,⟨⟨(R Z1100 u24 24),Z5667,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2266 u42 42),Z6500,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3238 63),Z7621,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4875 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1256 u26 26),Z5715,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2352,Z6556,Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R Z7678 u92 92) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5026 u38 38) u102 102),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1539 90),Z5855,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2664,(R (R Z6736 u68 68) u92 92),Z2664,Z2664⟩,Z3521⟩,⟨⟨(R u15 Z622 15),Z5187,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1837 40),Z6080,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2940 113),Z6970,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3739⟩,⟨⟨(R u15 Z762 15),(R (R Z5479 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,Z6328,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4940 u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1324 90),Z5746,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2398 u102 102),Z6627,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3295 127),Z7728,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z460,Z5054,Z460,Z460⟩,⟨(R Z1630 u24 24),(R (R Z5966 u68 68) u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3581⟩,⟨⟨Z690,(R Z5352 u86 86),Z690,Z690⟩,⟨Z1917,Z6128,Z1917,Z1917⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7028 u108 108) u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5609,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6442,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3196,Z7415,Z3196,Z3196⟩,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z4981,Z247,Z247⟩,⟨Z1401,Z5775,Z1401,Z1401⟩,⟨(R Z2503 u108 108),(R Z6675 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3355⟩,⟨⟨(R u15 Z518 15),Z5116,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6010 u68 68) u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2808 63),(R Z6837 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3632⟩,⟨⟨Z718,(R Z5378 u86 86),Z718,Z718⟩,⟨(R Z2025 u104 104),Z6163,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7077 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3837⟩,⟨⟨Z1065,Z5648,Z1065,Z1065⟩,⟨Z2247,(R (R Z6476 u92 92) u108 108),Z2247,Z2247⟩,⟨Z3221,Z7488,Z3221,Z3221⟩,Z4755⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5008,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R (R Z5807 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z6706 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨Z580,Z5144,Z580,Z580⟩,⟨Z1817,(R Z6038 u83 83),Z1817,Z1817⟩,⟨(R u40 Z2862 40),Z6890,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3692⟩,⟨⟨(R u79 Z744 79),(R Z5415 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z6280 u83 83),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z3089,Z7118,Z3089,Z3089⟩,Z3873⟩,⟨⟨(R Z1153 u24 24),(R (R Z5676 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,(R Z6514 u108 108),Z2303,Z2303⟩,⟨(R u63 Z3244 63),(R Z7631 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5700,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2319,Z6531,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R (R Z7640 u92 92) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z341 79),Z5013,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1514,(R (R Z5812 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2594,(R Z6713 u68 68),Z2594,Z2594⟩,Z3455⟩,⟨⟨Z589,Z5156,Z589,Z589⟩,⟨(R u40 Z1824 40),(R Z6056 u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2881 u24 24),(R Z6921 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3716⟩,⟨⟨(R u79 Z749 79),Z5442,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2104 u42 42),(R Z6288 u83 83),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7127,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4905 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1264 90),(R (R Z5721 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6564,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7683 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z415 1),Z5034,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5866,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u20 20),(R (R (R Z6767 u68 68) u83 83) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3538⟩,⟨⟨(R u79 Z647 79),Z5192,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z6092 u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z6979 u92 92) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3756⟩,⟨⟨(R u15 Z767 15),Z5595,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2171 106),Z6344,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3163 127),(R (R Z7342 u83 83) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4271 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4947 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5751,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6660,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7736 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5077 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R (R Z6821 u68 68) u92 92),Z2768,Z2768⟩,Z3591⟩,⟨⟨Z697,(R Z5361 u86 86),Z697,Z697⟩,⟨Z1923,Z6146,Z1923,Z1923⟩,⟨(R u90 Z2998 90),(R Z7034 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3810⟩,⟨⟨Z936,(R (R Z5621 u38 38) u102 102),Z936,Z936⟩,⟨Z2212,Z6448,Z2212,Z2212⟩,⟨Z3202,(R Z7432 u92 92),Z3202,Z3202⟩,Z4733⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4988,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,(R (R Z5790 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2512 49),(R Z6682 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3376⟩,⟨⟨(R u79 Z551 79),Z5126,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1788,(R (R Z6018 u68 68) u116 116),Z1788,Z1788⟩,⟨(R u127 Z2834 127),(R Z6846 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3641⟩,⟨⟨Z723,(R (R (R Z5386 u38 38) u86 86) u102 102),Z723,Z723⟩,⟨(R u40 Z2036 40),(R Z6234 u83 83),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3057 127),Z7105,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3848⟩,⟨⟨(R Z1075 u81 81),Z5653,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2252,(R Z6486 u92 92),Z2252,Z2252⟩,⟨Z3227,(R Z7583 u108 108),Z3227,Z3227⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4867,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5705,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2342,Z6538,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R (R Z7649 u92 92) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,Z5018,Z353,Z353⟩,⟨(R u90 Z1527 90),(R (R Z5816 u38 38) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2598 49),(R Z6720 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3462⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5161 u38 38) u102 102),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u40 Z1829 40),Z6063,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2912,(R Z6934 u92 92),Z2912,Z2912⟩,Z3725⟩,⟨⟨(R u79 Z753 79),(R (R Z5464 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2109,(R Z6302 u92 92),Z2109,Z2109⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7165 u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4916,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z5728,Z1273,Z1273⟩,⟨(R u106 Z2380 106),Z6579,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3272 63),(R Z7687 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z446 65),Z5047,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5872,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩,⟨⟨(R u79 Z658 79),(R Z5341 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),(R Z6108 u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2965,Z6986,Z2965,Z2965⟩,Z3762⟩,⟨⟨(R u79 Z787 79),(R (R Z5599 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2181 106),Z6410,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3177,(R Z7351 u83 83),Z3177,Z3177⟩,(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4951 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R (R Z5756 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6666,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7766 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z5084 u86 86),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5988 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R (R Z6827 u68 68) u92 92),Z2781,Z2781⟩,Z3614⟩,⟨⟨Z706,(R Z5368 u86 86),Z706,Z706⟩,⟨(R u40 Z1981 40),(R Z6152 u108 108),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7057 u83 83),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3817⟩,⟨⟨Z1023,Z5629,Z1023,Z1023⟩,⟨Z2230,(R Z6456 u92 92),Z2230,Z2230⟩,⟨Z3212,Z7445,Z3212,Z3212⟩,Z4741⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z4993 u38 38) u102 102),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1482,(R (R Z5794 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2521 49),(R Z6687 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3412⟩,⟨⟨Z562,Z5134,Z562,Z562⟩,⟨Z1799,(R Z6023 u68 68),Z1799,Z1799⟩,⟨(R u127 Z2847 127),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3661⟩,⟨⟨(R u15 Z730 15),(R Z5395 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z2040 40),(R (R Z6246 u83 83) u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3068,(R Z7110 u92 92),Z3068,Z3068⟩,Z3860⟩,⟨⟨Z1096,Z5661,Z1096,Z1096⟩,⟨Z2262,(R Z6492 u92 92),Z2262,Z2262⟩,⟨(R u63 Z3234 63),Z7595,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4872 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z5712,Z1235,Z1235⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7665 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5023 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1533 90),Z5830,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R Z6729 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3503⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z5170,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3730⟩,⟨⟨(R u15 Z759 15),(R (R Z5476 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2115 106),Z6311,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),Z7172,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4011⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4920,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1321 90),Z5743,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 Z2387 106),(R Z6610 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3292 127),(R Z7725 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5051,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1627 u24 24),(R Z5956 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2733 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩,⟨⟨Z678,(R Z5349 u86 86),Z678,Z678⟩,⟨Z1911,(R Z6122 u92 92),Z1911,Z1911⟩,⟨(R Z2987 u26 26),Z6991,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3771⟩,⟨⟨(R u79 Z792 79),Z5605,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6432 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3191,(R (R Z7390 u83 83) u108 108),Z3191,Z3191⟩,(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4957 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1390 u92 92),(R (R Z5760 u38 38) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2477,Z6671,Z2477,Z2477⟩,⟨Z3351,(R (R Z7846 u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5093 u38 38) u102 102),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6006 u68 68),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R Z6834 u68 68) u108 108),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,Z3618⟩,⟨⟨Z712,(R Z5372 u86 86),Z712,Z712⟩,⟨Z2016,(R Z6159 u116 116),Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R Z7070 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3829⟩,⟨⟨Z1039,Z5645,Z1039,Z1039⟩,⟨(R Z2238 u108 108),(R (R Z6473 u92 92) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3218,(R Z7465 u116 116),Z3218,Z3218⟩,Z4748⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),(R (R Z5003 u38 38) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨Z1499,(R (R Z5804 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6699,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z574,Z5138,Z574,Z574⟩,⟨Z1813,(R Z6028 u68 68),Z1813,Z1813⟩,⟨Z2855,(R Z6883 u68 68),Z2855,Z2855⟩,Z3689⟩,⟨⟨(R u15 Z741 15),(R Z5411 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2050 40),(R Z6260 u83 83),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3085,(R (R Z7115 u92 92) u116 116),Z3085,Z3085⟩,Z3864⟩,⟨⟨(R (R Z1102 u18 18) u24 24),Z5668,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2268 u42 42),Z6504,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u63 Z3239 63),Z7622,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4900,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1257 u26 26),Z5716,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2358,(R Z6558 u116 116),Z2358,Z2358⟩,⟨Z3264,(R (R (R Z7679 u92 92) u108 108) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z406,(R (R Z5027 u38 38) u102 102),Z406,Z406⟩,⟨(R u90 Z1545 90),Z5858,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2669 u20 20),(R Z6737 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3527⟩,⟨⟨(R u15 Z631 15),Z5188,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1838,(R Z6082 u108 108),Z1838,Z1838⟩,⟨(R u113 Z2943 113),(R Z6971 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3742⟩,⟨⟨(R u15 Z763 15),Z5484,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2167 106),(R Z6330 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3152 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4153 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4941 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5747,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨(R u127 Z3296 127),Z7729,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z480 u26 26),Z5055,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1631 u24 24),(R (R Z5968 u68 68) u83 83),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6816 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3585⟩,⟨⟨Z691,(R Z5353 u86 86),Z691,Z691⟩,⟨(R Z1918 u102 102),Z6130,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7029 u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5613,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨Z3197,Z7422,Z3197,Z3197⟩,(R (R Z4617 u38 38) u102 102)⟩⟩,⟨⟨⟨Z250,(R (R Z4982 u38 38) u102 102),Z250,Z250⟩,⟨Z1404,Z5777,Z1404,Z1404⟩,⟨(R Z2504 u104 104),(R Z6676 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3357⟩,⟨⟨(R u15 Z519 15),(R (R Z5118 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R Z6011 u68 68) u108 108),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u63 Z2811 63),(R Z6838 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3633⟩,⟨⟨Z719,(R Z5381 u86 86),Z719,Z719⟩,⟨(R Z2027 u104 104),Z6164,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),Z7081,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3842⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5649,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2248,(R Z6480 u92 92),Z2248,Z2248⟩,⟨Z3223,(R (R Z7573 u92 92) u108 108),Z3223,Z3223⟩,Z4757⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5009,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1504,(R (R Z5808 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z6707 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩,⟨⟨Z581,Z5145,Z581,Z581⟩,⟨Z1818,(R Z6040 u83 83),Z1818,Z1818⟩,⟨(R u40 Z2865 40),(R Z6896 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3697⟩,⟨⟨(R u79 Z745 79),(R Z5416 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z6282 u83 83) u116 116),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨Z3091,(R Z7123 u108 108),Z3091,Z3091⟩,Z3874⟩,⟨⟨(R Z1154 u24 24),(R (R Z5677 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2304,Z6520,Z2304,Z2304⟩,⟨(R u63 Z3247 63),Z7632,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4850 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22170 ok22170)
