import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335360) (lf 57349) (lf 57349)) (node (lf 1548429) (lf 1638464) (lf 1548429) (lf 1548429)) (node (lf 9224371956382669815962) (lf 111056580591679) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 891820484265033796) (lf 2023663) (lf 2023663))) (node (node (lf 10403029131) (lf 917520) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232307) (lf 981897975981359182) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443613413) (lf 666609717644263436) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 10537345173) (lf 1008889886931681304) (lf 10537345173) (lf 10537345173)) (node (lf 47834057990151) (lf 1098983322371915796) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255348851) (lf 1062930883168370708) (lf 8255348851) (lf 8255348851)) (lf 3211609)) (node (node (lf 6936696433977169445004) (lf 16912449582) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14027440328) (lf 122608700391480) (lf 14027440328) (lf 14027440328)) (node (lf 113643749955258445950943320) (lf 103360267518008) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3441023))) (node (node (node (lf 1335431) (lf 1008923975214694486) (lf 1335431) (lf 1335431)) (node (lf 1378164161762451474) (lf 123152819290176) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1843423) (lf 122609505894480) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 8707809067571555745862) (lf 8657838145) (lf 8657838145))) (node (node (lf 1206980094371930116) (lf 85772107743256) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 68723570860061) (lf 14965792806) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 76972793724940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506491)) (node (node (lf 12282159251) (lf 98966516400156) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 114362027737126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724936103172250681444) (lf 134148203675686) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3440993)) (node (node (lf 1564833) (lf 12483723322) (lf 1564833) (lf 1564833)) (node (lf 16443400389) (lf 882808887433527356) (lf 16443400389) (lf 16443400389)) (node (lf 16980599027) (lf 108858631045176) (lf 16980599027) (lf 16980599027)) (lf 107212584779800))) (node (node (node (lf 1220741) (lf 98966247243792) (lf 1220741) (lf 1220741)) (node (lf 134702859460787) (lf 981902379933450326) (lf 134702859460787) (lf 134702859460787)) (node (lf 876645) (lf 1098993770618060882) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 9003074071839315427408) (lf 3293453) (lf 3293453))) (node (node (lf 1225023081257508876) (lf 1116991673835913240) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1135011022429913244) (lf 105012756414476) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846250187) (lf 1098959680723795988) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 1269787) (lf 1117002669220626460) (lf 1269787) (lf 1269787)) (node (lf 120410416439435) (lf 1004400584847409194) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549861) (lf 882798990016839722) (lf 16980549861) (lf 16980549861)) (lf 3178861)) (node (node (lf 2214797329) (lf 16644472952) (lf 2214797329) (lf 2214797329)) (node (lf 103367511432038939215052822) (lf 945863680263340100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 1062964968028782648) (lf 68727329366109) (lf 68727329366109)) (lf 981891931620196380))) (node (node (node (lf 1253511) (lf 1474576) (lf 1253511) (lf 1253511)) (node (lf 93696104730989123407855638) (lf 136353804124246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 6980100188) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 1117002668952191000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 891794096455729172) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 7674692292762348781588) (lf 7584211051) (lf 7584211051)) (lf 3490127)) (node (node (lf 33537051025429) (lf 1134992876326748188) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858300559) (lf 1099000916034355242) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880247) (lf 9002902918560800620594) (lf 16577880247) (lf 16577880247)) (lf 3309941)) (node (node (lf 19596607492) (lf 9150566945342316298294) (lf 19596607492) (lf 19596607492)) (node (lf 1549304248956297240) (lf 1099000917779185732) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1139548161054703804) (lf 7674737350748855124028) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 123158390014048)))) (node (node (node (node (lf 90119) (lf 10939662400) (lf 90119) (lf 90119)) (node (lf 129754989936780) (lf 14630469696) (lf 129754989936780) (lf 129754989936780)) (node (lf 68725987057693) (lf 111057050501194) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 936856480538820676) (lf 1958079) (lf 1958079))) (node (node (lf 13624270987) (lf 1117005965339246608) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949035) (lf 9150593980134220103758) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 936825693676027916) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 10537312389) (lf 85766202310684) (lf 10537312389) (lf 10537312389)) (node (lf 12027736550504384708614) (lf 105015306240038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332435) (lf 1098959680724336660) (lf 8255332435) (lf 8255332435)) (lf 3359067)) (node (node (lf 846763051944411276) (lf 1117015860944044078) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 63228026216531) (lf 114355585286200) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200477940) (lf 891820483057057848) (lf 140754200477940) (lf 140754200477940)) (lf 1335363))) (node (node (node (lf 1597579) (lf 1117010368419266646) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 138546787516480) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843297) (lf 1062963868517261392) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 9003074066341757288518) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1171471) (lf 9297861658262689251352) (lf 1171471) (lf 1171471)) (node (lf 1423205656064114716) (lf 1004384090159480844) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1621361844068098148) (lf 7674692288364302270476) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3350935)) (node (node (lf 14429905047) (lf 102265050841116) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 12818513958) (lf 13490512069) (lf 13490512069)) (node (lf 1675407238955417700) (lf 107758045659174) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539297)) (node (node (lf 1564827) (lf 123157382692928) (lf 1564827) (lf 1564827)) (node (lf 16376283332) (lf 122608163717180) (lf 16376283332) (lf 16376283332)) (node (lf 16846315739) (lf 111056580591672) (lf 16846315739) (lf 16846315739)) (lf 963877532842246168))) (node (node (node (lf 13221666949) (lf 963853888912556048) (lf 13221666949) (lf 13221666949)) (node (lf 134153036538034) (lf 123158725001312) (lf 134153036538034) (lf 134153036538034)) (node (lf 942187) (lf 6376095832) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 129749620588632) (lf 3457297) (lf 3457297))) (node (node (lf 3422724115) (lf 837753097870065688) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 76972794044428) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 9002776801278559600660) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 10537361555) (lf 119857237147676) (lf 10537361555) (lf 10537361555)) (node (lf 981897982089117834) (lf 1004410480452206634) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1098971775351849002) (lf 2023543) (lf 2023543)) (lf 3342701)) (node (node (lf 6509830161) (lf 123157382824032) (lf 6509830161) (lf 6509830161)) (node (lf 999917328870719638) (lf 122608700555332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419772) (lf 134148203937848) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1135014318951071772))) (node (node (node (lf 13490135173) (lf 100059853537296) (lf 13490135173) (lf 13490135173)) (node (lf 135252682399922) (lf 136354072559706) (lf 135252682399922) (lf 135252682399922)) (node (lf 8929278100447367282850) (lf 134148203995228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 1243008891927830546) (lf 123155503644696) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1613893) (lf 936830092729516052) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 8707709960891962720276) (lf 16040943823) (lf 16040943823)) (lf 3244369)) (node (node (lf 33537050976269) (lf 1474606) (lf 33537050976269) (lf 33537050976269)) (node (lf 8781650092566125297862) (lf 1004410480989077554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150697582724241866934) (lf 936846586007912498) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3449251)) (node (node (lf 32438747488267) (lf 927843783054721082) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626206978123) (lf 945864779774967878) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007711) (lf 936852082492309564) (lf 1007711) (lf 1007711)) (lf 107214598045750)))) (node (node (node (node (lf 9518817189505810874372) (lf 14362632278) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11142328850567594852390) (lf 16912449600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12839492374438441861148) (lf 1062960569982378058) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 9002947964452679057476) (lf 8658067569) (lf 8658067569))) (node (node (lf 7453250302387237781643) (lf 1117015860944044048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648923) (lf 9298140915524447191126) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986798631) (lf 846753699786588172) (lf 7986798631) (lf 7986798631)) (lf 3424567)) (node (node (lf 1237015) (lf 1116978477548290076) (lf 1237015) (lf 1237015)) (node (lf 113812943986823) (lf 105015977410598) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443662515) (lf 1098976173398310950) (lf 16443662515) (lf 16443662515)) (lf 3178845)) (node (node (lf 778273) (lf 837769598329110582) (lf 778273) (lf 778273)) (node (lf 12470512453668770955282) (lf 14965997624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17181909238) (lf 107758045659192) (lf 17181909238) (lf 17181909238)) (lf 10939269136))) (node (node (node (lf 1089541) (lf 1135026965952036954) (lf 1089541) (lf 1089541)) (node (lf 133602945163411) (lf 14631370842) (lf 133602945163411) (lf 133602945163411)) (node (lf 106390194929471084095537184) (lf 115455096979538) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 9002956978249003581520) (lf 3219847) (lf 3219847))) (node (node (lf 3154239495) (lf 1008889885857529880) (lf 3154239495) (lf 3154239495)) (node (lf 139100906021045) (lf 846753702135431180) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742763) (lf 936825694481678348) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 31338296188949) (lf 927827290380304412) (lf 31338296188949) (lf 31338296188949)) (node (lf 1663051) (lf 12818645030) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 114355115524134) (lf 16980549875) (lf 16980549875)) (lf 3260771)) (node (node (lf 1826967) (lf 113263120908366) (lf 1826967) (lf 1826967)) (node (lf 16376168596) (lf 891820484734795844) (lf 16376168596) (lf 16376168596)) (node (lf 16846119099) (lf 1098989367538040888) (lf 16846119099) (lf 16846119099)) (lf 1116982327987077144))) (node (node (node (lf 2617434119) (lf 85766202163216) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 119860592590926) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 14966128728) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 1099008059235991640) (lf 3277077) (lf 3277077))) (node (node (lf 5570453523) (lf 963853888912883736) (lf 5570453523) (lf 5570453523)) (node (lf 70922862567481) (lf 105013292875796) (lf 70922862567481) (lf 70922862567481)) (node (lf 13429788193594314408036) (lf 891794094777892884) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443)) (node (node (lf 12550627475) (lf 138548935098396) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 1004418177033715754) (lf 1695823) (lf 1695823)) (node (lf 7986896951) (lf 846774590507515954) (lf 7986896951) (lf 7986896951)) (lf 3457393)) (node (node (lf 15100813465) (lf 9150422830154240180278) (lf 15100813465) (lf 15100813465)) (node (lf 66526963769431) (lf 107764958167108) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 129749620686904) (lf 139105067245757) (lf 139105067245757)) (lf 12080930880))) (node (node (node (lf 1138699) (lf 123151745286160) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 134153237332072) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 86321931657363) (lf 8043708241229526974488) (lf 86321931657363) (lf 86321931657363)) (node (lf 1459221259480481796) (lf 81370236518420) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856946257) (lf 882786897804951572) (lf 62129856946257) (lf 62129856946257)) (lf 3195219)) (node (node (lf 85837127663781805736280084) (lf 138546787123246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092016033906830) (lf 122607492726834) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295513) (lf 1098976173398655026) (lf 66528440295513) (lf 66528440295513)) (lf 3375485)) (node (node (lf 1342130966965346314) (lf 123157785346106) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 104576584825608357357961242) (lf 108858631249990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 9002947960054632546364) (lf 2105595) (lf 2105595)) (lf 102265520652346)))) (node (node (node (node (lf 1335429) (lf 16644595832) (lf 1335429) (lf 1335429)) (node (lf 32439284424723) (lf 1135020364117164096) (lf 32439284424723) (lf 32439284424723)) (node (lf 794719) (lf 945870277333106768) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1098986069003403332) (lf 8658034785) (lf 8658034785))) (node (node (lf 9887580933094851559428) (lf 810733705034432536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150619963546) (lf 9298167939321234718810) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135255904018630) (lf 936825693676175372) (lf 135255904018630) (lf 135255904018630)) (lf 3277113)) (node (node (lf 10268893331) (lf 12080873500) (lf 10268893331) (lf 10268893331)) (node (lf 118211393151111) (lf 122608700391462) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315699) (lf 5906038822) (lf 16846315699) (lf 16846315699)) (lf 3342685)) (node (node (lf 86441664369572614215221262) (lf 100067638640694) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430134419) (lf 134153237332024) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 1098986069003108408) (lf 8389615707) (lf 8389615707)) (lf 98966986489880))) (node (node (node (lf 172037) (lf 1135030264486920288) (lf 172037) (lf 172037)) (node (lf 8929043885775664726162) (lf 16913072252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709957996704) (lf 115455701016658) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293443) (lf 1098992666073038928) (lf 3293443) (lf 3293443))) (node (node (lf 1224996691971784716) (lf 98966247571480) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685058205) (lf 909804096918732812) (lf 12685058205) (lf 12685058205)) (node (lf 16846266603) (lf 76972793987084) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 10330573028833030774806) (lf 13423050780) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12175328513094792527882) (lf 129757338239014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028021) (lf 134148203937830) (lf 139104933028021) (lf 139104933028021)) (lf 3211625)) (node (node (lf 2214830105) (lf 14362771542) (lf 2214830105) (lf 2214830105)) (node (lf 65426915254343) (lf 936856480001851455) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732019261) (lf 114356189265976) (lf 68727732019261) (lf 68727732019261)) (lf 89620667170844))) (node (node (node (lf 1237127) (lf 376848) (lf 1237127) (lf 1237127)) (node (lf 65424767508519) (lf 138552290541646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925351) (lf 129757338239064) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 14161191059) (lf 1134990677303099416) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 1004406080929234964) (lf 565315) (lf 565315)) (node (lf 1639378441600868452) (lf 81370840236052) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293515)) (node (node (lf 14698373275) (lf 9150512887853136592924) (lf 14698373275) (lf 14698373275)) (node (lf 100949364644900102929465358) (lf 122606955757610) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 1098976173398360114) (lf 16712130791) (lf 16712130791)) (lf 3424627)) (node (node (lf 2392068) (lf 100063074844726) (lf 2392068) (lf 2392068)) (node (lf 1549304248956297302) (lf 1062957271447494724) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606975724) (lf 7674728343549600366652) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 117659825102934))) (node (node (node (lf 5033271307) (lf 13825064976) (lf 5033271307) (lf 5033271307)) (node (lf 1405189058262908952) (lf 8043744299713359953998) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 893029) (lf 1099008066416705644) (lf 893029) (lf 893029)) (lf 3162411)) (node (node (lf 10537312403) (lf 8265105198911463276568) (lf 10537312403) (lf 10537312403)) (node (lf 15369543813) (lf 81370840555540) (lf 15369543813) (lf 15369543813)) (node (lf 13577380161132323242064) (lf 936830092259754004) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342675)) (node (node (lf 88521223348365) (lf 14630469678) (lf 88521223348365) (lf 88521223348365)) (node (lf 62127843434513) (lf 1098976173398679602) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 909830483788398648) (lf 66528306077753) (lf 66528306077753)) (lf 3506557)) (node (node (lf 1548459) (lf 8265069188806141919290) (lf 1548459) (lf 1548459)) (node (lf 1126021967331868874) (lf 936859779543466058) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105535) (lf 1098981670956761148) (lf 2105535) (lf 2105535)) (lf 981886984287633466))))) (node (node (node (node (node (lf 90117) (lf 548928) (lf 90117) (lf 90117)) (node (lf 1941693) (lf 136352864600128) (lf 1941693) (lf 1941693)) (node (lf 68725987057755) (lf 111063492919370) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 891820485338775620) (lf 2023647) (lf 2023647))) (node (node (lf 11476770955) (lf 16643981328) (lf 11476770955) (lf 11476770955)) (node (lf 33539064422427) (lf 9150566958536455831630) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 99516071190661) (lf 9150593950447406153752) (lf 99516071190661) (lf 99516071190661)) (node (lf 12027736550504854511682) (lf 1098959680724262932) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 1098959680724205588) (lf 7852679251) (lf 7852679251)) (lf 3227993)) (node (node (lf 720662262378037388) (lf 1135020364117164078) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15034097870) (lf 108858027065400) (lf 15034097870) (lf 15034097870)) (node (lf 113643749955258445950943288) (lf 103361072824376) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3473791))) (node (node (node (lf 1597575) (lf 1008923977362178134) (lf 1597575) (lf 1597575)) (node (lf 1378164162030886930) (lf 1117015860944044096) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1827035) (lf 114362027933776) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 108858631192646) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537246859) (lf 7895909108658213191704) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311901) (lf 107764958093380) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621357445551800420) (lf 1062926485121597452) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178813)) (node (node (lf 14429642899) (lf 1135006072613863452) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 122609505796134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250681444) (lf 882808885621522470) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473761)) (node (node (lf 1826977) (lf 1135009372759359546) (lf 1826977) (lf 1826977)) (node (lf 14161584277) (lf 909830485197799484) (lf 14161584277) (lf 14161584277)) (node (lf 16980599019) (lf 1062958370958917688) (lf 16980599019) (lf 16980599019)) (lf 10939990040))) (node (node (node (lf 1613957) (lf 819738698689216528) (lf 1613957) (lf 1613957)) (node (lf 134702322573461) (lf 1008923977697722454) (lf 134702322573461) (lf 134702322573461)) (node (lf 942181) (lf 1098993765584724050) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1098993765584797778) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 76972190007308) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 765693304271880212) (lf 16846250155) (lf 16846250155)) (lf 3342661)) (node (node (lf 3959660571) (lf 1135017067730141212) (lf 3959660571) (lf 3959660571)) (node (lf 129206509461643) (lf 846770194809847850) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980549813) (lf 909820588183715882) (lf 16980549813) (lf 16980549813)) (lf 3195245)) (node (node (lf 4362346521) (lf 16912908412) (lf 4362346521) (lf 4362346521)) (node (lf 135804116164807) (lf 1004418178778546244) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 6174736440) (lf 68727329366077) (lf 68727329366077)) (lf 1008895937198424092))) (node (node (node (lf 13490135175) (lf 117659824472080) (lf 13490135175) (lf 13490135175)) (node (lf 93696104730989123407757334) (lf 138552827412566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 14966128732) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1004411578487455764) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 846758099712180244) (lf 7584211047) (lf 7584211047)) (lf 3539279)) (node (node (lf 18143888187405) (lf 9298275991627431346204) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912858267791) (lf 846774592856358962) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781975) (lf 9002920932959310135346) (lf 16577781975) (lf 16577781975)) (lf 3342709)) (node (node (lf 30239724199943) (lf 9150593966940080570422) (lf 30239724199943) (lf 30239724199943)) (node (lf 1794139) (lf 909835982755938374) (lf 1794139) (lf 1794139)) (node (lf 1153060609204256956) (lf 891816086218522684) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 12080930928)))) (node (node (node (node (lf 155655) (lf 136352529055808) (lf 155655) (lf 155655)) (node (lf 25841409253391) (lf 15033172032) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846489067610) (lf 122609103241290) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445859000902036996286) (lf 936856480807256132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11476885643) (lf 1008923970718318608) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 1117005965339525198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 801717703244398604) (lf 7986815079) (lf 7986815079)) (lf 3227955)) (node (node (lf 12147990677) (lf 109961632137244) (lf 12147990677) (lf 12147990677)) (node (lf 98531217821735768159698950) (lf 122607492284454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7718199347) (lf 9003074038853966594068) (lf 7718199347) (lf 7718199347)) (lf 3391835)) (node (node (lf 846764701413179532) (lf 1135030259721961518) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12470512453668972421186) (lf 5906096184) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140754200477940) (lf 909834881834975288) (lf 140754200477940) (lf 140754200477940)) (lf 89620666875920))) (node (node (node (lf 1335443) (lf 1135024766928781398) (lf 1335443) (lf 1335443)) (node (lf 102816485367955) (lf 1135043453861691456) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555800657) (lf 1098992666073096272) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 936859779073704010) (lf 3162371) (lf 3162371))) (node (node (lf 3154255887) (lf 98966247424024) (lf 3154255887) (lf 3154255887)) (node (lf 1423205656265465884) (lf 105012756004876) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925227) (lf 7674728317161321299980) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 1253401) (lf 837755300114546716) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 14965997606) (lf 14027399367) (lf 14027399367)) (node (lf 1675407239156768868) (lf 107759119400998) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3162467)) (node (node (lf 1826971) (lf 136351522422848) (lf 1826971) (lf 1826971)) (node (lf 14094467220) (lf 103361073111100) (lf 14094467220) (lf 14094467220)) (node (lf 16846315707) (lf 111056849027128) (lf 16846315707) (lf 16846315707)) (lf 1008895936929988632))) (node (node (node (lf 1105927) (lf 1008889885857349648) (lf 1105927) (lf 1105927)) (node (lf 134152566751380) (lf 1117015866312949856) (lf 134152566751380) (lf 134152566751380)) (node (lf 942147) (lf 14966030424) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 134148203970648) (lf 3490065) (lf 3490065))) (node (node (lf 5570207763) (lf 102264782405656) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 122604942589964) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 9002812830075578630164) (lf 68727060930667) (lf 68727060930667)) (lf 3260743)) (node (node (lf 10537361547) (lf 123155772080156) (lf 10537361547) (lf 10537361547)) (node (lf 1053955576127045770) (lf 1004411579963850794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479)) (lf 3285391)) (node (node (lf 6510092321) (lf 138550545711216) (lf 6510092321) (lf 6510092321)) (node (lf 1108007568553951382) (lf 107764958068804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 6980075576) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1335342))) (node (node (node (lf 1646725) (lf 1116992771199516688) (lf 1646725) (lf 1646725)) (node (lf 1107989974220161174) (lf 138553095848026) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 134155384815708) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1243006692703223812) (lf 10201464856) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 178127595151426) (lf 1004417076045676564) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055)) (lf 3260753)) (node (node (lf 51129237020685) (lf 123157382692910) (lf 51129237020685) (lf 51129237020685)) (node (lf 8191291231262545068174) (lf 936846585403932722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 9002947954557074407474) (lf 2039929) (lf 2039929)) (lf 3539321)) (node (node (lf 58827831894059) (lf 102262098100282) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398212635) (lf 108858027212870) (lf 51133398212635) (lf 51133398212635)) (node (lf 974943) (lf 936852082760745020) (lf 974943) (lf 974943)) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 14631067738) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 963883575726948416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1567320846287716380) (lf 1062972121162809418) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067553) (lf 107759119564868) (lf 8658067553) (lf 8658067553))) (node (node (lf 1155085) (lf 136347495825424) (lf 1155085) (lf 1155085)) (node (lf 7010609527555859234970) (lf 1008923971792142422) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 882782497342423052) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 3691192343) (lf 819754098697355292) (lf 3691192343) (lf 3691192343)) (node (lf 127008023060679) (lf 103360468844582) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577880275) (lf 103358120001574) (lf 16577880275) (lf 16577880275)) (lf 3244381)) (node (node (lf 221207) (lf 100067638247478) (lf 221207) (lf 221207)) (node (lf 102158438020456222074355730) (lf 6174531640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181909236) (lf 107758314094648) (lf 17181909236) (lf 17181909236)) (lf 1335312))) (node (node (node (lf 1409392645) (lf 123156241973344) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 15034024032) (lf 133603213598867) (lf 133603213598867)) (node (lf 106390194929471084095471648) (lf 122609640079442) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 114355384025168) (lf 3227907) (lf 3227907))) (node (node (lf 13892706443) (lf 1116976278525034520) (lf 13892706443) (lf 13892706443)) (node (lf 12685107357) (lf 882810539720867852) (lf 12685107357) (lf 12685107357)) (node (lf 8255266859) (lf 936825695286984716) (lf 8255266859) (lf 8255266859)) (lf 3506497)) (node (node (lf 48932092846101) (lf 1008892084880932892) (lf 48932092846101) (lf 48932092846101)) (node (lf 58829979639883) (lf 6980100134) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104664576181) (lf 114356189265958) (lf 139104664576181) (lf 139104664576181)) (lf 3309923)) (node (node (lf 1564815) (lf 117661167419478) (lf 1564815) (lf 1564815)) (node (lf 1761367) (lf 909834889686761540) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 945870276460675128) (lf 2072701) (lf 2072701)) (lf 1116999920173121560))) (node (node (node (lf 4764917767) (lf 10469212176) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 129749620555839) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 134148204068956) (lf 3293461) (lf 3293461))) (node (node (lf 10134659219) (lf 1008889885857677336) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 122605478920212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639371844329750628) (lf 936830091722686484) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195211)) (node (node (lf 14698111123) (lf 7896134290838605381660) (lf 14698111123) (lf 14698111123)) (node (lf 44535523139655) (lf 93464394457130) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986798647) (lf 882803388063350834) (lf 7986798647) (lf 7986798647)) (lf 3482023)) (node (node (lf 123156108116120) (lf 9297996782744185028662) (lf 123156108116120) (lf 123156108116120)) (node (lf 53332287348761) (lf 107759119622212) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 134148204068920) (lf 141304224719085) (lf 141304224719085)) (lf 13423247523))) (node (node (node (lf 1006739467) (lf 136347495432208) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136281) (lf 16643981424) (lf 66524279136281) (lf 66524279136281)) (node (lf 860261) (lf 134148204068959) (lf 860261) (lf 860261)) (lf 3326245)) (node (node (lf 99516071190675) (lf 8265069170114444247064) (lf 99516071190675) (lf 99516071190675)) (node (lf 1459221259480481796) (lf 122605479329812) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 9002893894868871446548) (lf 70926084186217) (lf 70926084186217)) (lf 3227987)) (node (node (lf 86322065875085) (lf 1638446) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 1062972119552196658) (lf 1712209) (lf 1712209)) (node (lf 66528440295481) (lf 1098976173398753330) (lf 66528440295481) (lf 66528440295481)) (lf 3391869)) (node (node (lf 12550758539) (lf 12483166266) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357895706) (lf 122608834904134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 103360267747388) (lf 2105591) (lf 2105591)) (lf 109963646361658)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (node (lf 63225878470707) (lf 981902372551442496) (lf 63225878470707) (lf 63225878470707)) (node (lf 778331) (lf 114355585351760) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 9003074065242245660740) (lf 8658034753) (lf 8658034753))) (node (node (lf 1206973497100812292) (lf 6862891440528599253016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1548349) (lf 9298276025712291807322) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 945832893065134092) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 10268893319) (lf 963869286773473308) (lf 10268893319) (lf 10268893319)) (node (lf 127007486173319) (lf 108864469516326) (lf 127007486173319) (lf 127007486173319)) (node (lf 16309182643) (lf 6174474278) (lf 16309182643) (lf 16309182643)) (lf 3318163)) (node (node (lf 1319067) (lf 1116992775226589238) (lf 1319067) (lf 1319067)) (node (lf 16309248211) (lf 134148203995192) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 909835981346619448) (lf 8389615675) (lf 8389615675)) (lf 107214464548888))) (node (node (node (lf 4630683653) (lf 136350381572208) (lf 4630683653) (lf 4630683653)) (node (lf 8929061900174174208146) (lf 963883583377424462) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 140752589668512) (lf 122609640210514) (lf 140752589668512) (lf 140752589668512)) (node (lf 3318163) (lf 1062963868517236816) (lf 3318163) (lf 3318163))) (node (node (lf 1225023080250851340) (lf 12080840728) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091061) (lf 936825694683004940) (lf 16980091061) (lf 16980091061)) (node (lf 15906726091) (lf 1062926485121859596) (lf 15906726091) (lf 15906726091)) (lf 3195205)) (node (node (lf 10268893333) (lf 963880281889751068) (lf 10268893333) (lf 10268893333)) (node (lf 12175328519691862294538) (lf 134153237332006) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712114405) (lf 134148204068902) (lf 16712114405) (lf 16712114405)) (lf 3228009)) (node (node (lf 2214830097) (lf 14631207002) (lf 2214830097) (lf 2214830097)) (node (lf 48934106488855) (lf 936856481008582724) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727731888189) (lf 1062963868517138488) (lf 68727731888189) (lf 68727731888189)) (lf 109964250284060))) (node (node (node (lf 1630343) (lf 138546786975760) (lf 1630343) (lf 1630343)) (node (lf 30239992635415) (lf 119861129461846) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 134153237332056) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 12013723795) (lf 13423018008) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 882810540257738772) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 1062930883168108564) (lf 16980484331) (lf 16980484331)) (lf 3342667)) (node (node (lf 8043618171440365453450) (lf 8043744272225569259548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100949364644900102929432590) (lf 93465468461098) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 7231970451485188653106) (lf 16712130775) (lf 16712130775)) (lf 3178869)) (node (node (lf 2392164) (lf 1135007169977516086) (lf 2392164) (lf 2392164)) (node (lf 1549291054346977304) (lf 1062972120760156228) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445872513900345131196) (lf 7748515319844572790844) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 117660831875158))) (node (node (node (lf 5033287691) (lf 14362001424) (lf 5033287691) (lf 5033287691)) (node (lf 1405189058732695576) (lf 8265105228598277226574) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7852564549) (lf 666609714423037964) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 12147925139) (lf 963853890657894424) (lf 12147925139) (lf 12147925139)) (node (lf 1026930679425286276) (lf 122605479460884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13577380161132323209296) (lf 936830092528189460) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3424599)) (node (node (lf 103914654638229) (lf 15033172014) (lf 103914654638229) (lf 103914654638229)) (node (lf 62128917192721) (lf 103360468844600) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528305946681) (lf 936852081955274808) (lf 66528305946681) (lf 66528305946681)) (lf 3539325)) (node (node (lf 1400973) (lf 9298086856935755857978) (lf 1400973) (lf 1400973)) (node (lf 999919527894007962) (lf 1004417079669555274) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056439) (lf 103361073086524) (lf 2056439) (lf 2056439)) (lf 1008908582051905594))))) (node (node (node (node (node (lf 155653) (lf 1597504) (lf 155653) (lf 155653)) (node (lf 1941645) (lf 13825065024) (lf 1941645) (lf 1941645)) (node (lf 53332555816989) (lf 111057050468426) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 7674755369545411149892) (lf 2023615) (lf 2023615))) (node (node (lf 13624254603) (lf 16912449552) (lf 13624254603) (lf 13624254603)) (node (lf 67624059232299) (lf 9298140911126400680014) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443547845) (lf 76969572352012) (lf 16443547845) (lf 16443547845)) (lf 3506479)) (node (node (lf 10268876933) (lf 1116976278525575192) (lf 10268876933) (lf 10268876933)) (node (lf 12027664488512300269574) (lf 1099000914557960212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 1098959680724238356) (lf 7852679219) (lf 7852679219)) (lf 3277145)) (node (node (lf 846764701413228692) (lf 1008923970718318638) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15034097864) (lf 114354578513976) (lf 15034097864) (lf 15034097864)) (node (lf 113643749955258445950812216) (lf 1062952873400696888) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3506559))) (node (node (node (lf 1204363) (lf 117658683834454) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 1135030259721961536) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827031) (lf 114356189388880) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 1098987168514900038) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537246853) (lf 8264843990133075312664) (lf 10537246853) (lf 10537246853)) (node (lf 1423172670715281436) (lf 12818571352) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1621361843598311524) (lf 1098955282677432332) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3244349)) (node (node (lf 12282159239) (lf 6863008536317934354460) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 115461539381286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1675407239156768882) (lf 1062952873400696870) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3490145)) (node (node (lf 1269911) (lf 1474624) (lf 1269911) (lf 1269911)) (node (lf 16443400341) (lf 936852082962071612) (lf 16443400341) (lf 16443400341)) (node (lf 16980599003) (lf 1098987168514752568) (lf 16980599003) (lf 16980599003)) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 83567178874896) (lf 10000375941) (lf 10000375941)) (node (lf 134702859460757) (lf 1117010368754810966) (lf 134702859460757) (lf 134702859460757)) (node (lf 876647) (lf 6174736447) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 9003074072938827055186) (lf 3375377) (lf 3375377))) (node (node (lf 1543675923) (lf 8264961083723387158552) (lf 1543675923) (lf 1543675923)) (node (lf 532543) (lf 76972190040076) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 6936741465019331723284) (lf 15772246187) (lf 15772246187)) (lf 3162439)) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 129207314768011) (lf 882810541734133802) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443547829) (lf 93464394399786) (lf 16443547829) (lf 16443547829)) (lf 3244397)) (node (node (lf 6509830169) (lf 1008923976355545174) (lf 6509830169) (lf 6509830169)) (node (lf 118211661586583) (lf 107764958036036) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 6980042808) (lf 68727329235005) (lf 68727329235005)) (lf 1008913529384468508))) (node (node (node (lf 1646727) (lf 123157382692880) (lf 1646727) (lf 1646727)) (node (lf 135801968418967) (lf 123159932829786) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990851) (lf 129749620613212) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 10182728842672787832836) (lf 117657945423896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663171) (lf 909808494965243924) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 846758099980615700) (lf 7584211023) (lf 7584211023)) (lf 3178833)) (node (node (lf 33537319477269) (lf 100067638165550) (lf 33537319477269) (lf 33537319477269)) (node (lf 131405532717255) (lf 882810542271004722) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 7748569357542543196210) (lf 16577781943) (lf 16577781943)) (lf 3252619)) (node (node (lf 1324114369164140550) (lf 1116992771199991862) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 51133398278219) (lf 1004413780866187334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 909830484728037436) (lf 1056863) (lf 1056863)) (lf 138550546030716)))) (node (node (node (node (lf 548871) (lf 1638467) (lf 548871) (lf 548871)) (node (lf 61026049810471) (lf 917568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567305453124927516) (lf 111057654505546) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105473) (lf 936856481612562500) (lf 2105473) (lf 2105473))) (node (node (lf 13624369291) (lf 1117010363385823248) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 8265123247394833252438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 7674647252368028483596) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 12147925125) (lf 927827290380156956) (lf 12147925125) (lf 12147925125)) (node (lf 118211393167559) (lf 12818251814) (lf 118211393167559) (lf 118211393167559)) (node (lf 111830139851395719213236274) (lf 846774590507466790) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3473755)) (node (node (lf 270363) (lf 138546787516462) (lf 270363) (lf 270363)) (node (lf 12470404365078690807826) (lf 12818513976) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754200477940) (lf 936856480001851448) (lf 140754200477940) (lf 140754200477940)) (lf 12080930832))) (node (node (node (lf 1597587) (lf 1008926176385433690) (lf 1597587) (lf 1597587)) (node (lf 133603213615283) (lf 13826064462) (lf 133603213615283) (lf 133603213615283)) (node (lf 70925010313305) (lf 1099000918584492112) (lf 70925010313305) (lf 70925010313305)) (node (lf 3187075) (lf 945870276863344720) (lf 3187075) (lf 3187075))) (node (node (lf 5301739535) (lf 10200924184) (lf 5301739535) (lf 5301739535)) (node (lf 12685107381) (lf 122604942049292) (lf 12685107381) (lf 12685107381)) (node (lf 8255283307) (lf 7748569336651822268428) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 31337759301653) (lf 9150422815860589019164) (lf 31337759301653) (lf 31337759301653)) (node (lf 14027399365) (lf 12818546726) (lf 14027399365) (lf 14027399365)) (node (lf 16712114419) (lf 108857557303334) (lf 16712114419) (lf 16712114419)) (lf 3195235)) (node (node (lf 1237135) (lf 138550545711168) (lf 1237135) (lf 1237135)) (node (lf 16376283284) (lf 122608163815484) (lf 16376283284) (lf 16376283284)) (node (lf 16846250203) (lf 111057654333496) (lf 16846250203) (lf 16846250203)) (lf 1008913529116033048))) (node (node (node (lf 2617368583) (lf 1116976278524854288) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 1135043458961997944) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 13060808272824844976194) (lf 6980042815) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3522833) (lf 129749620686936) (lf 3522833) (lf 3522833))) (node (node (lf 3422740499) (lf 9297996766251510611992) (lf 3422740499) (lf 3422740499)) (node (lf 1564859) (lf 1062926485121916940) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 846758097833099284) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 12550643867) (lf 10469900316) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173196812426) (lf 1004413778987139114) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 7674728333653995716650) (lf 8121147447) (lf 8121147447)) (lf 3375473)) (node (node (lf 10805813401) (lf 837769590544482358) (lf 10805813401) (lf 10805813401)) (node (lf 1108007568553853078) (lf 107758515617860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 129749620588600) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 100067639058486))) (node (node (node (lf 1646745) (lf 102258876825616) (lf 1646745) (lf 1646745)) (node (lf 135252682399894) (lf 15033303136) (lf 135252682399894) (lf 135252682399894)) (node (lf 7315726437) (lf 129749620686943) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1243008891726479364) (lf 136349643374616) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 178125514752004) (lf 1004418175557320724) (lf 178125514752004) (lf 178125514752004)) (node (lf 131407344877774) (lf 7674728321559367811092) (lf 131407344877774) (lf 131407344877774)) (lf 3342673)) (node (node (lf 51131384569877) (lf 524334) (lf 51131384569877) (lf 51131384569877)) (node (lf 8781650092566125297806) (lf 105015306551346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393833) (lf 9002956961756329164850) (lf 66528440393833) (lf 66528440393833)) (lf 3187075)) (node (node (lf 1342104577880973322) (lf 1116994970222854202) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 67626072694859) (lf 108858027245638) (lf 67626072694859) (lf 67626072694859)) (node (lf 909407) (lf 936852083566051388) (lf 909407) (lf 909407)) (lf 100066497790006)))) (node (node (node (node (lf 1138821) (lf 15033720928) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 981897974504865856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846489067548) (lf 1098989367538212938) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067521) (lf 1098986069003272260) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944059559947) (lf 1135043453861691408) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227824150620029098) (lf 1117010363386036310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 891789696731381772) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 5838675991) (lf 837768497206870044) (lf 5838675991) (lf 5838675991)) (node (lf 118210990497927) (lf 107764957872166) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 107756703383590) (lf 16577880243) (lf 16577880243)) (lf 3277149)) (node (node (lf 221199) (lf 12215287862) (lf 221199) (lf 221199)) (node (lf 14698602707) (lf 12818645048) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 107759119401016) (lf 2056315) (lf 2056315)) (lf 123156241842192))) (node (node (node (lf 106501) (lf 1117015863829921888) (lf 106501) (lf 106501)) (node (lf 6863008549520194945170) (lf 1638512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 106390194929471083827036192) (lf 115455097012306) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3252619) (lf 114356189331536) (lf 3252619) (lf 3252619))) (node (node (lf 13892706439) (lf 1134990677302951960) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 882782499154460684) (lf 16980091067) (lf 16980091067)) (node (lf 7181262891) (lf 8707800028486463782924) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 10330573015638421454868) (lf 85769423683612) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12175328519692063694914) (lf 129755190755366) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662517) (lf 1098992666072973350) (lf 16443662517) (lf 16443662517)) (lf 3342691)) (node (node (lf 8191210140627507527822) (lf 123158725558368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48934106587207) (lf 909834883244310596) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 114355115524152) (lf 68727732084845) (lf 68727732084845)) (lf 98966986522652))) (node (node (node (lf 4765048839) (lf 1008892084880637968) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796951) (lf 13825343566) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 129755190755416) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 1099008059235991656) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 83570400428056) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 1004396185324437524) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441600868458) (lf 81369766494228) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244363)) (node (node (lf 12550627467) (lf 8043708243428550230044) (lf 12550627467) (lf 12550627467)) (node (lf 61028197556295) (lf 105014769680426) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 936846584397103154) (lf 7986667575) (lf 7986667575)) (lf 3506545)) (node (node (lf 1400995) (lf 12214337590) (lf 1400995) (lf 1400995)) (node (lf 66526426882073) (lf 122608700686404) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719037) (lf 1099008059235991608) (lf 141304224719037) (lf 141304224719037)) (lf 1474723))) (node (node (node (lf 1812045835) (lf 1638416) (lf 1812045835) (lf 1812045835)) (node (lf 66524816023577) (lf 16912449648) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 134155384815720) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 10268876947) (lf 9150512885654113337368) (lf 10268876947) (lf 10268876947)) (node (lf 15369576645) (lf 81370236551188) (lf 15369576645) (lf 15369576645)) (node (lf 62129722695761) (lf 9002902902068126203924) (lf 62129722695761) (lf 62129722695761)) (lf 3277139)) (node (node (lf 103914386186389) (lf 13825065006) (lf 103914386186389) (lf 103914386186389)) (node (lf 62128917192783) (lf 1098976173398417458) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621122617) (lf 9003074055346641010738) (lf 70926621122617) (lf 70926621122617)) (lf 3416479)) (node (node (lf 15772115115) (lf 136351925076026) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 103361073053756) (lf 2105583) (lf 2105583)) (lf 12483584058)))) (node (node (node (node (lf 1138823) (lf 1008919577168183374) (lf 1138823) (lf 1138823)) (node (lf 1378133375436873746) (lf 1008923970718318656) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 778327) (lf 122609505861712) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 936857580050448454) (lf 8657969249) (lf 8657969249))) (node (node (lf 1206980094371930122) (lf 702645109048705048) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35738222026781) (lf 1117015860944175200) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 76971719983116) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 12282175639) (lf 981883685282988060) (lf 12282175639) (lf 12282175639)) (node (lf 8486466157489772093634) (lf 122608834625574) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224480056519836713138) (lf 6979780646) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375457)) (node (node (lf 1319063) (lf 1135007173736103990) (lf 1319063) (lf 1319063)) (node (lf 14698569875) (lf 134155384815672) (lf 14698569875) (lf 14698569875)) (node (lf 8255332411) (lf 936857579513495608) (lf 8255332411) (lf 8255332411)) (lf 878301993096364056))) (node (node (node (lf 565253) (lf 138551552344176) (lf 565253) (lf 565253)) (node (lf 8929061901273685835922) (lf 1008919579651211342) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1153045214564843680) (lf 1062964968028889170) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326211) (lf 1098992666073071696) (lf 3326211) (lf 3326211))) (node (node (lf 10035389081661512728588) (lf 963869286505037848) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 139100905971869) (lf 945832893937762316) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943819) (lf 1098955282677694476) (lf 16040943819) (lf 16040943819)) (lf 3227973)) (node (node (lf 10805780629) (lf 981894680399265820) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233317385788735498) (lf 134148203995174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905641205941) (lf 1099008059235991590) (lf 136905641205941) (lf 136905641205941)) (lf 3260777)) (node (node (lf 4362346525) (lf 15033860192) (lf 4362346525) (lf 4362346525)) (node (lf 65426781003847) (lf 1004417079266902084) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558125) (lf 1098992666072973368) (lf 70926889558125) (lf 70926889558125)) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 100067638165520) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 123159664394326) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 134148203995224) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 12013756563) (lf 963880281621315608) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 882786897200971796) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 7231970434992514236436) (lf 16980484325) (lf 16980484325)) (lf 3359055)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 114912858300615) (lf 122606955855914) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130743) (lf 7674728338052042227762) (lf 16712130743) (lf 16712130743)) (lf 3195253)) (node (node (lf 19596607492) (lf 13423263798) (lf 19596607492) (lf 19596607492)) (node (lf 1549304248486510616) (lf 1098986074036666436) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153060609606975676) (lf 882808886963765308) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 119859855130714))) (node (node (node (lf 5033517067) (lf 14630469648) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 958565) (lf 6936642381429482881036) (lf 958565) (lf 958565)) (lf 3326251)) (node (node (lf 86321931657349) (lf 9150548914451132366872) (lf 86321931657349) (lf 86321931657349)) (node (lf 1630279) (lf 1062930883168428052) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 9002947938064399990804) (lf 1990771) (lf 1990771)) (lf 3473751)) (node (node (lf 103914654638221) (lf 917550) (lf 103914654638221) (lf 103914654638221)) (node (lf 1513271053890756686) (lf 107764957872184) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926621024345) (lf 945859281344233528) (lf 70926621024345) (lf 70926621024345)) (lf 3359103)) (node (node (lf 1941675) (lf 1135009369001164858) (lf 1941675) (lf 1941675)) (node (lf 1126021967331868826) (lf 945866978798223434) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056431) (lf 1062952873400959036) (lf 2056431) (lf 2056431)) (lf 1008913531397734458))))) (node (node (node (node (node (lf 548869) (lf 123156241842240) (lf 548869) (lf 548869)) (node (lf 15906349197) (lf 14362001472) (lf 15906349197) (lf 15906349197)) (node (lf 68725718605853) (lf 122609103208522) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 7748569367438147846212) (lf 1958111) (lf 1958111))) (node (node (lf 11476787339) (lf 1008919572671741968) (lf 11476787339) (lf 11476787339)) (node (lf 32439015923739) (lf 1008919573745631310) (lf 32439015923739) (lf 32439015923739)) (node (lf 134156258156740) (lf 846753699786440716) (lf 134156258156740) (lf 134156258156740)) (lf 3162419)) (node (node (lf 12147957909) (lf 98966515859484) (lf 12147957909) (lf 12147957909)) (node (lf 12027736546106338197510) (lf 122606955348006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896947) (lf 1062930883168501780) (lf 7986896947) (lf 7986896947)) (lf 3293529)) (node (node (lf 846764701413228684) (lf 1117010363385823278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1728595) (lf 114362027737144) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 1098981670956531768) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3539327))) (node (node (node (lf 1335435) (lf 1117010366271782998) (lf 1335435) (lf 1335435)) (node (lf 100617462112403) (lf 136347495825472) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827023) (lf 122609505992784) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1098987168515031110) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771370446980) (lf 9150287705672744402968) (lf 85771370446980) (lf 85771370446980)) (node (lf 1423205656265465914) (lf 14966030399) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1621361844068098150) (lf 7231970430594467725324) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3277117)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614661) (lf 122609640030246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1675405039932162148) (lf 891820483057057830) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3514795)) (node (node (lf 1269903) (lf 117659824472128) (lf 1269903) (lf 1269903)) (node (lf 16443285653) (lf 105015977639996) (lf 16443285653) (lf 16443285653)) (node (lf 16980598971) (lf 936859778536783928) (lf 16980598971) (lf 16980598971)) (lf 963859940656201752))) (node (node (node (lf 13221601413) (lf 10200743952) (lf 13221601413) (lf 13221601413)) (node (lf 103366241173652) (lf 1117012567778066522) (lf 103366241173652) (lf 103366241173652)) (node (lf 942183) (lf 12818546776) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 6980075608) (lf 3440913) (lf 3440913))) (node (node (lf 1812111379) (lf 819738702581776408) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 122604942491660) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 765693307493105684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)) (node (node (lf 3959644179) (lf 117658213859356) (lf 3959644179) (lf 3959644179)) (node (lf 1053962173398212802) (lf 882798991828877354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9298276040563618513076) (lf 93465468141610) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3260781)) (node (node (lf 4362346513) (lf 1008926175378800730) (lf 4362346513) (lf 4362346513)) (node (lf 1108007568553951430) (lf 107758515585092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 129749620555832) (lf 68726792364093) (lf 68726792364093)) (lf 89620667564060))) (node (node (node (lf 1253509) (lf 138550545711120) (lf 1253509) (lf 1253509)) (node (lf 104465887019158) (lf 14630649946) (lf 104465887019158) (lf 104465887019158)) (node (lf 1990819) (lf 129757338239068) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 10182728842672787832836) (lf 119856968712216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1728707) (lf 1004413777510744084) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 846758100785922068) (lf 7584210991) (lf 7584210991)) (lf 3211601)) (node (node (lf 33537319477261) (lf 12080119854) (lf 33537319477261) (lf 33537319477261)) (node (lf 131405532717199) (lf 882803389875388466) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 936846584934170674) (lf 16577650871) (lf 16577650871)) (lf 3424633)) (node (node (lf 1400875) (lf 12482773050) (lf 1400875) (lf 1400875)) (node (lf 67626206978131) (lf 936857580520210502) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007727) (lf 7748569363040101335100) (lf 1007727) (lf 1007727)) (lf 138551552802940)))) (node (node (node (node (lf 155659) (lf 138551888470140) (lf 155659) (lf 155659)) (node (lf 61026049810447) (lf 16643981376) (lf 61026049810447) (lf 61026049810447)) (node (lf 12839492374438441861148) (lf 122609103339594) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 8707800059272789360708) (lf 8658067577) (lf 8658067577))) (node (node (lf 13624500363) (lf 1135024762163740688) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 981902374027870294) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 9002812825677532119052) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 6641530511650192507012) (lf 85769423536156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 127007486189767) (lf 14965735462) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443662547) (lf 936846584397053990) (lf 16443662547) (lf 16443662547)) (lf 3490139)) (node (node (lf 270351) (lf 1135043453861691438) (lf 270351) (lf 270351)) (node (lf 12470512451469747699730) (lf 6376063032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712122612) (lf 945863679390810168) (lf 16712122612) (lf 16712122612)) (lf 102265520603152))) (node (node (node (lf 7158066364012550996100) (lf 1117012567442522202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602810945683) (lf 14362935382) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332555800609) (lf 115461539430482) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195139) (lf 945870277131780176) (lf 3195139) (lf 3195139))) (node (node (lf 3154239499) (lf 963853888912736280) (lf 3154239499) (lf 3154239499)) (node (lf 103916399665309) (lf 765688908842614796) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315742795) (lf 936825694213242892) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 48929945346069) (lf 10469507100) (lf 48929945346069) (lf 48929945346069)) (node (lf 114362699792580) (lf 14966030374) (lf 114362699792580) (lf 114362699792580)) (node (lf 136905641320629) (lf 1098987168514752550) (lf 136905641320629) (lf 136905641320629)) (lf 3228003)) (node (node (lf 1564823) (lf 1638580) (lf 1564823) (lf 1564823)) (node (lf 134154513055892) (lf 1098981670956818492) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846250171) (lf 1062960569982206008) (lf 16846250171) (lf 16846250171)) (lf 89620399128600))) (node (node (node (lf 4764852231) (lf 837755296490422288) (lf 4764852231) (lf 4764852231)) (node (lf 134153036538004) (lf 117661569302606) (lf 134153036538004) (lf 134153036538004)) (node (lf 1892581) (lf 12818645080) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 134148204068952) (lf 3178773) (lf 3178773))) (node (node (lf 5570256915) (lf 10201071640) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 1098955282677751820) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 882786895388934164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663)) (node (node (lf 14698127515) (lf 136349911810076) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478159274122) (lf 936842187357421610) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896983) (lf 93465468403754) (lf 7986896983) (lf 7986896983)) (lf 3441009)) (node (node (lf 15100813469) (lf 102266795671606) (lf 15100813469) (lf 15100813469)) (node (lf 9076798001593970114710) (lf 122608700588100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 134148203970616) (lf 139105067245805) (lf 139105067245805)) (lf 102266662314042))) (node (node (node (lf 109961364422788) (lf 524304) (lf 109961364422788) (lf 109961364422788)) (node (lf 35737953558553) (lf 136354475212896) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 129757338239080) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1243008891927830532) (lf 138548666662936) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1459221259480481796) (lf 105013293285396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856946281) (lf 882786896731209748) (lf 62129856946281) (lf 62129856946281)) (lf 3162451)) (node (node (lf 51131384569869) (lf 123151745286190) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092566125265038) (lf 122607492628530) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393785) (lf 1098976173398622258) (lf 66528440393785) (lf 66528440393785)) (lf 3219847)) (node (node (lf 1342130966160039946) (lf 13423296570) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 50033349713947) (lf 122608834805830) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 8707800054874742849596) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1116999922186387510)))) (node (node (node (node (lf 1204357) (lf 1335408) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1008919572671742016) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1062957271447568452) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944059559941) (lf 702645107840745496) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150620029082) (lf 9150593986731289870426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 909804095509299212) (lf 16577781959) (lf 16577781959)) (lf 3211577)) (node (node (lf 3691175955) (lf 98966516006940) (lf 3691175955) (lf 3691175955)) (node (lf 127008023109831) (lf 107758515421222) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 114354578456614) (lf 16846315731) (lf 16846315731)) (lf 3293533)) (node (node (lf 778255) (lf 1008906384169500726) (lf 778255) (lf 778255)) (node (lf 16309215443) (lf 129749620613176) (lf 16309215443) (lf 16309215443)) (node (lf 8389615731) (lf 1062957271447273528) (lf 8389615731) (lf 8389615731)) (lf 138551552344080))) (node (node (node (lf 4630618117) (lf 1117015865977405536) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 16644636792) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 140752589668560) (lf 122609640112210) (lf 140752589668560) (lf 140752589668560)) (node (lf 3285391) (lf 1062963868517204048) (lf 3285391) (lf 3285391))) (node (node (lf 113259295359110) (lf 819754098428919832) (lf 113259295359110) (lf 113259295359110)) (node (lf 139100906021021) (lf 891789698409218060) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 9002947933666353479692) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 1116978477548437532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12175256455500754599946) (lf 129749620613158) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980582645) (lf 6980042790) (lf 16980582645) (lf 16980582645)) (lf 3178857)) (node (node (lf 1318945) (lf 13825900622) (lf 1318945) (lf 1318945)) (node (lf 48934106587159) (lf 1004413780731969604) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732019293) (lf 114355383959608) (lf 68727732019293) (lf 68727732019293)) (lf 837759151358033948))) (node (node (node (lf 1171591) (lf 1116978477548142608) (lf 1171591) (lf 1171591)) (node (lf 31339772698647) (lf 136353267253326) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876131) (lf 129749620613208) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 12013707411) (lf 1116976278525181976) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 1004400583371014164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441399517284) (lf 81370034929684) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260747)) (node (node (lf 14698111115) (lf 8265069172313467502620) (lf 14698111115) (lf 14698111115)) (node (lf 43435743043599) (lf 93464864456746) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130803) (lf 97862440910898) (lf 16712130803) (lf 16712130803)) (lf 3539313)) (node (node (lf 1466531) (lf 1008906378532094006) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 1062957277017636932) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527037) (lf 7305793462074738245692) (lf 139104664527037) (lf 139104664527037)) (lf 1474627))) (node (node (node (lf 2885787659) (lf 136352864600080) (lf 2885787659) (lf 2885787659)) (node (lf 1405189058732695606) (lf 138555109113976) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7315693637) (lf 1099008059235991647) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 99516339626131) (lf 8043744270026546003992) (lf 99516339626131) (lf 99516339626131)) (node (lf 13490495621) (lf 122605479362580) (lf 13490495621) (lf 13490495621)) (node (lf 13577380161132323242088) (lf 9002920916466635718676) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293523)) (node (node (lf 103914386186381) (lf 14362001454) (lf 103914386186381) (lf 103914386186381)) (node (lf 53331750412305) (lf 1098983324385181746) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077785) (lf 882808885621522488) (lf 66528306077785) (lf 66528306077785)) (lf 3441021)) (node (node (lf 1053944578863022218) (lf 138550948364346) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410684874907) (lf 1098987168514957382) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 1062952873400926268) (lf 2105567) (lf 2105567)) (lf 963872585778118714)))) (node (node (node (node (lf 1204359) (lf 1008919579315667022) (lf 1204359) (lf 1204359)) (node (lf 1378164162030911539) (lf 1117010363385823296) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 778319) (lf 114355585384528) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 945864779573641286) (lf 8657969217) (lf 8657969217))) (node (node (lf 1206980094170578948) (lf 900805697581842456) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311931) (lf 1135043453861691504) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860044900) (lf 76971988418572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440955)) (node (node (lf 14429659287) (lf 1008905283047260188) (lf 14429659287) (lf 14429659287)) (node (lf 7896134315035445444742) (lf 122609103093798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007157) (lf 129749620293670) (lf 2007157) (lf 2007157)) (lf 3408225)) (node (node (lf 1319055) (lf 102266661503034) (lf 1319055) (lf 1319055)) (node (lf 8929206034056095482002) (lf 882810542942093372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 108857557303352) (lf 8255135803) (lf 8255135803)) (lf 837759151089598488))) (node (node (node (lf 1155205) (lf 702645106632753168) (lf 1155205) (lf 1155205)) (node (lf 103915996995733) (lf 1117005970708299854) (lf 103915996995733) (lf 103915996995733)) (node (lf 843877) (lf 1062972121699680338) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1098992666073170000) (lf 3244301) (lf 3244301))) (node (node (lf 1225023081257508878) (lf 1008905282778824728) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16980091037) (lf 76971720040460) (lf 16980091037) (lf 16980091037)) (node (lf 16040943787) (lf 1098955282677825548) (lf 16040943787) (lf 16040943787)) (lf 3260741)) (node (node (lf 87971199107220) (lf 1008916278163537948) (lf 87971199107220) (lf 87971199107220)) (node (lf 129207314800843) (lf 134155384815654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114357) (lf 9002812842170206535722) (lf 16712114357) (lf 16712114357)) (lf 3342697)) (node (node (lf 6509830173) (lf 1474672) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215151126) (lf 945863686705791044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889558077) (lf 115454627168312) (lf 70926889558077) (lf 70926889558077)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 12080119824) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 14362214486) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 134155384815704) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 14161436819) (lf 1008916277895102488) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 1004410478975811604) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 7305757411287486660628) (lf 138554371817700) (lf 138554371817700)) (lf 3457359)) (node (node (lf 15944730714125) (lf 8265123215508996046876) (lf 15944730714125) (lf 15944730714125)) (node (lf 131405666967755) (lf 1062972119015325738) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880279) (lf 9002893911361545863218) (lf 16577880279) (lf 16577880279)) (lf 3277173)) (node (node (lf 19596607492) (lf 136351656640566) (lf 19596607492) (lf 19596607492)) (node (lf 12691900407449987498008) (lf 1098986069003329604) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153060609606910140) (lf 882808887232200764) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 123157383241824))) (node (node (node (lf 9597722763) (lf 15033171984) (lf 9597722763) (lf 9597722763)) (node (lf 33539064487979) (lf 8265123242996786741326) (lf 33539064487979) (lf 33539064487979)) (node (lf 827461) (lf 7674512144379207122956) (lf 827461) (lf 827461)) (lf 3359023)) (node (node (lf 99516339658901) (lf 9298122867041077215256) (lf 99516339658901) (lf 99516339658901)) (node (lf 56630687948871) (lf 1062972117538930708) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986913395) (lf 81370840498196) (lf 7986913395) (lf 7986913395)) (lf 3178841)) (node (node (lf 103914386137229) (lf 16643981358) (lf 103914386137229) (lf 103914386137229)) (node (lf 123709085573321) (lf 107758515421240) (lf 123709085573321) (lf 123709085573321)) (node (lf 66527500640313) (lf 103359999082552) (lf 66527500640313) (lf 66527500640313)) (lf 3383707)) (node (node (lf 12684976269) (lf 9298276008120105762874) (lf 12684976269) (lf 12684976269)) (node (lf 1126021967331803290) (lf 1004418179181199434) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056415) (lf 1098981670956892220) (lf 2056415) (lf 2056415)) (lf 102265521045562))))))
set_option maxRecDepth 524288 in
private def p21621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9c17083ae9dfb052c05181809df710942b18313079910ee21081d10c4a10ea14bc2cd052d3be60e8843a9def12c403b844d03de1cd433ec6a90cf927d6507894f053a27d277ac0ab04290a6616682989de70b342d382989de305340c349ab88e212924cdc07703e123061ea83d3149522de45b88c1132609d44cd48c184de09cc4d548b7918222dc13888b89ddf17ec2f885909ddb047c1e542ef806e0bba775c07d03e13ace23b84b105b201dc01b8eb28d831c6c3604e8f819600e474b8e8f01d5194e38d86529dd312042eb85469dcf1b0c32ac6a90ca93b9627382cb0156084a771c61505a53b8620c861d06f610ca76fc2d905df11dc1774ed188ea3b4276ec479096201dc75381ef1db739fc3344ed985c6109c21283248d0f1db43434ed788fa11e470d4ed581be0e7a130c2c904c119e61628678846300bc735823104d53b4e04283489d63053c0a5834890f30dec1ba88789d5f1aac33fc77f0cfd196e3ba865a9d57187420c84e506b63a0e27d8e830db93a962d185a108d139ce042834a9b9316942ef4d57810a0d3268cc5a907360ff23a2c2bf0bc11ce635987258e4e1c9233cc1cb05ad19d6210843a8c77012417d46378a6e17720c5c51b01be08e20c4c1890336062a31ac44d1d62135a0efc47303bd18c6249805506110f0e1e18dc48b2700fc053458f8b2617cc2c7462d8c6218d439c87450946111426943c59d7a19b21e1ceab1b92115c22a8453089e2e3431b801d004a01c473984470892140c2828dbf1aae18ec6c88ea51b52023c0428d45193a00d475786690c5a19d433c81f104fa346411e825103ca01546cf832906460f141e1826c9d4b18dc31d8d910906371c17a8ea49d731b1435c463b85d23aac31d84869ce739cc6e3863b88d6120c6c882eb0d8218ec3388eb903b90bae16c82ea9da3170c26b4ecd88aa113c19583209ce7132431b8eab08d6121c73982dd095e3a9419683291b6a367c27a848d09a61134758c7410eda1caa752c4af1d4939ce6d48d190c6e021464e8035011e351425884c91d56121c038802508d6115c229848f03ba19a431686750cf21cac0f8844d04fa003416f81e51b7e094411e83a304961f5a31bceab1b9211ac22b84551ce63ac46c884830086371c0178ecd19aa00e476886371d5d3b4628185051b7e037c6ab4ecf8b8214a2766ceab1b9239cc22b84551d623644021802f01ae355c282846b0906371c31b81da9d4f00d40f046378cde18dc3af8ea70a513b2e25784d29d6300f47584ec985e61b0431d86711d8f00f40f042f385b20bca762c4b109a53aa60e6813e9ce73aa401a8c9d1d72371c73982011afd3ae6241803d1b2139ce75c8d451d52016c6cf848d1a32012c00f84b100063aac6e4846b08ae114c0ed86690c5a19d433c868703ca07c4739825104fa08f46ab4eb99d5211ac01e8d910906371c75c81da9d533aa47574ec385de3b0626b8ebf8d7a3af63b287449d53007c025805b1b3e3aa46c884831b8e19a4316872b0cf219d468c848d05b6004c7558dc908d6115c22a845308a22e340f282511d7a3514258844d0a0a355c11e823904fa07c403b807d193a36a4053834d1cba0ae42d882989d5319c431d86c105b63aa275ec05b1b3e19c431d86c105b611ac75c8dc709060bbc6c84eb988a2115c02d8d9f091a3464334862d0cea012c0fb81e504a219bc31b875f1d56372423584c9090e3ae475d81f91afd3aee2e185289d73007c6e4845708a6140c2828dbf1aae0a3c11c83a3049d3aae2428d91007a11ac75581dc9d6f19c40ee4eab8ce218ec36084851b2200f47554eb58c6e1d7c2944eb188d63ac40f04eb383e219e431686b905e53ac616c846b0ce218ec36082f29d5f11ac0f04ead8ace04a41354e9d81023a72755c2d91d5311ac17946d18da21db435c4ea78b82370a752c4831b8e3714235844f00e20b747528db509ea3a9c2698e7106713a9e014801d06a20d4c1908d9e9d4b01c47528cd50906371c25782dd090a372423583a31b8636fc2e083e51d1639c419d4ea58906371c2428dc900e200e474b86690c5a1b4425782dd06723a8e1a883809d4305ac04f4e9f8da21db43344e9d803a005403f806f1d3704f409d81b49d33032c0764e9788fa078274ac56702520f2a749c2df0a06032c1c84e9181da3a3e33786518e961942746c04705f513662d283fc887b108421e44d589b2110426a4e8b895e135a744c5af0529398e0028e8681a7035406981b48bc709c425245e18bc217c42f1468983ae090c7314007800e000c3444e878a0a08821b6c42706d91b3638d86cc9d0b17bc27d877d1d071dfc3a64e818eda1b42362c62d0d8939ce0028e729cff1db433c4e7d8b82135a73dc5c709ad1b4e36386d29cf3047c0da4d4b896212bc6a546f58c6e1bd273bc4a51ceb18c439c4521894a111c2904e7384fe1414111468d8c6e1a32363c6310d8d1a2625783388cef19dc3b786889ce31b443b687408db318ec36c468b8eda19d233dc68b0eca19ea737c48f094939b639186498ea61922093c123024e00ba735c125024200ba734c11b023200ba733c5a5029e0ff2732c0ab017d0b5616282d49cc7035c28882389cc306740d281869cbf23b453783d314c139760a5814f0699396e0cf81a7030d39662fc85f103e60a6272bca3306f621d2176c2d905d9) (q (ReplayFast.packedGroup 6 0xf5c72f4fa9872a0f1a7d3c40706753e96166814d03692a2e0a682989113222454e889306ee2a2a444c88906f60de4544488991220dd44444f79851a0b5434e86ac9ecb3de417942b7856e3d9278ec1cb1e393e8e4418a6f06f629ca7d0c1cf1de13e7e73680bc820b03d4082802e9f3b0e541e546a18d4205c27cdc04100dd3e661ac86df0e453e5e133856104753e5606b82349f2704a41e64f91872a3e3e2fd83fc9f1b0b9c17283fa9f1705340c2478780c2019c73487869f13007c0874f878cc21b8a36ec6dd017d3e162f885f51f070ffc7c0c1a706d91a8632e86a09eff069c1ff472d9cea1cb2332c35b06b21234332833a9efb0e5474a4f7b8c861b0a7bcc4a51cea1aea7bbc1cf08713d5e1668f569eeb01043c2802e9ee7195c35782d6876f1aa40a2859903320edc1f84f7186220daa7b7c11d027d1c8637d87209edb19743594f6b815a02f27b4c625086d3d1e7a382f29e6318947984f678292052c0174f65829a3bca7b1c5f304d93d860a480f903093d7e2f985fb0bbd3d7632187489eb707dc1044f598abe182a7abc5ab052e145628a860a9eab129436cce750cd5199636c86649ea700dc04f44c3898607da2d7c5af05313d4631286748f0302ac27387809e670a8c7994f4f815602f27a6c6250bbd3d0e1518f429cf3109473c45cd85aa17343afc75f0d5903f607e80f1005d3c6e0e58f1a9deb3bd427c4f4b86e610da7a4ce750e853cde30f8f369e8f19cc3614f459cd609b27a1c1bd08123d061bd8f1a9e33139478c4f3f81563cea79ec045014d3cee16a8f1f01793ce62738f379e463c5427c465f8cbe1dea79ac11d04d904e608a81389e67185416a4f31839e10f2797c14f07fd3cb6272835887e70514203859907e53cae23c8f299e223c9e1e284d69e4b073408081829e4706f4790c61f05a93c7e32586b29e3b188416a4f1b8c420b5439c84329e3302b41ac4f178ea213ea78ac6b50ead3bd676784349dc710cc767c7250ea91b7636e86448eff1dfc27d4ec38dea1afa75dc59907e13aae076800f013d39f67708e659cda02fa3c3c02f01ea04fa3c2c05700b206d23c1c1990e691e0605e84f90eff19343ab477d861a0f323bac0ad017d10c620484308ee7037c28d823a84630b3c118476f85b23b0a290c46f0a411db623a8ece8ed311f475d476588ea39f23a9c3751d551c9e1658ef48e370b14771470f80723a5a31bc6230c6d0b5e16282d684270b2c109433d85ba0cf235bc1c71cc910ce20c843286070b6c181430985b60c22131c2c904c50856165821486730b7419c421185960842169c2c505a50e3e16f838e860b0b6c182430785b60c1a185c2db06150e2e16f838a87270b7c1c9438d85be0e321f9c41b07e50d6620f83588cc31adc33046b58d6e1ad234ac6b70d29193635b864c83331c9c0cc465d8e4e1972370c7270dc11aa6393870e8c971c9c32546598e4e1962008c6a9002119ce35486728c871aa4321468f8d521a3a31cc71b0c711c5e38d87168e0f1c6c38346418e36190237bc71b0ded1d463a987508dbf1d4c36f46838ea61a0a286c7690a191bee3b486fa8ebf1dd43b9470b8eea1c2a34ec7750d391cc63bf87308c7b1dfc31e47098efe1c2236ec77f0db91a6e3bf869a8e971d2c3af47158e961c52382c74b0e091a9e3a586a68d331d2c34c47138eca1c4a374c7650dd11b563b286d48d4b1d94352463f8eca18fa380c76f0e011b9e3b786e68d2f1dbc34b472b8eda1caa315c76d0c551bbe3b686ee8bdf1e0c2f747598f0e17ba39ac7850bdd1cce3c085ee8e631df42f7450d8eb21432226c73108991cbe397844c8e5b1cb4226472b8e561132333c73508991996399844c833319940cc46618cce066231ec6610331004631e80108c7318e400846338c660042317c62f002118ae31580109e2711d40f0428b858e0a2a146c2c705190fc620d83f0877f10741df43c1883a0f021adc41f06b50cde16e833686770b7419d433585ba0cd21c8c2df072110c620c84309e0f108c7834f03859a3c0a26cc42309b13be62108ef89ddb10947764ee183923b8233cc6210cf13bae25a8eea9d630b947584ed385ca3b4a76ac51b1da9355e1728d569e2311e47534f0f839e19d2766c05b1d9939ce1728e728c630b6c318463b85c218ea746c2e11d1934662118d189d130b347444371884e0dc217dc2e105f50fe621183f8869f0b941a7434985ca0d221a3c2e5068d0dae213836a86d3109c1b4436f884e0dba134c2cf04d109b6167826c852b0b3414a4293859a0a4a11ac1d7046908e60eb8238873f0b9c1cf432385c60c8a1e7c425079d0f3621283cc879710941e54267859e099a135c2cf04d508f60eb823c846f075c11b423b83ae08ea0fbc1d503ed0c96171832486430b8c190431d85c60c7218fc2e3063d0d2e172834a869b0b941a643c7884a0f1a1e4c42507911006211840087fb108c1fe43fb88460fea1ffc42307fd39761728e5c8873108421c4437884210da74ac4251d29062e0eb818a9d5b0b3c7564f0d826e1c8432bc7690cad198e33181989e1700ec17946918ed21a42784c52705e61b043b04f0782ae1362782c1d70b4e168411e4e5982aa396232fc6b70cbd3c0e2d38294886b106421a4f01859e047413347678ed21d9a773c5f30bf61762178c2d9007603ac77382f09dff) (ReplayFast.packedGroup 6 0x23dc47c8c63080a100c45188ff2132150c45e50998bfe17dc21285dd057a22f284bc421084e0e0a4e2c1b1034604fc6318425084604044e29097080a01b4520509780da24ea4e2c107084210944e243db87b61c0435d50958c3e13940e383791d9f3c5c16b463f9d9e13ea319c09b0c7e18ca78bcf170d61424e06c839ea1230f544e2508f85ce3b52846c423084e422e25d8346a113016c18f50878c4a3c3a842c5b102b20a62464c2a3054223222e6c6150b321732446c387075921164468844a01f11bc80746f78ca61bdc07583d5071d420e2248390a10311e40ee4eb78c823ada80ac079095e405283fc38f00160c2283ec57707b141ee0b48e98a0f305a4748ce9103c141de25d834aa0eb13141a646d988da40ec36c81dc9d473a8c19c40cf80f2026a03ac2df019e01d43155073895e134e27a84d2a0e30a3c11d506f8b82102a19cc079095e0ce2836c48d094941ae32a80ea9db712c40ee8edb13353ec62b38fb0a0d31144227835d0642419e00e834a9ffb016c19246a583c20aa4352866c843f087c22181db0d1b19a473f868720cd087e10f8ffd0d1a19bc0ec4ec39d860bca833c21f043a112400781f0a0cb11fc763506388fa14140f0822120c31a1c334505f81a2142c1c8476b8d6a1daa82cc74b0e8d274e30d85850ed61ad416b49cd859a0b3c4e689d30546249282ac92713aa0a744e74c41842e415423f847d1ff62f741208243173e2b6c01c8c411f9a19c4329905901d9415628c9054a0bb0ae41275019807e4062620c0c31881416e20e838ea0ab41545598adb20b608045cf505b807240245df81e10ce2194c74c905982da2f2a82bc4b109ae0a847755055859a0b3c34490291f2a13f411f85191566076c337874b173e2f74102876917ad414e2bc8526a0a3005c00f806ea09f005c01280a6a09b1b0c825c67303bd40e675e9038a09312c43b2504780f20f9419d504582d63fe2821d03f0d9d0f161e284d2a0831cfc81fc67303b540f62698fd39fa61d2281dc48d09ea128a81cc33b013e101c7454b099d1612bc5845037891a128a7a4c46d091a13d42518f4909a51b4e3698338a06b171c598503384fe2d12620c0cb059a0b3c804823d0a22310280dc07700f22d1480d8bb2a0631b1435c82f2a05f116426f502d849e40a4124502b9cea1282814c2cd059e035c11e4e73897639ca813c56b116e2df2812c45f0a8d408e01b82f31ef63fe27fdc2cd059e2f747fd8b64a04301dc04d501f9cea128a80ec66903bd406e1668fa7898a023c0fb472d8e5a12927aacb9914ba3eac4724c71896a0ce2627c8ed16772cec4ef4b998766397c1e883d511d12e5622c834a971b0f944a44b3b84de09cc5074b1588de2c52596c309071e2ca637a86ca964311cc7aa81de911b0f541eb888a908b223442683d3112118be363862e9087210c1388844962b14148074ad18c7219c2555caab15a2316c2bc8c4e95a315fc2bd8c7095572e345ca85771731163625d8d56840f081c5688ff5162a0e9c2fc81a1155610f45908b2d0b1a06bc302810707462ca41e5842b14ba23a41ea85891cbd2cc623c81e1078a3a2a584c0791f4e027a555cb3108e62aac337874b1fea2c541038ad1074e2cec5948b09201d2aae80d8aab006a077c598501b840e2b447fa8b150b1a01241968107021640660379017803a029a80ac6690ce219b474086411d7a0ce404d837909a53db67b68170a02711fc764501180f2402e3388641013d3fce2398518964b12341814b1b80b60c8a103cb2d16362cec3878b1b16762c2480580390ce219bc329874b040d2c6e01c8b1b162a11fc75b847f00723fca58dc1af0bf20684302848507422ca433a8b250796010c17d8329065a2c6c59083b5166b10ac52e42078eda2cd410380eca01f15dc293500d9fca076a800c66f0e96148a588c0ed0ca219bc7e6420782d605b4588820715552c2628290011611402e06580c9164a2c24804c2cd059e037e06f851b0479401e25d84dea00b010c17d50038402093a800c2cd059e13f4281823d01be2c927ffcebd09a13ff6001800503e219ec1114a278b66137a4ecca2704e627627fdc511046d268e14e89a29ff301dc04f4ff78962266a7f5c63f0cd92c3601e8f4703bd245648b8915053e248a2c6cfeb1fea2c542c68b0d13813f7e01c8fde961b2c340d781a1165204fc2bd83a7167516360d785f90342181409f83a70b193fd623f85189fe71b041794ff1807a0bb27f7c50b01a20e3a7f6c13301d53fae1678b0d116e3fa62fc86050b213f9e2fc86050b193f962938fe38e9619ba7f0c09f0b6605741604fdf81d63f76328866f03c13f6e28285269fb311f42828fd78a4e3f563b18fd38ce607827e8c4e709f13ede1ea8fb69f9f0b1c2cd87309e77187c0e38f3a8a3300f476445158a3214527e6c03903b13f2e2428e8c9f9319d42f983cc9f8f067c1b64f99839202b47cc84349f8b05642d883fc9f87189c2c64fc18c4e3c3a7dfcf1f05ad3ef60a1859b05153eee309840308653ee631386749ed707241bb8f6a9f6f04542a583be8d3f1a4434f4fb5842e147c1264fb39cd600bc113826a84c709cc089854d04c5290e5218dd10af63952521c5770afe375246fc8df1182290a7d8c129079d23764708a4507ae2372470c3d107a623827d7c54b0b093eb60a481809f57))) (q (ReplayFast.packedGroup 6 0x30847e99049074e30b24d5c011098a2b542628007006a11cc211842720d60d241a38b51003a12ac22c82df1db22d2c2468afb0cd219c439586c10a060bcc5b083a716912566846801091e7035c087482f86a607fa199c47105e5004604981a3035600441998af7030620ba470c48f15a520be58280070bee10843018af30b1215dc470842f929e1014537442d928210145254333802226ac199842d085e0e8c2fb86030b1220bc210842511c2397c5378101080a253a470c42314d120be2118c3307ca29a2217c011000e10bc2bc8577172110be62f857f173910b60038c17085e10b42bb8c06885f17dc3018588885b301c1d18bff085a10bc396c421084a108c5238a4b148a23842028101128110be212832717ca0ed4530442d980e10845fd842b14dd0fae2478b1e87d33e1c1ac43bb8892111483f43b9891e2c621abce770eb90cce4d58011000e17dc301858911e62edc5f08bc90aee2c641998b19036210943018423105e0ea476a8b6904d627841298b808667123c2bb846f05ba0f945e18b2d066613f439643558842109420b8423084e28fc5258a47148a0d5c1aa842f085a0fac1f483bb07721e0a479cb4d000d0cce2108425084e0ccc5448a7d080a0f4c4ac810111e52cb6212842321252c2606b823a95b311c4212842301b20e7c27e8526935700440038c6b08de122456c8b09179e0bcc35d8e75189615dc4d54b09800e31ac2fb8603074630dc2c48c4b0aee2c241da875f17dd2c262128a6095b312240008005006e2f3c1d1875f186e312c5f78503076a2cb2244c48f165d00460498007034606ac0088af715ce060c03c848915fe2c241d08adf08e200dc17986c30c86027c0b7820315b12c2657b8093034606ac0c1842315da0f941018ad902de252257dc4731d4d19f61f2905e891301e4003846d095e122457683a115be00dc17986b90d861af4740864320711226257800707ca411c36d86d71d0219f437a874120be2b5c2448ad508da3a2c2e381f915b11226003846d1fee3a2c13e85b30b8e2b6412082c08023001c1d383a515f62c2403b8b5d189630dc6058bcf05be12d4238803705e61ae43618e7f0dde2cd45a08b6f01a2142c1c780110e560ed402584891db22fba5aec007074e0e9457d8b0916ba2d345db4b5d896a2d345e183e5208e1b6c36b867d0dea417c5b48b3516812d36238803715372a6c1794b418a22035c121823a966b09f44cd4b098bfe06ac5a48b4d16a22d64238803707ca0bcc35c86c30d761af474086ef0c8639d475e904720be2c242228b4116be144406b824304760a64774856b13552bee1d283a70bee10842128603084607f459a8b5d17922f0c5db8afb179d2d7616c82ef1536001a59ac5f70842109430184231826319c62c8c3f15f70f9452d8a6507a216445344acb82de027a54dc0352099001e0038ff517a927167fc8f7b1dbd23d601f806e9147108c2138ed2800f001c1d08c3b18a21d7c5f983b518c612142108425213e2cd461341ff80aa124c1834007800e04ac2fb8421084a180c628858903fd0bb6027862a83ff23d47d58a5c800f271460782ed095e001c5ea8c63114630ec1f28a9b03fe31d42818391001e001419d8a998da23b7a0ffc8a31876318c4e28c0f07ca001c5ea82ed1536417c5b881ff15f6090c54c4a9b895e1bcc37a86d50d7e0cec0018ede953307fc57d800717aa318c4518c3b138a303c1f282ed08ee12bc01e8edf0d721af474086ef1d7a0cec82f807d16e22d7428880d704760a3c73d8bac83ff001c5ea8c63114630ec4e28c0f07ca0bb4257803b01963b7c35c86c31d021954823833b01ce2b2c03e816d16ba07fc5d648a385da001c5ea842508460b9c76a8b7111462bec01d80c918de3b7a451cc6305da001c5ea8477138a303c25783a518ea170476082ea800f001c61d90a318ea0bb426489c5181e228c2ff85f70842180c2118c510b12318c2ec83e50b822a6c1e88a988edb12bc1f28334800f0bb48518c7508ea0b844e28c0f095e0b74451842508463b541d18b7115f614140648c630eda1d7c3ad876117e63a04395865305fe001c075475f884a109c85042ed85da1d7c5654ec988560d4c5294651937a246420289ba85db3b248518bd5006e318c212842305da30ec1738ed5074a2dc457d80c90ca10bb68518bd5006e27146078c630362180c1f290a505da1ae4377905f16e2429e1368688a14b0e1c1d550a39146109421383a1187631441da8bf32143016c194831e9d933b24631509f865a4012764cc75138a303c03c90a11d922bec0b5809f0c8219c43874ec998ea427c76483a8a14300cc01b8afb17aa427e4e28c0f11460e8c61d83e50bee1084301842318a21624532842307a229a2764c3a317aa00dc23d8ec8938b271461d906b884a108c2138349068e009422f839e98df41ac36149c58846109c4e28ed3159513162118427069f023c262834e938b4234637909f17aa228c62883b517e60ca44e2509f85be0bbc84ec6c3213719cc7884fdd8a2208ea328c16b01ce194435f82ec91e7108421388f291eb17dc21086031fb923ce47983d111e93f76628858917311d7e1028c6e8b931d7c2e440e59fba039284cc4250846423a4e2c4250846109c18e831f08b200741a748ff88f2146247cc5430bb923de0858184914710842128423138a) (q (ReplayFast.packedGroup 6 0x2882463c8c704e223524ecc9e513b131d60e581bf038a2272514c1251f6527ae25f81f6926b2b5446e44ed889e13b246fca29126a0a844f548dd91ba237a118c12504612fee5ff8bfa98df123c6964c6391a606e449944ed88a213b262fc08100fe06d20a5c1cd01fe061403380610292052c01781d7048d316617382e1075131462bc8e4a987f04441354c3b828a0662619c40313751fa62038a088f431e8413987e8985b3ff41974c2780420c8260ec53f1f85305e022810e9827089414b4c0f83ae09a2350cae30542050c3504c07861a0e5a53ec4eb14f92ab61cd8aac97ff0b9c17183c697f7049c1e64397872e0f1a5f9c3971d292f9605b81b48cbf06fc42841718b3205142e5865f02e12f8606583ba8b1317d4300858897b708f41254bd583360ff24f2c27504de2792569c11315a52f262a583c09787187421a4bbd891a2c825dbc2f5175b15142434b9d8b8e170c6e74b998b6a1cc25c8c49306152e06094826c96e73ffc336471b833a0f32148c0dd05211c2e0de82a30e351ab638586ac96e300d475b902096d300d475b809c96c33a7c19d4a95953a24141e98a9496bf236c5008275146d2d76120907096a3010c0374291852208ea5a5c39507512d2630c81c507ae10d259fc3d502712cae00a8b2a96730dfc21e4b359e1a10d2597c0d704712cb6069810e814315e4728409d8142000c04e4b2b803a01ba593c05b06412c8e0a480e084631194118476f88ee1dba58fc46f20a52c7601a86d8963301dc5654b1586ee3e62587c61f1e712c360e38f3e92b307244ac4b0b88e23c2a583c03320f52c1601b82f295ff11b481d4af388ee3a2a576c46d20e52bae0e38f4e95cf07247a04125824a09b2571c2a11f792b7e0de8f3285df0b641774ad98846399a0f7c077096207ba56bc47b05e52b562b38f9295a715341304aad829e0ff2554c1a5033a060a02ec05d03692a8606483ba8a2b145411d47a9838604da3d3c7a70f5211a241fc1bd038e070c41f48358e261bca413c82707a620d254dc9890156224253ec4e908d12566055837b1f3e3b821adc0ad06f213941ad49438bea17f42ec49038c46162247ec53f0b1d23060df8170914709c413789028e5b1ca435a86788cab1094211840514b5180e2128946899f425c60e44c58a1e0e7a216c5110a8d0eee01c8e9085e30bc4595435587ca420c82342f191fa10b41788b1906aa109426783a3164e0ed451742f1885a23f40d885f70c0611c401e82f1099e0eec59383a5165e162453e872c87770b6c1da82f30d721b1437783bb0e56140c2858b3f12b22c2a178c42d084a28bc47e847101c60ba42168421084a108c1da8b2705ce3b5458583b101920bc41e988c10a7e26d2216c423085a10941738ed5161623f42628b1908e200f417986bf0e96228c2678b15167e143c1cf80c903621954178847107aa3d9232acb2f05e61b0c32186550d721b14184800900163a84556904f02ba03b2451c3a5167e29f456c442d898a2c6423888fd03622c9c1da842d0de21bd436386bf0612122600082f2885b2c9c47e84c5076a2c64238842d163e06c417586b90d8a3a0418483bb00121222262cb2f085a2c7c54d88fc885b228c5568011165e1314583842d163211c401d82f311461b0c5568643208910b60718b2f0842068c0d588a3155a060c0b5842d065a2c8a216c42b12950d5607185f7084210940d181ab0c06108c5978355163e228c556818302d624ec49f893d07a2100c21689430a6e16221aac8fd1542038c21281a303562cbc1aa8b3f15520e845568183164e05ac1da893a86ab17dc301851f0aee16241aa4aa991462c7c2128423165e2a6c1d08b27076a0f945204a9b8842109c1968ec9164529f659f857716551b36366867091fb23f458e49ab807241e247ec75f1fe62c62244c33b07ca2cba1f5c03903c10ee60658fec81d700e407541b1891e23f45938b0f0362133c0088aad087e111c28c83b911460fac1d38b3f13561d6c3b186ef0ce60784002839107ca122247ec1b1099e123c5878b2b0afe10fc22383a507462cfc1dc803d1e1106c60d881a301c604fc2478b2b161e04cc30185f70b2215fc2108425173223f24d5c43f088e414a4acc1b10c06429a45ec8bd212222fa45ec3d107ae22f2470c4831d19133e0088aa9099e081457f44cf80222aa426788a315cd133e4d5800708e6133c84b8aea899f29f44708b0512b20b743978ebd09ea133c2e08af69357001c23989ab090a2c3456f4a7d895e12c457384c515a926ae00389ab15da0e847f98ade9357004455480071fe62b7c0238af711462b9c1f28421084a108c17d8a5b14ca2bcc21583b515d60c9c5714959884a108c281850515da423c56b44d389623d22255c5030a4d0046008800708e600d44ac89ab09a62bfc53e84ab187e0e8c54d8bda94fb123c59c44ab8846109c2398ad314fa12ac1a34a89804a043a53ec2df1cfe1cac4cd850b0a0609f45b98b4118f1134e4d5801112b2001c2698a7d098a024c1048aed05be2384258847315a61cac544850b15ad2b4e01a901c95130b7c47084b108e6108c2138e7f0e563fdc27e850304fa2c14120823b004a0d22525c473149529f6835801093c3427417944d39356425c00384b1006a11cc57d86710cda1b0475e82f309a627845de4a4b9fa6134a4f0c03508e6) (ReplayFast.packedGroup 6 0x30e41d182f515f22eae0b5893896b731b4630815d006a106c20c85c108221c643398f128e8f1bac2418c6d08d60e4c5d5815d18c2106c20c85c108221c543a381fb09ae12c45ad4bab8dd6011c2418c6d0726107c20d80a700e2021460684af067a3a043a08ed104022eaa83bc57b0a2d41d620e841920f91bae7fa8bd308173fd41c98bcd0836107420c86eb17b22f1c2bb83d90e061c4c20585c520e7080c5d046eb883e106427a837d0dd61c5462e4fbd9f7a107c20c84f506f940ee20f841b20753ef67de82eaa03b00fc80e50718a06106c20e838a906b106c20e850318ba20d41c54c5d883610648374b9b8ce61c3a581c085005d1bb6281841b083a3c4433486ef07150f7e37786fe872731cc5cd8ff517be0e4c581841d08321bb41948c5d17ee04cc2bf8b2507be414e38286ca8ddb3fd45ef804307262c0c20f84191fa631dc27a846d06fa414c3764335883e106c2578334964b107c20e8b24a0d711cc1f54baf84022eba829c67307d540ee03c8336a043106c20e80cb0719310e7408710872731cc7fa8bdf204230541c986ff0dca19a420f841d083231741ec837d093a13d463b82051d4e2b3a1c9c41f0836107474086ef066a0cdc224800f07260e8c621503981b200ba810d02118ee40ec81c504d883e106c20e841914ca294452d863b08720c340ce83c8a0733fd45ef83a320723f1420d8a66a073408481c5047a1361bb2822c4f5146940e67fa8bdf0746310c63b841b083a4114378838b09fa40e2822c41f08321b9c1be903b89ea31ca81ccc4318ee31a420d841d071a417c81c80c316f208fc11e8baf0bc23a542e38a62a04331a47fa8bdf05c2106c20e848309760e8c6219021159e289c1c5905f09fa2de40eb8469208a3f1481d810b2071411620d841d068e296c18b8563078d40ee20d8c4320be2de420e838b09fa0e340619039047e08f45d78e9502de251a513c41b08321bcc3898a27081540e620d841d071a0e2c82f80c309fa08ec5bc50219fea2f7c0248483074612ec042858d014e2b6426f501d810a029a80bc20518ed2f0e28582208e4312bc19d43c197861c841e04fff8c4e3be2219c61d08653ff62e1847509a11a36129868d03b13fce167855d0c15023e04790749f8f3f1c21c4fed83a210e27f5c2bd0bc13f8e2fa836e9faf067c1b7451788fa3f5a289c5170a26182a7e9c48305f53f0e0dc81bb108d3ef637486bc8aaf15642ab846897b7136c5ed4fb389ca0de427c4f9f838e3e7a2c3c54b07aa161a7d5c55b0efb0c343be81ad06dd3e7e7df80be979304541ea8bc89f2718747c94f998c4617627c9c1c906f610d27c3c2750cf13dee313837f086d3de624b860a898b0ec426283aa9ecb071c16a4f4f9e223fac7fc4f3b9f7e02f2072c03901c9309e22e8c269e2f04040c24ebf86f23cea0c9c6af0d561a4434d819304c13a462a185e095a30aec2f04a198a6e240a340c61f09ce1a04109818f032a3de2340c6810cfe1a74355828d031a3c82178c2f1000d03be0e88627087903a6077800501d127a656881d8926324c44f482a11431258614f8960901707cc78b46198c32202a462c5a711892b4e0e08e9091ab185c46a455f84e62b4a1cbc55f072d2ab62d48aac9703159c5c04a6989ea02fa1dbc41b076d0fa620f83e88def032c37b48278a86093a31fc63f17851ec675f82ea885f10bc53447ab8f56209c3d847ab9e9e1eac1ea88209e9f0f5c1e887a693e728344f9829d12993d067fa8ddc9e7f076c7f1852a9e7306941fe4f338e261af278bc1551c9527c614e89f09e2b233c1e98a0696732ce45114ee38c3a3b8c27c4f099e123b22786c2251e05350e25784b11a853c2e7908f099e2a27aa638c07d18e13c1e78390769deb11cc72a4e1788e611e423f8e169db3123c5904ed58a0614a20adc02b03ae3c0c0ad48a58a72240a439c8a510e531d613a88e88c7f187431f4c638c3e3c5c79148c585620a62451c1c304ea3b22439cc7518c51fbe451887304ea23123cec79d0fdd3b2630f82d6967328741ea88d293ff0f3446e47a184e209d4461479d8f3a09d43d049eb8c3e13e24f1c61d1de9258e0e58621086a1ce478e44f78c3e13dc78a8f20914b31d40e181bd114924b62cc8145080e0fc2453c1c3037a229a439c8a313c51fbe3f787b28c0f181c14f82a31259181e4b1829d13fd12fe439824e8517074459c41f78c12181c25f81f713d6021c0da419383260a2a436c05503c9214608581888863183c1eb8430909f213c42882a110d93b060ce86749017186c40547e98fd22842427c29f0546213a748c1c30372214273dcdb90aee36f273bcdb51ccf38e42bc8e349cbf12dc26f4e4b855a0a62696c1cb08692f6e26e84689723270442f8275108121ce1568bda8b031cc42da85808e371c6c21e486b86f62832434c0551721210e435884304ea09cc434486b90e62134137886a980f18046038a7c930f0f4c4c34cef87ae0f544c248458256211263cc0d907512a5600c8027014d2a4e00990168edf12c43b74a25833a09b207bc2b901ee06023cec7a104e21e72405c60f14491fbe405826f0fdd14ce2998229049128860f9809093d7022c4f549fb807a00e467742d38c360b4a4f2c95112530a7c4944901853a27ea47dca9513ca23ec48049e587ae0f5454948fb87a223ea46ac6190c36)))) (q (q (ReplayFast.packedGroup 6 0x2b1c21184270e722f3c3af8bef0022302c8468c671e2219ac73a8347000e114457f909f184100460088473000d004656380790e722f3c3af8bef006a077400882f118d6172401a81dd0cde1d2c33886530cd21bbc73f807905b62a9c2108417084e16b431c89ab1fbe03b4294851700aa014c0278ba90372057c31e866303321c7434e86930862098c8318b6f15c642647758c3716b20e3c147830113f10bc6338875f17de0b6c2f585ad0c7201541784739958e00d480945eb874e2bda2f4c47d1faa3b522d6c0cb019216b22e4c5050a0616b65b79099186d0e4628183908803120c80343f79f261ce476443cf829e073c0c243938ab60f1a1b2c53b0a5a11a2169c43903360e841e7415387ee107c1b2841b06e6054c50a83930a3e17a40c885e51fda3ddc21b88f112aa189c3128a8315020b4c54243f786e6107420f836502a60fdc1ca8a4e87ef10e40cd83cf87fa17c421b4367872a3ce47ce4153879e0d9420f841b083229fc40f881d083a29ec1fb8367062616a418a839502a60bdc1fe815782ae10020a9c41d0832107c1b28a7b06ce106c53f839507ee0c5440f881d0b5a055c0a9802f00820eaa2d6c41d0832107c1b28a7b06ce106c53f8395079e207c40e83f7062616a41fe4519807e2c0a1fbc41f08320d9451e841906ca107c1e7881f103a107453d841b14fe0fdc17b834487ef0dcc19743df9e6610321e7c39308d6121424083cf17b23fc436186731d8e2f621e7c393090a11ac1e784f50a322f4a1e7c365083e1064543436786ca107c20c8a3c86cb0d941e7837307360d9c61843cf883a10641b38a5c872f174c3bd436786ca189420e8367079e297c5038a630726147c2f481910bca10741b98fed1eee23944a382d384ea0a8c1cb85c905a50f3e1b383650c4e1074530436786ce0f7c1b2436786ce296a1cbc3930a3e17ac0c885e509ea0fda1b3c36508360dcc1cd8a3086cb3d2c5e3877d06e60d941ca85ac86cb1df47a58365034e0d9c7c8839686cb1df47a5837306ca17f41e7836e86cb1df47a5841906e60e541fe81a506ca0dbc1868a328efb3d2c3b5477b8902137a3b5c419083a2972372c1590b620a5a27bc77b0d6a0b521fbc2d70ed6160a1cbc1b3035a105c1b9860b072e0f3e1868c30872f0f3c1fa836887270dcc1c98437072e0e4c27b83df86e617cc50d8f9c873717d42f9877c872f107c20e8a4f072e0e4c27b86e5083a0dcc62c843708723e140cd819f067e34641b7881108d20c3c517439787260dcc2fa843687270e5c1c983a8872f0e4c1cb84f70dca105c20e841906e60b9c1ef839510420e741cd8a7d06d20dbc1a083f7033e06cc7ba83b087bf0b9c1cb8c3109ee1b9420e841906e60c3418788210b520e6c53e8469067e3e0a1c9c397186213dc372841d08320dcc170839307be0c341888821073a0e6c17b802f14fa0d04059836c87bf0b8420e8419072a20841ce839b05ee29f441a836f0682289a1c9cc3107be0e4c20e832917e230e483886f10d8e18c45994397986213dc372841f083a106453d881d103e0e5c5a5839505ee0d1418985a907f12d2e1cb841f0832207c40e841d14f630c427b86e5072a0bdc1a28315062616a41fe808d0803054c017439789ee106420f841d169629ea1a2c395072e3ea41e485fb0ac606940938469068a1002618c41914652a461e483c7035a18041b74a8f8c4e3d2a52dc41d0836296a50dc19d087113de20d841d06e62f1c61884f71ed22a4227bc373178e107420d8c3114360f7c1c985ed03222a3c7bb895b054639bc2e084f69cdf0f7c6304c31883e30c41b98bc71cde0c347bfc41b14a139be20f841b188610f42f985f5079a06b41b78a50988706741e685f3086d30c620d8a30978f106420d8a64906b0da41b585fd1efd16b61fc83fb0bfa3e022d4c5a90b5a11a2374c39514c9102e23e85c51da90d963008365079d0f7e1c9840b09ea107c20e8419178e0f7c41a8c310aee0df437483d8978f102c27a8bc7072615dc23790750e0a1cf42544bc7978e2bc41c9840b18922fae62e8b9b97361c625e3c39308162fac1d18bc697d711bc7de4be98836106463283a3081a05ac57e4a27816a00ba37fc627086d102e20586ff05c21b948028329144e1b9420f841b083a10641b983ad17d2204c5288a5b14ca301c7eb843897d3107c20e841907360e544088a5d149e10e453e8fd6944f1b94802832907260dcc1d183df209a2fac513907117d230c4381cb2520a641d2374c6e90e052fae25c84bb07f10f7e6248c3520ea0f7c8384b97872a294237fcc5708161b941c9841d083215dc1ec86ff0d8a2c945fa832920092cde2d286250bb91b4601b903b0da20bca524c0351d2d0cf620f841b00fa12d419e4747866a310c62e46eb808e029a372c6eb07261d1c3728747072615dc3758b3709ea107c20e8373146a297c52a8a730b123eaa372c6e5166e13d41b98a49164a1b1439b8afe9493011c20c8beb00b60ca40378fed14912d6e382873c966f120c2358c570aee41d4382873d094a123c59b4abd8836106420646e596b6120c566841b083a0bd437286ef20e22af4517839514611b9627a841f08321b941be4b5b890611ac5ad90470cd639d45cb8b370af239ba823c46b1d4d2d6e20f841909ea411c1be47478dd6120c1c98c6d0e8e2b245ad8c61106a) (q (ReplayFast.packedGroup 6 0xea440883d30f6614fc3cd481185ce0b841d4846508aa118422d87a707ae20a429f87da901f1eb41ea88368f670f441e987b28ffb0dc41c142238a16088a3e4c1a5027d1f06036880e875f0b8417383ae8f63187c27d47a58c4220123bec10b0a7e3bfa1d7c53f075d1d7e7b68f64876f0b141db86b315bd1ce62cc86150b950d1e01a83468dbb06ac305467d807a11fc761867c8cf7157413444b38d16199a111c0d104fe088c33d8eea875f041c1d742ed829a0a4a03dc07b05d9124625984908d3b10ec7ff85468d270a8c40245e39fea0b841718e01100a384c6c88d29091a11cc0ed86690cd61a2c73a85e30ccd1a3623c903c846b089413482670bf608d2341cff51b21199e249886c8cc702ac330c1c9017917ae04980bc8b5b16b42f587c88c730dd4771456788ca115417082e70756159c1d445eb8bd620e2315c02d05c2006c17383ab075214fc08745eb880a20c22e4c4e513c516fe41687fd054205c22d6c5ad080e102441645ad8f8a100c3e0459d8ab62ffa2b3c10b0a8d145e17182e7023e0f22283c53718b113460d2819d030912de0e68fa489670a8c48a449193462452225c4970ace2c6a0aac1551441110625b84b90c1510c646f843112560a8c4fe4431853a258220bc4512049102e0438089098d0f1630085f50b210d0e05983428143028472643138f621352097c2e306262fcc23440c5825e0314075434386860db21acc55b07950c86834835d05f6004c00a8b9506410d1e2818516864702b40de82c5083e3b2484a86b318761ac43a886b30dc2192c30f81c71f661394056846d06b202f4257809509ae39c439040bb9e3e02ea168c29d1e450b0e1378f08801b0b0c5d38323001a00d41a38b5500ee402c1688f1118a90d1e16181f9174d0b4616182d0801b0b0c5d3800d04063152006c2c3174e0034191c2011581003623c800d059a0b0c5d3815d05820c8c2d98f2886470b3425884af16aa3e9c60142c3834206a414d82c315de0614191816d188d0c8e006891885873fd403a83a71fea01d41618c5b078a311a006c00d16da40246178c4706462e9c1a38aef0486316c1e2c40b08fa0ee681f8762868f00345b69009185e311c1918ba702da032c01c8b10864700345b69009048208fc1d6400d8646003410b824686473fd403a83a7001a085c124430180f22b2a161c3a3185d00361018c5503f22d541008ac11e2219a473f8aa5040e0b0c03b8edd1fee083400642d184062e9a153c4251eb10a9622984de85070de4785427793b224120c7c47f160903060209038817702ec0c780c0846b069414b4227815a3afa10fc0ad0dba0d6a10ec205030d07be2ae859083db2014400802e83c71e943d1802e8363270413a88ba82cf070c7b9414781a241845e1413188e6076a072c4bb0699033623f84731b29026e22783228133089c133400d806a076433886410cd239fc0f782870512082c006825d04b6027c2588479006a07643368ebd0ce21904795809b03763b140cc86110e6900362588479006a07643388641013e3ca401a81d90cd239fc0f7820b096211e43368ebd0d0e1a2c3398b711d8a06ec308809903ca003402883c50ccd0266223849104421cd4066819880eb01d45cf81f90402080c5a28ab317ae3c443368ebd01322f748248bca813301d45cf81f9168a080c5eb84b104022acc80d81471e2219a473f81f10cda3af433786990d0e081c76e820b041a11e401a82bb15460b0c1678241048a2d9456d8b7d050e0a2406482530442112c283862b00a202640b1813101c902660cc86b30e6a02644ed8f2109a1026630a860f04ed01d60a38207059a01d45a28fa703fa07ec5d98bd7156612bc23c8f11203600d479486710b66170c3208bdd0602027c56d815d0542090c4e681b116f901d616682cf00ea09fc5b280df18822efc01a809917ba2d045be8adb03b219c432983b91789026603a827f16ca310401a82cf059a037c5df8e970ce2194c5838adb01ae2df411a8bc480eb0b3c166821d16ca037c5df82df188200d480d820715460b0c5be81d90cd219c43378e7f0c821a9c0f681f1041a082c259821f03c6096412b863900ea030c11e851117ba02640b381990e6a0b442df82a681330aa404c82a50b7e071c3c1421f9882051c5be82cd0bf20b3c3028bd1043e090c20b421f81260a6c16681a103520b3c56d818102d2249210ec207043a2df412981db0882087a10ec2070cd21a1c5be82530d1a001410e4147840e0b341678431028e26441298b7c85033fdc73f86691e21051e2188281156600d40a3428183f608041a34147859e0b0c1038aa308622df412981d912ca264c334868b0d0e21744cc81c70156139c30f82830442002c0a380cd03ca066433084910d661d641408f64850702ac0e384470b3a141c0f285ef0e621d6402886ab0d0619847b28283042510c616682cf16ca3fec06f8c411f2a08dc5df803515b613f4747812b204e145a20bcbdd0b1615e44e843c58a0e1e0a1a3d033173d0c060198169013d0bc623c83c51e210a3e15089e684c7123c2514235859a0b3c11a824320522f7427e90768363094c5b2404f8386071c42540118962135a003c00708e600440279097184213d41028c66809f3fd45e781b109461cdc39f86c50ce60774000803915ee1d7c1d18bef186e0c241da8c4a8023) (ReplayFast.packedGroup 6 0x7ac106863d0286082c3fc420d83ae1de20adc1d703263ab416787cb100207a40dd80ab031a06fc312842103aa3c0c1658021004e0f8c20d814502b60834273861f1e421acc3558199022209ac2a487310b3e1fdc08a879f0fe607441458be4841b1f2c05581d7041a083e7b2861b0cf620ea106c1d708361f2c16587a50d65064e3e5880103d206ec05581bf03ae07540c68f0305960834107841b028a08643ff87ed1076167c30d82710a9a3d9435981930332096c689421983761f2c2738f21031a18947a58258841f083440081e9037e086440981e90f96139c0c681bf0417082c264820e84331f2c0c6883b0c363d94359864b1ed20dcc35b420f9e6e0dcc7b4420d841a13243e5880103d206340df8625102e139c7a58f36841b06342f085370319082e3128dc883d71f2c273815304b107a60f4829d100106fe40081bf03ae07540c68f030f7a0a743fa41bf88ae1fac0df81e983ae07540c68f030fe906fe40a81bf08320a343e582cb03ae082c686828703d2139c10788091e3a1acc0cc82551a2507a640081d70416343410c821b051a0a243e581e903d6205420c82cb0c423c7410686ab015602c4398855304ae349423c818d0b661e2431a4257840a321c01a87890c65083678e8eaf0429082e14687cb102a06fc105820d1002118c78e86b303ae1f2c0df84190596095c0cc420d8f96082c106841905960a1c2f3825c837f072c0df87b88bcf188430e880888af115c40a446383ae07540c68f030fea050c3de445788ae132440087bd0f96205c587837b0f25115e0eb818d1ebe09a2159c18d03ae0aca146c457051a201c3e187cb0f2a20cc7728eaf05a10a3622b87cb03aa0a343c887b9101202ac0dd861d1dca0dec342867f0c961d3405e84631fa10a363e581d503960a343c587c70156139c772837b0d0a19fc325874d017a118c4f5428d8f960a740a18f1d0d5619fc34d828d0bce084c055879288af075c0ea818d1e061f2c3db87fb0fe206fc3c780ab0ffe139c772837b0d0a0964392864b1e3a3b840b780bc8567150c12442598d621d44359864b0f9607544f5846315d5063622b87d10566063422b87cb03ae075430a865d0f1a1f643f181c71eca107427386b30d5619fc3ce814104b20a4c134871f0f9d1e763e5878d01560b2c0eb879d0f4b1de40cc42b388ae1f920c6c4570fca075c22b8ead0f4a1e9c159818d0c2a197416a86ab04b319fc0eb81d502820a4c3e582cb0f1a1f343f187cf1dca139c2cd82870e621c9c12c8d508f4f075c3f2865d16c62c4c5bd82530f990ace22b87e50f4a075c75684570cba0acc0de8adf0d661aac33f879d8f960b2c0eb878d0f9a1f8c05584e70332085412d825784ae3542159c4570f4a197430a81d71d5a1f2c3c687cd0fc61ed47b284e705661aac3ce8fcf0f9d1e9622b87d08f3b1aac33f86b3059602ac0e3872704bf097c0cc479b9fea35da22bc1d7048e042c22b465d8cba0acc15187b48f2f075c33d477f82a62e923bec4c90411118e26480930411115e22b846303aa137c54a82088ef30444133472d83ae3ab4233845708c61174780867b0f551c7e2a48fce8d3f1874272877f1ed51a762a18fea84bb0a2412d825d0f051a5e0568f9e8d27102478d4639839618e233ec1c71d9119763e887e5053e1f3a141c1c70505196e14f8f648567075c0ea82b305d918ae23c80108bc7157c34f8ae28b93186c7cf4585839e060a089c54d0226195c3488767026e157c2c280e31f6916fe1d383a31c89145e27285168b5b123c23984a48b3b156424c4595854226b22b3cca91bd605ac6704547837e06f40dd88708a2f187c767450783920dec3c042e58c420b92232c6970cd511862fe85dc88b7189c2c844558aba09b21d7c1fb15150b9e2fd85dc85cb1cb469642e3838a2cd2170c3750b910abe15f81b9840a0622016c1c91cc900a61568225048d008e1578f8a8037178c01682e100360b8c17282e700463ec45ff83c90b3a145c2f985fb033a19d41fc83a9075600a408785430b5a1e740b8cff51b2500a617382e10756042c011859d138200a4011851707ae1e6a014c2e305ce008c1e4819d17fe17cc33a82e1075200a441c85430fc100a617382e10046145c17183c9033a2ffc2f986750f5a167441b83a91f620eac34480e30a3e0b942fd83f9034a119422a85b30c1e159c2d685470f8a09140dc82970b7d008e011802905c20b9c08383aa805300a4011845b0fc100a6230802305c20b9c1e880290756041c4e040298052008c0b8806d0f7505c60b886930a0e1f040114171875e0b9c17083a90a3e0eac0718171080a0514460865b0e3e141c41e8ee10f2d05c620281bf0c2605c21d7cc590f4a0ebc29b8594875f0ebc011459580460b8417383ab0fba165420487c08b2b038c28f82e505ce3e341fc81410b2a230432e87790b961f9a230c02305c20b9c1d581070fb5116e17382e10756041c1d4846508aa1a72014c02900450a0e272828280530b8417381010755008e3d98023104600a48438fc10acd00a63d98023100a118422d845508ca1e9c01682e100360b9417387bf07520eac315810f1052150c122824304ea20ac1518d771af235446c0867d1af9008e3be862b00460f5440c4023805a008c014801b03c51df63be880f210e159a3becfc10efa1f823d9c2e105ce))) (q (ReplayFast.packedGroup 6 0x10b6120842c80fb12d403e83530da620ba3f6c9c111760f5c4de47eb890a0bea3f3c52f11511f964678a0f1792281a3d0cc4f0aca1e8446745658aca2cea3f1c4c708ad1f861cc83c88fbf22c467789888fbb02141b840fb81f600ba3eac5fb0fa91f6e6c685791c211f6630281af13fe0032076ccd31b6632646d380ed1b6d1f5626385608fa732e42bc8cbc81a7034c2a947d1897216ac22b42a7854e158c22b47cd93ae1f3451140a1948602823c5cc9d0aee32822b2c78b04e627522b0c5650ac2115a213c845084d16a62d4815707fd0d961b285888f9f1d2c58f47cd84e6234a3e5c7cb0f9a37fc2bd8df48f9b15e42bf8df88b17155c2c547cb9b0e360c2bb8d7e8f93126423445db8bb617ec45245db8a72188c2ed47c7834e067c0c247c58bf617c42c547c1845600ba3dfc483200908ce11984568f7b18840da47bb88d217623dcc4631d511ede31081848f6b1ebc33847b382ae0ff23d8c1f5098d1ebe01986530c823aaa259c25109651eb66578e331c5600cc0b5807903b3402c0ec427793b2231c13b47ab8b8e171472047a7885624fa3d2d0151e211e7e669879d874e36f2293c5270a56140c70f85c11c41033e01a8eb7019d1e6609383c8819f00d406747958a063f923c9c70507b1133e26789c08e5f12bc5b0464f811a02242ff444d8b8e13521aac5a907fd03b6065816b00660d5432780ec843b11d425782dd07ca140c397844d0daa1bd410e47919cea129a3c3c045027604f43058787014e05cc2a7478f811a0d323c6cc4308711e2e137827513bd1e266c6813319d91a163428b488f0f0064305804501fa029a3c2c1d10e43047c09f46eb834e3ac472e84e906dd1a6e0b981b489830d2c1a484c107f918c60da86210c6119562ad85908c6f0cac1e6405d88f2076a003c00700b9125600384948c63001c5964441800e110225bc007096d145600385148c17001c62f4513800e144a301c0071fe517fe0038e9a8aa7001c2a945f7800e3d5a2a7c0070f0914f60038e9c81a7001c0694357800e182a0dac0070369068e00381731659057e23783570a4d031e063815f01d9001e0d18006877f14445ae43898712153c1df452987ae287a267c9b507a226ca217c66b1cea40da213c84b10920f44426442580263e22211c04100da23ca1aace810dde0d52013c0270812100c48e4421876a0e445948fee880b01040874391876a18c210ec721001e0e420f6c1db0cde19b43a58ebd0a52112476841ab804a0e7a0d1c65503da087420285ff034606ac31b8f17043a1bac21084230a7a0f44217421d88461bac10e84270c06133a10ec1ed0bfe19542fb85df034606ac10e44058bfe1084212869a83db10140f646558f0e101432a4787880a0afc0f646eb884226f4202c6eb05760ae420246eb834606ac37588f708091bae2ff85f711f106c60d889a48d3718dc7aa42e3822a0b8a202c421084610145388a65080e252a202c40512a2100c4a44405880a102453541ed8842108c0f689c28cab108421186508c070dd44a6840514cd109e2108423084e29445298405128914f632a8602859b0b3421086250b4e1252297c8c911360a7c44e425f8a7a14bc22b41ed986626f2013c91f080e271a00cc01902b61f5415d881a803300643c9402186f61a6a00cc7cb0156056c14d802b0042009c00c87d5102e0ae415684e70c221ef40f687f503763c8c0a186b30d561ad4325867f0e4e097c0a986b684bf166c3e582cb03ae3f3c0cc86eb04be1d623bcc37f1ed11d960e68f2502021f223a6c61d09f51cb605586348c7b101c31e471f8c4e0db4385c19f08791bae2a48c3f0fd51b761ca83c88d37072405585b18d66192c05f405f8126060a02ec05f00b905660ac85b1055a304a2c6c58d069a13042ef46858e521ad47c3467b816a00ba32ec2bb1d21196e05280a3024d18f60a28ebb0d5a1c2a31ac37b039239f21dcc47d07722c7a319c675033a3e72254c2bf0311129e254843f094d125624a8f788037006c5ed40c1803603021b2c01b06c9146600d85188b53006c2d4434580360d120abc01b02ad188600d8f668aaf006c2ab45eb80363d122f3c01b180d169600d8a288297006c0a5459f803629f207ec01b01f9041600d81048aa7006c7ba450780361e1a234c01b1d49119e00d8e6a88c7006c73441278036049a017c01b005d115e00d846887ef22f44e0434388921d92190c0391fb10b3e0d486dc8567185432d42b189ce1ec2146c5a50bb10a2e0e583f68293119c0a442898c4234b2027c1cb009d048604286ea8133048404c428785623c3212ec4e90685096e193832084b3054c574425782a62eea12ac153184908c60a98c1e8437054c5b5421982a62e22107c153169d08360a98aba8417054c61441eb82a62fe20f4c153183107560a98c2a8327054c5f3418d82a6306a0a4c561046103de0a480f682b7064c0ad90870319064e40082b30f961f7c3c687e303960dec0c984e704b23b2439687cd04de1e6403687d2837f1874283419383921f2c27380ab03aa0dec7c989e30e46132432485eb0411056e0ad82b30f69056e3c987cb100207a40dd80ab031a06fc0eb81d51e060b2c0c98ead02b607ac3ff882502861074105863d0d56083a105c1d71d5a209408a843b0f5d07ae0eb87cb037602ac0c681d51e060b2c2738f210d56) (q (ReplayFast.packedGroup 6 0xdfc41c892b0e9e1d543ab86fb0c961ad47db87751146284a0aace59210a19d421b819f06fe422c0aa40d580da0c7c211840501aa07f414985fc92a30dfc4a849919926213468a492788ce099a232c4651b5121766e78dc30aee372a3f9c52f04ea1fca420c4910f9517f624887cb13810c7e18f8249049e035c3128f510bba06742fd826d1e090c7e21d84db09ba081442e8625099227047a88f690bba06740d083730bf617f42d387cb0806210418f888584d6204a420c3ad0ee609ac420816902de335a42ec019116e15845128f50902722ec4ca89a512d2031c4df46919d12124449345e390ba28322afc4310a5e0a8456985e31d92204c35786910abd178e4ea892f1422178c4f347e98fd224ba43ec88510a6101c43e4989890618ec2544901861e13ac1b4486b90d621ba46fc8df120117de2fb8de8930f26f41e889b893070dfc38f496b9bd237b42bb8df08ffb1ff41c24965804a03841ce834c92c319ec2cf836c92a71b34417418b83160eb24a8c805102e2124141883c8883110426f4937807200d463f456792a2159a490c32715a9247600c8327123a0e0a3fec3270ff922ce0b78b8c915f0064152900711520dda432c9c113720f5445d48638cf60dba420c8411241213e80081da892b174c24a4841920e245c44c80c712250e7e1d48937073d0b8e432884105c6218a41dc52f08620a8441d83d506f2213a3fbc1790fed1f7e3ef8953115e22ca4a9c7df19de261a0fbcfa703ed25460b6816f18fd24de63c83b0926326f44df88c112d124ae30b84f8915f0f441eb88ae924f26dc4df886105062692291c5770a4522e617288b8924b26fc43089a5051626f248ac0a5005d22e645c82e3134d23663b98b41075120e627284e7126220e415189828b2b3fd446c44918922165448a491f9632382a0c7c6c1031d247633d8370912b139c39a440988122252309c6190c26187454f467b816619ea486c1010951241672b8a3488c317d423045f792020b942fb4901941a25b44608a0a91bf0b944e488df12d50b9e2f982e691f33c1c84542df9fea329a093c091024d0b6616c82df1c0d23de0ad84dd08d2177245fc9a9132e25ac45f80c71391223e7fa8dd8852b0a5414985f1033619d2427c84f111d23c67fa8dde91bf139c78444958a62173c24a801a91b337746918dd71ab610846ed48d19fea3852153c5fb0c021814153478f89761e3a2fbca0b13e2252a0afc50302bd14562bd857f197d07d62fb81f50a2916be4ee8a0104e228da03acff500e914562fb85ae863f035c28a431d863a0c7c22c9066864b0f3c769425d84ba0c92466cb9d1baa17146e6468d89621a323eec07f0fb9119e0d68466811302240da48c9941631d453748c7938226a413a88be8fef03e40b98007005d1f9e5078a0b07ae233a3e0c80b0f820a523c9d04f182d182e298854108ad17ae05280a30bd5029e30580a68c0f213c44241f583ea115a297c52f0fce236414e88cc8543181c15044659b5a15dc6d8427b84f611940f0478b91d6211c1bc88e28e13158413645af8b5e115a134c56104d118d63fb823c8a571afc2bb87928a4b14ac221852481f7043407d44038f1632920cac4031f7618d438e81950e123aea460c4e713c50a6606e82989153167c1b448339d920b5c46a8a9c854320cc4f682a11455229670081ff1a51226e4fb8a11053a254243dc16b0f5d21e66fb8df509ea37a2436c3790d2d217643783791409213601a8ed88f93250c3e4408d82ae0232424ca07119e0f54507484588fa395241eca57149e0f54471483b9262181c41d87e707aa254a41dc2a3120120e627384e5121920de4d289190546270a41ac84710fe0f4c43d45df89b6177a419c607126d11063148440906323441e888d686eb06941ba417d8b1e0e841c9417782fa05dc0da47d58c021f523fbc0db0fed07be31381ee902f23ac52f83d514e512f629b877a86cb12f4275836486ef0ddc40b482d8a6e100220bc4170ef50dde43c888106ee2952415c2751381036606c840483ef0dac1b4819f035a07da414c84711d60dec4744825937e21841bd89bc9047113c817458b8c46162a410c35d172a2c9a40fc6230bb9207619587fc903737ac658816919f520667fa8d950aee36622efc4dd0bbd205e43f8a5306f229b2400c80112991b9604786e51f4d20561b7851d8c0217f428e859e8db300e436c45df8c46177a409c9cf053a249a408cff51c11203e2cf836e901317cc78748078ac217aa22fca77141e0a8c4a742a588be0a92402c84711060f5443d480194ea283431e8a668d3f3fd47094375833a0602171c3d305c50b0e1ba869e80f70b6c03d40c783860b0a019c033018d16ae01b89c4852f16ac14b47ff86f23c623fdc32d0f7d1d7e03580650c73006401745ff83761d7a1dbc407076d0c8e1bc83228587139c161423389ca18e2045c1510465021e043808b0bfd1fe67fa8d8c8bd7303c2f547ef856a1dcc1d547cd8fde1f32119c15b04660a623fbc0dd03690a5e1168294845708ac149423383ea08cc14b45958b2a267a3fac127079507160e288ce8fe7279c49782a114210a9e15383568bbf155c2c585cf06ad02360468348820717f42ef40f3820603cc01747f196e60782233c1a50122119a3f0c1570f1d1b4e78a8a0a864b0074192412382461f8225ac5371f31) (ReplayFast.packedGroup 6 0x12a42b3c3a70e89158e4358a0a81e303c4591456191c226222afc4790fe1148e01a90111d4d00467fc8f5d00210e6e291839a8aaf0e0421c453383860f542a5827513a514be30f886c87370dfc186839b0e160dba291c37f061a17d4300871a838b06dc0e581c489db11f442744e384de2652081c5f50205137e1ca86330cea17ec5ea408986d20dbc0d68088898728d443a8379145902de02b80b68927124c6378e22897b0c5c1e644b9834e03821a2c5c10a4a4164745409b81360bea17bc2f7068912de4a0893b07aa227a249c48d092634da252c5d91dce1f22248c48f03c911be26183f888cf11fc76b444194a2281431e8a588847118c082813e882f372c66c816b194110268448b270ac63bb21fbc57f18a10d662378522861f0784840884485db13bc5cc404f809e07120dbc04f036e070443840e1835a038433d424788122242117c987138106de02781c511a506ae01283990fe906a60d5834c824f13041fd41238026007c176410d907e2272076c20300d102e60e38fbf017103760fa89c0810f021c082408b8aae1642034c10d090608140fe801900ca0ca4196804300da022c47e8069074e0e842a18535048e0624200877b042e08bc25c87c101ba1e8411e80ed0186048c093883b1b0633340dc818788e60eea093c55f1afd03762008069074e010c19683290906006474a8423024d022e086832909060cb4036804300ca08140fe8019011601a420b83a70742062426d85cf1ed214c40d480dd116e061c45483f906ee06da0c3c8f90fc2167c431880f035a2592045c10d0652120c1968043040a07f42648019078a163c2ce882d08823bbc29b852d097a0da41d3808b03121a42093c8af1eaa1eb467c410d830e0c3c2a1830f0ef612e40c3812700da12048038823040a07f400c806500d61f0442885a906b21e843cd8171021a1fa40b789e486b32e0404c892704861312132c57f091e0a920c3c30f024e105c2e984db090201b40d88683036200640c388650cea10dc132819d0c6d049e187853f024d0a9623990410949049e035806d1fd200641e285df1dde0c3c240820503fa132441182a5200e1104045812707ee260c1ac8c2c824f1dec74480190902401c22088230992049c1d28189092212dc1acc3731025049e00c83c508ce137c093835889bf30b41b68e5b092212de412888e88cf20741958e5b09221652220c46708a90c3e2c7806883530c3c0c588f8834706a40d141ed8b8607b20e9c1d31ccd10c61958820816b02d47b844058852184a1fbc6270ca909ce3078580822709cc08943f585761fba0d1c19b034507b623a81ec876f02142c64347837a0eda18fc0630f6d0c4627084e30e5508be454836b045e19ea187c4670e110bb61888862824f06940d6812685c706e40b7816d18f5076601a81d884ef1f34421837b04ed0abe00a8a88854f042407c802e853308e414c823684d7159c40d41b9999a36040b58c90836f35ec64c8da71b6e22cc6d940dd847208dc06e8ef2821b3fd464940898f1e022407240d596122cbc08e84b680d306e4034810b01a901a606a80690219061e3f68924821b03540868187036e09261b98f76836f1324409418784920a940dc81871612081406a810d1cc220241354187840a03547d0810d938206c40dc80e304920a9406a84c90032209430c810d1612061c7568812830f22f417188df009e07244d4410d840a07f44e0882309920bb40a6810d0906061c0db881911bd06e60dc80d48543270c4d2829f134101a600c82050202073477e8fad00d2018c01742658be60a9a124c24901aa0dcc798882484930354843806d01aa270446a8265040a132412480e307460b9c73083cb07ee09b445b88b9117d099606a820504ca04040fe820504ca035415b84c905ce398446c888484cb12a406a4249855e0352112ce3d19620d1c71741f59cee39ec0e9c57b0afe38fa0c5c56108ae167c187849882af072432f410d854a18a472f81f51611035606a810d099201b443988250fda24c20aac7db1c19043606a824f0492035c26480190542208c152902d03fa0434241804908020e8c26f8e5f0882041c25c891d10e625841bb8155044a3a547aa85f7031637a20aac23d0ad2202c3e083150f31043606a82a10c5208140fe82a5205a093c12480d70032055403681d3021a01943af8b810752423c0ab8405063e17ec132808907fd0c7e136846707ea0c7a202c823200e16a218fc34109da0d5a0aac2a1040a07f41528823049e092406b8019047a01b408687a100ca1f043e883c310320552150c0d5049e092406b8019054201241d182e708c2041c18f853300360ca424c431f88c20b9c3d08019065a0ca41e3886306ee3d546da42a189ba136c06a801900da0a8429985611702006c2308499061e0cac1bb8f5510210a86127810d03fa092406b80191e0a0ea406f80650f810a5608e870883171fcc15040d581aa0c7c00c818b03fa0814035842307610a4e2f98ec083170354127831f03160a4a045c239011608da149c1fd13820a5442041559fea26446ca40d580da0c7c152882309920064035806501aa092406b80fb03fa08140aa823d1702108c1d4908f05263d044a884048527181c150852f08622b4c1494423865a100421b84671ec50a4e1d48387211e0a4c202c437185a0d047c2429386e6))))) (q (q (q (ReplayFast.packedGroup 6 0x136c2648089012e025406382831eca28b435986ab0d6207f433f875112e63f4405584e706e6054c393801b13de050c0cc811100a21c244ee811713d1006e15d815b052e2314842801b0f1e099a063c97303fa0aec0ad84dd099224e404e816f052e231484282870036069c3c780c70b3e0b32063c9dd140228d41c08a2d09861fe411980c70b5e28cc07788da859b0db41b882cd070902265008a3510ea071c30f82bb02b61374264807503fa25cc0df878114660dcc2618625210e0b7c04e85a7052e2314842801b0b3e066c167849701110c1e29d858e84cf13ac1b4831b06da067c0d680b304ce04fc22e810484cf2404275836906360db413383171f36414422790051dde069c1ff84c4852b0a5430f861514e90a5650686111421099e13384eb06da02cc0d6819f12021164227845d0e12401448287f90a0e1e82133c4eb1f8d06de0218fed00dd05de0db804b9a122c041338c83052a0c4c1c28381014e33d424683511d1a114400c88e11a1611cc021833b20a223d480c867b009601640bb81cf1a0a06d41838ceb1cba1b242e38cf71d7a3a2a19dc267052a0c4c1c283731a12340c7ff8a3510ea28dc500857f0175029e00c804300b6026c0c78363023e074473c8621014d0c4e67e8d0904ce320c14a88e1208a342a14ac267190634242398329065a33d467e8d0301da342c1898cf7024207ec14a8cc8864b3ddc1bb429588e60c4c67b84f51d8a1d0c14a835104020c941bb431389ea0d4c57682950e85099e0348d0b1a12099c67e82f189ea11cc78882f10cd6111480f42679a1211cc3fd832d1a163c4433486c51d02099c67a838106a207fc660429d80f23c4439784af0a46101c7954295891a1b1c73a86e70606127c1e8837c80d3080c03487be851f426c36d426784b633dc25780790a463cac19d84071a0909361ae8e72836f3fd467941a3993205ac66940f18bf2068421e40d380ea034c7f381af0bf2068430283a3001a0f2c33a80f100da041c26740f19eaa0032069c3a700e902de4668d871b0217046c2409d81a602dc04e889b034603c414e8543036d034e06980f0836f06dc14d809d0bc2226a0dbc0ed13dd068e42980f1013a226c14d8e91125e27cc12689f50346252c0db826706e6071c04e889b0536056c26484dd09b63c24138827520aa0a54450424d813a226c078829b0499099e04e889b125e27cc14d80f1049a068c7b4894a849b176c29c815b09ba136c2c541b789ca251404e889b0ef224e20d1c9f51272068c03688a0834709d41eb828b10a503c64d28919053a2682069c09d11360a6c74840b781da280204ec09d125224ba04ec2a3051d011e04e8035191e011c1028d74808f027401a8c8f0072332c01e8d5f000200c400c8d111ae6123c23980471ad62ddc27a84a30e6e1b14078818f1ac220bc1838d6306a2021409080b70dd605e4069418f80b60ca403740f1813a00d4647803919962ddc3c3409d9ab234446b9848f164215fc6b74047834619c436080471fe2357a023c0471ac2096c6b181a30cd2099c64781fb1a7e0c9c740838106a231c2023c1a30cd21b1402381b71995011e0718d11034619a4345866705b6099c6478d73091e063c6ba84790cda3af47408b7916ea0cb46b880471ac612bc7458ecb0e5616dc30884ef0aa21ccc1c0850d06a21db2023d09f08a20cb400c804716ee04840788e5d0a9e08040e6824d0139099e0c78d75034619c43348e810d8a0cb47518d6304b635840db8ccb10f635c20dbcd11074635bc1c88d6c831f1fec0c78205191d063e6af81a3031e19c20d1c1311ae503c604285191aae23d480e839d08c603c2081c473085e0faa04ec05904ce35642c788b68027109402b8013034605e42a740419e220bc43358445205500be48283851b71003e21a83750082013c15f85b302ba00bc5c78dc7171636446e28477036e327401b83b71b52370c0c483a515b236fc17785ab02061ae436186bf0d7a35146da86ef0c861c5475e834f013e0274209841509ae13541ae800f1f260f9c30e844909c2367c38e838f077a1cc20dbc04f06ea00bc6c880411b8e16cc0fd8d45007a1dba081c47709ea0c4a017c4990206028c05281b700820afc0ad8f5f17f61fd41cc802f062a26ba24cc041057e3d7c8438a191ea902ee05d867c820710d402082bf210e3d7c730818914320e94081443580821d121dbc07915e63d747a94375836e010415f85e10a6e06c218fc55d0bd6398422a42e582b6196c1ba41b78d3a010610284a9036e03b45959087120a136c26e84c9057e056c0208807102506de1028187857e2142027c04f01da1582027c2bf02b61d1424285670ad20294746804f039a0c7a081c3cb1ea9013e2b482bf0e8a121474685430a6e0e842b384d11ebe0f2c0278327210e05747aa882519f238d471680cb030d013e15f85670e8a15a43e3848507422b647af85310206056c027836f1da607ec24c84690fc5013e3a2856907422b6415f856709a23d7c1e585370a86147c84383730b020edc30680931eaa06dc02784350e461ca432486b505ca19840558967036219e2172cb9105ca217a0dbc1b7118e16342c888911096222c29988708b2306dc05e80ab12de22c454d85331309163632386490ece1ac44198a231f5e28722c0c2bf0ace1f1c08190870ff90ade0fd82b68ad3) (q (ReplayFast.packedGroup 6 0xd640c6804b15862b143a38ab904b62adc3818ac884d70f44018804b083610641358af118ae31243a385c108023012135c04b08ee1c0c2bb826b07b20d640c683271d1a113c20d84191d9a2c6c2c780a7072a2a5a135c0310096106c20c8bed17ea17043a38be3203a14940ae826b0ec111de1e880310096106c20c8c6d15f231842e08747181a100680e815d08021c3a1ecc3ad07a306341198359803201e4018804b083610647fa8ab517b22f342e08747176a40740ae8359081e2e6c56e4359883610640ae817302f2103c1e887111d021bbc115907101822f020c3c05900ae061a115c085010608aa19aca9906690d0e38a86bf1fe1063611880310416012c12a85c1031a15dc20e841907b21c14380873d0eba148203cc079009600c41058477046106560b587b50e1d01e60ca804b00f200dc23a89e0866f0d0c1ac4195832a11ec03c804b07460cdc23b8af4866f012c03c833708f606541d1847f0906312412d8bed0e063182241c07917d6012a23fcc0917d62b920cac33700f2012c0ca8bfd20e21bcc3898c5d1811065623d841d0832096c241819514ba0f241e381a51f1d065612d81951f5217cc26f41958062065403c804b083a298c2e0847e8907296c12d8293178d11fe3768c3485270f2414983c688f701e40258bcd08ef317484d8718866f012c03c841f06721b5c38a8c5d066e2f3222ec41b083a10643748a5c866f107c19c86d70e2a317437a9071186a107c19c86db0ce61c3c1d18af4835f107c20e886880f300c462b8031009601e45fa870318d901e601881af17b2096c6088079006206bc5ec804b083e106c19b86d70dea1c548388be9187906be018803718ae00c402581af18d90a3e0ea8ede849b107c20d841d172e293a115cb47067a2ed20d7c41d083206ba0eaceb9164906be2958ad681cb11f41154031840607f4076820500960394126848305f618ec01881af155e075455c41af809606bc14744018ce209ae38b840e835f012c0d78ba315ca3a5c0b787b4835f107c20d8079066e1b6c321867306021c3c0d7424d83fa0932072c20301da081402580e504d63fd45e6426b840607f4135840102de0c4a200cff5174109ae1358ba115622d0c23d902284d7106c20c85c5081e1c643398a4920ca2ad2072c2050096054c20d841909060bec31d803101ca1dfc13582310b8a103c74b86730e31039624182fb002a03941c28b370801093612683139fea2ad2126c0351fea0932147cc0903aa2d5a126cb47176a07561898e968097117456781d5009631dc1268c150ff60a3c5ef424d88ee012c63b81d50ff62f7c1268c73169a2b3a23bcc7317ee012c63b81d50ff62f7c231cb250d8a1ae47f8445d8096405a189ce9f06790a3e23f86d08097012c567828f06262f7a147c04b159e00d423c81d518e60a3c60a825b17ee2cf4185c48d083e107402a81dd0d9a0c2a147c04b159e107c147833880973fd45ef81d50466012c5d7803908f2106c20c81e10ce21c5c63485c702da103a1b1c121213e0cb411984511aae0d861e78384827f107c502841914161074503839b1401049e1fd8361024d046e0e38f3a80cf0064033806106c5046600c81cd1eee3c3c08087210eca17c42fa813f007e046c08c84230a323cbc262832d0aae026c3ee444588f23c9c0ee44219916326c64a842119090c3e0ef830e802305ac008443d9b5a034c6e8443590a625141bc894c801b003431a40a7801a029a217c00d0c9d021e0068086822300340884415801a1252209c00d0c61001e006800687ff003428943e7801a39e21eec00d0aa50f46006854e86af00341ab41b5801a06d21dec0ed04110ece1bd8962871f06ec0de886e86fb138c4d24375839e3bf47b0891503110d8e00681cd0f790d4e07688e0867726944df89b7052f14bc430426584fe11e42e384b105521a8c3538e7f0cde07c400181e0840f00e435241b399ce3fd466e81b3065a427c242817719c615dc0bb81af19d233942e08296836706bc6748ce109ea3fd466e804319c606cc02d8329031e026c17d812b076612140bb8577094e2d6c1ee41b399c206bc6748cdf15fe06bc67484f508f21cec75e81b31d8a33120d9c1af19d22c740fd8c7c835f03b43df820518fa00d4673847303ba19c43608b0519b90686489899305462672008c03508f200420b3c2cb112901d62bc8176801b00347f48075035e068409f83a7020e2aac4e0400d9fd2003403a85f9034219d40c787d881e3059c3d4400d867601d4103860903660ca4006836f01e22e1c1328c2281e30ddc078833b865a01d2086cfc315a6043218dc57b0a490c4e23f803d13c10b8e33d836a85bf170453a42cf9be637dc6fc8de5059b11d41a2429d82d61e9a10ac4e704290a5e51c8a371dce240a143c74b0ed1099e1208fdc8467072c19680139f3640640858012845719bc3a586710072140c37b84aa812f1e5c04b40d388f20a72009c0d3002506ae00b81aa81ab03fc06a41cb81a61e1a0dcc0d30a790656312828c831f010c0c7415182a208aa0c3c17901a61a6a0abc1cb02ad045e1bd8194822301143fb40ef91ee1782063c65b1551025e2ae85a481130b24307854d0bdd014617181b9193e05a466b401b81da26bc10284dd0576006c31d88268037061c49c8a01146a21d40e382c50c3e203415d815b09ba) (ReplayFast.packedGroup 6 0x3472d818901aa003a07fce6d1f25003615b8b41001a1dcc02783aa801b144400780ff039a0af47af84d10f8e008c136800c80cf13443e38066827f2ce441883d30a510016002816681130014044413d800a0bb2088c0050f0503f6002827281a3001474240c1800a3f3a040c0050e6501e6002819880b300143ac404b800a1cd201dc0050e6100de2ea85d106ad00c602c8f9a800b00c4002803711fe081462b4007810a10c2002c005006e00ec0428431000e00c40258133043100ee002805b006e00fc0038031007601e40f583350096082c09580ed00dd01e601b8005006201e4095804a800b00140038031009604cc5c14031800a00c40408bb10626064a040c08104ae00dc00c8079007e001c0718bd320d619a4740822b0f72164a040c329027d001e002803700623fd4003825915ba2b8424283271d19001e7fa8037000e05e4040813d0221020601b81791e79001e7fa80c1006e034400c8081029e05cc00380fc829f3fd406880371e7a020601b803100fe021404083e7074a0fec52d40d1806e03440518111806e020c0428031074a0abc1d38243048a2f045da8b4716ce088c5d040d1806204441d38031074a053c5e0824316ce2dfc068850b031a1be4347822104a62c5a0a7c793006d0446060803702fe056c08840c1800a0cf401840798656016c47a404b883a10641ed8ff0800b0014018804b00f230e41d28af880f3118c03c404b80f2012c7f886b90d8a06bc599407980f22f4c59286c90daa00dc1158005178200642c9814f15ba061c060414f80f22f4c58b847300720c2a03cc079027f00c42428e8d006d01e60188005065a0c02002c00500f21bc436381af162e00c4242909f00f21bc43638b2504a901e60029021031a00c403c8add0626096203cc031074e095c5b38689041e2d02002c41f0836107409f838d0716001403c413f883e107437886f50d8e1afc1818305087e122203cc00b088640c4182403785de086c01b8af9043600dc03c819102a607a420f841d03aa2b84106835d147500de03c8153032207a41c0835d030601e401b8153027e086c20e8a5b14be053c0b489468307106c1068a3080f306440a981e9083e10741bf824d0462293a01bc19102a607a40c18031006e12ec1cb807918c2012c5f6835d063a137c845407982a600c40c884bb072e3c3c03c841b083a05ac4a4820d128d00de03c8183006e106c20c8c6518da065c1ef833283ab060c2388079006e0754179419180f2064481d8e810d723fc40c141918436060c03c841b083230241a18ae482a7064410d81e900f2060c01b81530bda107420c8385070603b452e894b14da04fc18681971dbe1afc38a816915ea2b84135826682d301e40a985ed02d605a45f68267851e318a0cbc21b00f22bf40b58c648323086c0a985ed0322065c2f2841903120a6c43f813f05aa1acc358864b0ea229b427c8a6909f5086e1778267043600c420e8419074a0fe41fd85fb034a3e7452e42ef88361064532826783d2106c133837f146210741068a2e84cf107c20e8267041a293a133c41f1efd086e0f48031083610641d2821b0462099c1ae83c7079217ec0d283fd14c9099e0f48031074a086c118841f0832294a118c41f08360a4c1ae8a51041b137c2f9820c843707a420f841d0ed6293c1bf8a2e841f00c420f841b083a10641d28fc51d2a2a3453c837f148107a61ac8259030600c420d841d0832083c10582310efe09141d281e91fe21ae4377838b071a417c27e80c304363ba434482670dfe3a547e28a8c846308c40c18079083610640b782f6841f060c118835904b201e401882ef0d7e1c54135877f041e0e940f4420f830601e417786b90dde00c420d841d071a417c061821b04ce0efc13e8eb3041d0a3e03c8183006e0a3a1acc0790306106c20c8231068705ac17bc343081908362f8836683070d6417b818308020c341e88079041a0e54554845d079110061e88079041a0d640c182f7072a054c20f8191032e179420c888703120a6c50b83d98b623d921e8c079041a0d640c182f7072a107c20d839b029e29421cacadd083e0f441cd839512890f4620c894b072b05ac5e642f783060bdc3b5841f083a0dfc527414f829e16120c1c20d06b22b7403c818317562f320c1c4191466083420d81cf0306053c518435985ee00c4189c485213d0bde10680790062106c20c825704b20c4c118816b05ee24fc169893c85ef01e4118816b0062107c20d82f706b20b4c4aa435980f208c40b58031083610741cd82d312b50bde0b58031090a107c20d841d0832255c3e1895f12ba0c3417b43138462057412c83130e222af2189c0310dde4084180c3a103d10836018831300f20d64018820d074e0c045ec8bcd083e3c440698671176a1c5c1ae826b174209144d84301806a00c4240820d074e2f341808bb506ba401c6138414860340ec36d8643060241ca1acc07906560836018820d067b0e9c5d84313874e095a135c41b083205bc2e38410841b0834135831317b109ae1068bd3164a1b2c38a826b067a2ed2135c6c90daa09aa19ec0310902106c20c90070b66175c5e68ba102de103a189cbd3164a1b3c339846d1d4d09ae20f833d06722d1c0fe8bd8841b0e9c018418d8a16034482d4079862600c4242909f0419012e0ea8b0a806301e41358031159a))) (q (ReplayFast.packedGroup 6 0xe8c33d8815101e03d4085822d203a07dc1de40f982b6010c01b832d06520bd41d383a301ea03e406b904f0dca0ef207ac36905c6035c28e406380c603d409c82e2806f40142428037024a041c0c44125a00a03562428192806f40142288125006e06bc11988f520322cac06a8361069906be8028485024a01a40c983a3200a1144021806f165603541a68fc51eb50496092909f006d049601b835f090a162423585f50c0201a402183850f963be4037812511da15946c28d871b020d146bc41a5833e3f8a01bd005090a01a4021815b0bc206940da81af1fda10dc82885f5006d06d66fe90451bf506be0de81af036a37da0decdf9036b10ac51941af85be170443c842b14e106962f08def1bd625ac6f885c10b1e29da020c4790081068e0308138833310240c741978f221d0a0c8c8a906d6143c28884b882f737a40bd81908327093c0c441919bda378401c8bbc831b1f2c44480dc83131f2c0c3c58f138106163ca870e82ff0ee422382a480171a1c34582531d0e002c24840d580b603520bdcd7b0afe37b20bac1331fbd04e62178104816b055c2a3893281671a0c05a83c3213e401419480b31b6a37147b48f770f1a03b42f18295028e371c0de82d709ea1abc52f865702723fb43c540b5816a0f0c84f8682816b36d448283771b8a03b46e3846d09ea02cc6c88ff10d7618b435e40b381da371c6e28db50032010c1948d9f02ea05fc05a836b05c602cc0bd904e82ff0ca46cf80ed1b8e37146da8121010a01940bdc01909ea0a9c081816682eb0ca46cf8dc51b6a03b46e38b1d193905c61d3816682d305d40bd81b480a301441958438818f233c4758847044e238a028c2931f92047c1cd8fb902fe3ee41d283a1070e3f2408f8ad5027e08341cd805105361e840b380c7028e2004220817102d605a2063cfc9074a00640634051874a3f240d281851f720e841c3811f15aa04fc106839b0f42051c220880100a2024c0c3809d02d223c20c3c20d07363b4c0ad85350a8a03b40c481a5030d062677d83cd08ae17ec30087b0830f19d42f881fb1c9505a63f4822710f904fe7a8819d1df605a409f8537073610ec2a1817f83620cea0b4c1691ea2067477d80190c4a03b42a18bb70f7505a67a8819d1df6006421d9087041a0e6c07682af069205a42a083a50c1611a41e58f4d0c0207e426341699ea2067477d80190c4a03b43dd82f5090d04fe00c862501da04fc1d841638c460a32062c61b0c2a2a7a05dc039206902de802844f1635029e40b883d06f22012026c5c11bd500ce1518692802f00cc3fd832d06e6005c7e582012006178405b89ad139602ec4334017809a059c0198c9f1936005c1898168809b059c01c8033074205a423e804d0e1e19bc3a580a7193e17042018524814f0cb41d0803908fa01343878e8d07861fec3368ebd014e372c65085c103f618ac6a340a78cde1d2c2bb85250b8202dc1008c9e809b0cb41d087fb1946374474681df0cd60f0c73a8a4320da368c76680a7070900ce0b3817f074205a423e80930ff6061c38786690ce219bc335868b0ca61d2c73a80330f5e05ac0b184171726346c42e8dc3091e403c19085250942031428084ff0b7a13bc0888059009a1a5413081e4830f37440868dc682ff0c4c1d6417388f2148a0b4cdcf02ce05fc6c3816d02d205fc1968167007205cc1b18db082ff059c6e780390ff6375410081f9194a35240b58f4e82e705cc4708dd5016e2cc20b9cdcf02ce361c0b681698312051a0b3c17302d2059c6694179870e05fa0b4c17918f608147fa8ccf02d212140bc8c7b0402400c2f080b7138505a60bc8c7b1fea333c0b48e8c82f305e466d82f119b1060e2e3844482d30dcc0b4417f8a3e0eb20bccff500d2333a0b9cff5199d059e66c909f090a05dc0b38cd482d30ca466d8cd319a205a463d8cd119a62c7466c416999b207ec2698cc282cf147c2c78577065a28da0a9ce3b0b8638f20a3c92f02ce051c30d816902a6251c0e180f187aa045429982d701e2147c35780e30df622347db4169925e051c13a816782ce22820a9c939028e214c0a9894b125e01b4450827507ae0a2c4a64153925e01b40a388a104ea0e6c0a9416780da24e20a9c853129a187c4a284350d2d051e4a788fd123104fe17a87ba821b15dc01c870f164219bc223874b201d036e1d483ff073d035602b8370806f063c4314025815a0d1a00ac015003a10bc03740138396004a00fc66f08923ad200bc0390e1e19c432986690dde17a474984071d3100460a3805c801b175c00682b516820fd2006c51104820ad411d8017090a17540a9800d086e0dfc17d400d82a6144412082b5046e036c01b84850baa174430181d70ee63a5411d801f004a005c0068373027e203c0cf84231eaa0042006c00d0023144412082b5046e036c24285d50ba2180c11d80170ee62d0410085b303f203540368010801b144412082b5046e036c01b813f02a612142ea85d10c06075c3b98e950476007c0128017001a427c086413f8652112a086c29b101e067c21187df11f6109c09f810d0d6e3c7c79041538a22090415a82370476036c01b8485004a0a443b981d702a5036e2888241056a08ec11b860101b609b2008c1b119aa370c6a28dc7002232720a9c1f909821f520a7c1a31b6d003615f800c81ab0bec1d5400d8a22) (q (ReplayFast.packedGroup 6 0xd47f0862a810f024c043417b99da01dc78886710c8200d47508e0a81a315bc2ba857901a105a601a847902d207820aac155095505a63368ebd2092382a0b1c437034a10e20afc205192607f46a082031aee057c57d8d9482bf19c432080351632364a0adc917113209bc4894151914e235a0a6c7a1086e10e42f98a24828713940a1414b815a13947418f2c8287185c27d413d806a1e9207cc0f9125a0f942e6413b8a6e1f1415f881e82330de43ba405989e216d402c40678202019a04dc119013504e6272861d162904b609890651f9a33c2092c1430b360442091c48f091a34ba01ec03d0142163c51b403d80da048c70d803d08ce3d1c09190651c35048e0c78e51014238a472a811720da1cdc39f86c50ce641ac0bb8d3d072216fa08bc4791de9043e0b48424820b042c15c83ce81f32b7c35683f281ef0ae40a540f58232282a070c45904b903767cb8f348143290c05080b2818f0dec33140c588f23b1205cc61f018902de29b8162801b0034216402b805606aa054c3730649022e2c780dc810713cc09e406b8392045a010c8eb00d623a40418021119e23bc0a38f43108d008603588470116233c47488eb00420a6c42888ba80433c7401088ac8117233c03588eb010623bc3088093108e20a40458b0d1159022e049808b010623bc475884700d623a42e389591159022e049806b11d223ac45681bf108d01ae04188ef0136051c4678adf0d66192c7e1884700d6238c3c5877480d7026c0a3808311de233c1518847011601ac46d87a306fe02a42c7845b078a07bc28f85590e3e018c012825f067e239a054c8db0736239404188ef0136051c4678adf0d5601ac475861111da06c43d0854b115a139c06088cb055a08d2045c0a90116211a054c08311de026c0a388cf15be1aac20388e7041a239403588eb0c2223b40d887a10a96056446580c109ce22b2045c08311de026c0a388db119e2b7c35986e1080e239c47587a30c4e0c1c7bd8fb90116238c0cd84590ffe0cc41aa406b8136051c46d808311de1e8c05b88cf15be1acc35480a911c610dc21c85f10bea066c0cf812306da0cc41f988e707fa0d041ce806b03c502a61a888cf010623bc47588470f1602a205bc8db010623bc475837306fe211c47188cf0153184434b409b919e211c04d88ba814b0dfc7bb409b91d622b427382c5039e236c04188ef0c221e8c15c80a91196166c14f82b30d021aac0f3803b077a152404980a50146169406388c30736026a054c2b90f46053405480f7077a06040f983dc81530ae405181fb02a21d7a04dc55511c9020e45d801b8576006c748407f80320dcc01b8043120a0ddc194806d01f202cc4148fa304ea21ac4644037806e23f403f86ff104901fe037806d0b1e0e841d3856b00fe02cc71a8cf900c600e40f78e95117626e44de89bf177a2c840e2812d09160f0203fc07f00c607bc74a89bd11760f4c4dc407f80d23bbc0378db3065200640be8d9d0dfe12d441a83b50da60a547cf869701520494527407d874236ca037c58f007f1214802402fa03a0814037802f0b26020c70b8dad1ba236546a39065028e19a43368e7f1d7a080482b8d82805f164c0418105005e36e46d68da11a8e01f468e402f952600fc194809b031e00bc009878480df01bc2c98071010608041028ff50f3635046cb8d4b013a09f40f88e7f0cd204c2037c0f500de024c2c9807f016e04141b580e109ea2bb44408a550e8602b42f18e750172186c25340e1816e367424680e1074e07d415240e181c2059a05bc329016e063c7e580130f0a02cc00b8167021a24146de406f80de0ca47e588e1002602cc6ea810d02cd01be07a80b306a6368c2c9807f08e6347c08783a70466072c1d1858f06d601bc6dd410f802e059c6dd895307d503d607a83531b5d03d607a8329016e3f2c0c780130f0a163c00b8da708ca3e8a07ac1fb01ea369c082c233002d03d66a18f491b3503860708201003a02ec6db40e1895e00e452540d584020072043c1e70ef9018e1be88ba80c300f401a8caa806304ec0184025838e185427b8738803b009400e80378626163a012c037003a1bfc1bb801d006e163c1d0802506520662012c01d0b1e0e9c0bd81b2803b01a401b8063074e1f2c00e832d004a0ca41d1806100de37846f88de71bda12340af406f814e0a4c1bb4061820e3fb40c6402590f229ca00ec01d00c601a40308f9a803b018c1d387cb004a004c00e40258216270200ec03702b6010c03183a300b600743cc8069074e1f2c0308209004a3f147d3846e804b08241a782cf096e0b3c2f08a3f148a280c43b8a4d004a291a030c15b00c2041404381b90411018e01b804300c60ca402d81930742102403740638086018c06a82fa80c706cc01b832d00da05ec07a837700af1e340534037806e01b4031803705ea0ca4196804302b6043c09281ad034e015c0c983a1032214b429f8eef08aa1ecc070808f053104961b5836506dd043e0878037065a3ddc031832905ea010c0ad819303220b4c80e808f0779043e01b8063036603d40ad8043065a0ca407cc2f51eaa2a442f3839910c503d6194832d00d237a46fa8df70db2378a031c03705ea0ca4196804302b60e9c1d1806301ea03e433d8863101e13a4092810f155a023c6ab83bc824b00dc196832902b6010c07c83a705ea) (ReplayFast.packedGroup 6 0x374468f848f002e0e9c0508233194600d4590405f8376087a028c107135d00b6500802d00461de40168023210e051c0358a0f00a21bf43a886df0c92283430b838f0b6621bc50285e3015a1ffc7d980bd095e3caa028c06b141e283430b8051140e017c08a83d5025600b40119087028e0e3c2a5880310de1f947db8387010213645048145071228043bc8a050bc603b405684e505fe023c04d83e907da044204dcc4507ca3002047c4e5015a185c198808f1da6052c1f48b53093a0b2c6298ef7157d0206016802303363d4202fc02d0306008e500802d0102051c04d806b141e0144503811510de07045068a110c1e152c0168f7706e60dfc50280ad09ca269401681cf10de042c01189e7058e166c06081110c8a050402f80bc810328045068081134902263078599080e172c3bb87710ece00ec2778582810303b4508806b141e01440368021109202244b68051140e04541c7860f0a9621bc16580ab09ce04944f382ad017e04440408145022628240ac89d4817f16e42db8df2811301445038021022a01ac424838f141e183c2a5886f18a625b405584e7024a279c1568df7011216ec724408989ce21bc0558051140e008408a8849071e283c307854b000a044432c8161026901ae47e89a480a32804035802d1d2a0e1c56a82fd07362814028814710de083409f8a09142224b438686df06b62832028c06b005a2b547bb8f0f0bea17c421480f5039e04a450080ed00a2248418a83b1021604240aa81170816121c075406b805a21bc4b680ab00d6026c0e08a010736178c0c08645017d01ae506806b005a04fc500406b828e01ac2ad802d183a2692035c02d141e06344ea8a1112da139c0168599011219240c8806b14010646437838f023106361068a08830300b41068a09141a27541648fc1210e283c50882950a9a166401d8a0109ca01ae1cd8a04805b25b42b1886f14160724055818d141606044378a0d0316280478a802d0dc60d6c502830d00d5063632680be823f047c18686dc805b060417e8a0d10de02ac505802d00d728344378a0b0fce3c542ad83931f520e1c5048a1900d628420c5c0ab005906060368a0082a314dc31187c50bb9047656981508203040408e4127834e049a00fc4791e22007c79540ff86f603fc33041579fea004205ac54702ae060405a406f81da26ba016c37b005a3e4a022c0ed00de0e140348ff50089062620185150fa5061e42e83f71ca615ec72341858a3e07d4071858f2006270203ac07502cd060e21d80208303071c42a40198032068a0bec019094905ee00c837481e70064079416980321eea0aac019054d054e00c818a8293006413440fb803203ea046c019011904be00c8798823b00643dc41178032104a075c019025d03966808cbb02d6392206ecdad09ea36ba051c3a7002d012678980490cde112414340019fea32bc0008c7f01ba000463f8caf014632dc38780e5195a19c432980eb0192323428d80c30cde1a6464c857b04f2034612884bf0471028e0008c7f01460342000ccab074e32dc0008cab002203b465a847503b619bc3a58ed5074632b2051c0a3195503460688caf01bb04cc64c40d19fbe11cc65940a381960e84656408b838e02ac1ec4087891a123c693406f81da2412030c06d00dd017623e8184809b11f408b40498b86157a005cff5000500060088001000603b402483a7001601346f840499bde0e9c00540118002000c00883a7009201740308deb195217044708dee80c3002c2e288e1196101760248011074e024c00e85c51c6636dc1d1857b0449012600883a71be201a4005401180923f4c1d385e103ea163c526400b8f56054a000c00300020e9c0058d350b1e34cc2bb8d17138208fc6878505077234ca005c3a70016080c030823f00ba39046de804704a60e8c0088e3080bb08fc23980870a06141402e408783ea4032030c00b00c215dc1d3818680c30e9c0fa83a7001608044268cb680bb0e8c6b2400b874e38fc23e8db903ea022c11f8d691fb6094c3ad87630d0e19cc7318e968003000c00083a71c71000628f8001047e022a000c2010016000401a8c991912323465982531cc619dc248400b9ace11f40f086691c6a34c400580b28007000c6a681fb03f201847028fa704fa017465580a3010e3762051c0451c1e000c6a681fb19563c4433786a703f20aa46ec405d800635340fc804500ba383a030c0451c1e000c6a681fb1956034c7054045800607f46a640038006383c02282031bb101160228cab1c1a04c403086710c82247a043c16f1c15011600182051c1d000e2588045010e376470681310cd239fc0f880030306382a043c04508f2080465580611db501766ec85c71c15011623c827d010e32ac0bd8169008a017470390030ee501767088ced0e1e19bc3a58154808b05a47088d8d02f609f425884791772035c0228f9501be08f411f82d909fa376414285c300ba13b4334866d1d7a03447fe404582f6035c0438cab008a05a413e817d1612052405188f3023a03720bece1100ba19bc3a5823f1bb2170c6c68e11063638220b4c17b04fa2d046768087195605a40be816d1c1505f60bd827d168233b4706906b0ce2194c07487891c1105ee0438cab1aba09fc0b4c2011bb1034618880d0810f09f40b48e111e2219c433686411d7a021c0bd824500ee)))) (q (q (ReplayFast.packedGroup 6 0x124410a402f8426084405881e48057218441289a5151e0de41b989af136e0e6c0158fed10c900ae4d78a8f1382007c4e18249028e20dc1bc89b7073626e456f86af0ece1acc354854b0d5601bc0e382c506e600ac07c8df7137608041608fc51fda0364072402b89ea13c407e401f8876007c2a18537036200ac09f8779003e14dc2a1851f0876421c2d98147005a00844dc8533022a29cc441832314ad00ae00f8543135d007e00f806f1ed2007c31282bb01da0e040348b3701de0b9c230867501b6067425e401f8c4a19d40cf801f0bb216842d185e115a2250c146843b210e08040fc802b073e063c017402b8c4a19d40cf819d03363da477383cd062e0c64015835d02d2024431c82f9090d00be1b8834d03520abc1d6401f8c4a17642d0828d1ed20e0409f839f064e0bd40be401d808a1972006c01301da0034050802f007200cc19681d3006a0ca401b8e4f003a007c0fd8d4f09621c3c3368ebd1da2035200fc01301da0284194832d03a600dc727856f0aea31340c4870f003e19c42e180590f5e1ad4791802c803b012400e868d03f2353a01bc57909ea040c7124035802600342bf80ed00660ca42bd8e27005e00e40268175061e030c06580c90cd2390c023868b0a3634ec0688666806700cc2bd857f1fea3862019c69f0af22342006c01301da0034019869f13f62c8476c830f088e19bc3e78d38806700342c789c1049e0ca40188cff1c9e080465c81951c8d00c624982a4801b00340bb801302fe00340bb858f1382092c10b824f01da341c03689c1040207e415c8c81198e047400f80770502170435081d8801b004c099803901da01342c783b1065a0ca400681e10ce219bc32987070e9603a41f084291f4638fc13d80330a490036006810d024500be0b3817700ea15ec67f40199c0607fc69540178362026413b401584ea0082009cff5000d003601c857f1641001e000800702ba00bc649800d02ce05ac6c9400d800203340af8d97000e05740178c931b2605bc6bb81f91a8212c47538f2b0cd217042038e7f0dde36644cd827d074a2d046c7905f1aa5001e000800d002a324c1008d7703f635040af8d97019a36546c985c704ca354c68a8017000e02146c4801302ce081c5f083eb04fa363c33484b301bd004e06b875f0025005e6bb8d971b26171c6c58e8b0e9219cc09840158002364c00a81f91aee0004006815f1b2e171c01a8373019a36547538b690ce219bc33686410d4e3af404f844d00e613cc7cf82aa802b00d40af8d971e9e3502006c0011b2a00340018a3509ea057c6cb400d800636540768d9709ea033468a826305e21cec6498ebd03f603146a04001807a0054000800d00fe15ac0598fed031e058c02b400d807a00540068069002e037451a832900d2037453983c506d21bfc1bb4017807a005400b801900fe1bfc539401989ea34746508f110cd21b1401b888306f207fc51b83291b41005e01e84790086407404280a902020d440c7801709ea368468e904303fd005e01b8a72801b003400c8ca1002e374c0f680d4802f003400c8ca108f2005c7458dcb0b8e035200cc4790279005e23c87490ce6026a006c4f5032e2bb2000cdb9002e000400883291b3a123415280e31b7202cc2bb879e8003369c25782dd1b7211b45c280b302ce00e400081df0cd200342bb85710afa07d41d08db3007e0ca46ce848d02061cac27786ef0d8a00e425780cb076a142403d838d0612111402583ef00a602240b28078801b36e40b380391b4e077c3358e7508da41b46ce8329007e36f41668db6800300340b9800102ce00640c28dbc8033059c01c8db908da01441f5400d82ce36e4236856b03ea12146db80bb003a00345508d54802f36e423680171b7a36dc00c8167007201041f5803100a30144065807c80a336e4338866b0ca639d4073906d0256063c6ce403182ce15ac2428aa11aaa00c4006801c80830574090814e806305b45f0807c80331e7400bcdb908da02cc2bb8db70b823cfa00ac03d065a028c23c8017006208cc02180690166163c020825b002a427c1d18451003204bc1a6834b16a223741f181271f8a0d442148f5b021e08fc2108ea70cd219c4337866b0d8a1c5c3a58e7500aa01448378dca80ab34840ff8da480a315dc83685268083005c01e8233014601046508c85194a325c64f848f043a0e8c64d404180d200f405980a308f20dcc78886690cd63a0473a80511b96061c6d5804120da05cc067805f06710146788866d1d7a19bc3a580d3087a36c42e08336807b01ac0348dbb1ba202cc0288daf00aa01c402d818f00c2059c086803d090a06dc7468dcd0eca0a74651406180d20e9c030801501e602844e0407180d2347c6d180691ba211cc0408485074e0e8474681671b82373465180cb02d60eea02ac06500d20ca46d18dd100a236bc0218d1f01020e9c0b3803900aa0d440ff904b0d9d01560b380391b46347c02a82db01660e840468dc109820e4406580710c5d02060348dd1016611cc01e80a1021a41b40b387370d8a0e44040405180d602f40348dd100d602cc047818f007e00f4086805102cd023e0348d1f1b7637446d1882f0d9e1b1433987370b5a028404781de817b01a46e88d1f1b7611cc1948da3105e1b3c36286730e6e16b4050809b83ba023e01c817081030e8c6e0406b80d2) (q (ReplayFast.packedGroup 5 0x4da01cc03512fd008e011898a8037006c011403591fa0012011c035004500de07181788047008c4c7401b8036001201ac02312e200d44c6837b0d0a22d40368a38806b0014011885b08520072011c85912fe25f401a85b3004500d61bd80350d0a008201ac03501ee001201ac0351222242c484890f06f61a140368896806b25f47a1802c806725dc1cd8974805f186405c8405144500ae44988571122091c219402784960012004c2e5039e05ec7e48f77062a0c641c04005934a009c4df861f10c200bc0048005003e19f47b2882b04de07bc0d04027805e009c415833b000a26bc013802f025626fc019882b13821abc3b386ab00de187c01582c506fe0e6c4dc88650a66152c2c380831c6d009e4df802f025626bc0028f7b004e26da017c02f138200847ff8004805f00bc4df80330056186c00489af058a2184002801f137220dc0a3839b041a3c8c4db89bb0d5613942cc8407004a318c2b6803a8067001400f89c2805f001400f89c3004200240a38005135e26fc015854b0c360b1443082a315be1acc35586b10fae1b843a88fed06fe26dc05684e50506089c0a1803b099a132c04a85970b321992004c9af000a0294004400f838e03c2004c005003e270c4db8615001221840e389bf001e3d92013c005052e07bc03140098536001400f82a1000a073c78785f10011003e359864b023100261d78ef0800b21844df802b137a2694013802f13821a1400282bf0012024c019806711550026486800e800b00bc4e08005137e00ac4d289bd0d0a002432889690066051c01089b7135e05bc1d9811f045d00ce30e84e70156031c08d80ff0c9615fc3aa874c801326944df802b137a00244b4402f804e26944df89bd008a054409d8034800b0d441c180270b6626944de81c9137e00ac002815d009e04ec00189c1006600bc09c83b705c1001601389a5137e26f4022800502a200d605b829b0ca22b9a002c9bf0056139401385b3134a26f40e489c100660a24145863f0e3a1c8c394872504e2126c33f87510d6a25a40a382d1000900ce4de89bf005626944e080ad039200cc28b875304e20bf44ca8ad5045d00ce056857f0b9100be056861d023603fc2bf82c2801300247704027934a26f44df80271e86270a013c02700da26ba013c02712d226fc4d2867d0d66192c01586b6804f26f44df8033120e248c44c815b005e0f4c396891b1efa009a019c035053600ca01ac9a5137a07244df802b1e421acc32586b712d100ce4d2802103620c7c271402f937e26f40c5890680131c8c32486b6800b187427382b1118212742b98005095a135c3a08e7f0d1600bc0f88009015e) (ReplayFast.packedGroup 4 0x2e0404c809d0ebe03840a98149014e09047a04017800e01b4003801711fa004c00d8f5517021e8200dc329065a004c00cc07f002a006a00bc01707060d44003832b025a19c436086690d8a03b470b801305d6003e00788a50afe006200bc00711fa005c0064015802a00b200bc32f01da004c5db85351fea000c1bb87a1002e0c340a980e10ebd003e0078018801700b40108ff504de002a00dc0311c69002e096866f0d32003c13c8e13026633c2003c00b000e006c00988fd0b5d006e0e88f6e800f23f47fa8b5f000d003e04382a48017002c02187eb200624141c289370016401423581db0cd21a2c02187eb20ba093c05a82bb055a0a6c013845305d2000448283850012006c09588fd001d006e02190511656063c11e8251012e24d470e86671a61002e1c289050015003e01781f504f60b5435987250c961adc0154009805a0024010806d12e50026004800f003e2602007c035000a002400e8022801300d400d897b038625f430f8859006e002456f82a3080e051435786b3004a17fc32b864b0d52003c13a8973167e0464019400f880e16640a2805d07e1002601a897f12fa2164002861f04ea051c08582b90012003c4bb4037806e25e40028105028d00de4bc820d15be1abc37d8657038600e413a897707aa14cc08a8fb7006e))) (q (ReplayFast.packedGroup 2 0x1940228e1703b619a4362800701f623f45d68ff50f42000c195838306a2003a001cb81065e000c0708377029208a40a9400b800e0e144828156800f001c00b800b11fa0cb47f6814d0025002e003806d000e004c006832b002a002a006c007065e23f400b80ed002600345db8f770a6a3fd400187a10052) (q (ReplayFast.packedGroup 1 0x42c0168015052a220c22f808a800723f4009814d0003000c00382e900160cb41d3858f0002063c3d08b811eaa0062005c385120a0042001c00b0026) (ReplayFast.packedGroup 0 0x28007020e000c1b988fd0012004c000801f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21621 : (runProg 6 (evenMask 217) (s21621,get4 s21621 0) p21621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h68 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s21621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2347,(R Z6609 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z7736 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1454,(R Z5829 u120 120),Z1454,Z1454⟩,⟨(R u113 Z2572 113),(R Z6898 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3538⟩,⟨⟨(R u106 Z498 106),(R Z5051 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1783,Z6166,Z1783,Z1783⟩,⟨(R u49 Z2917 49),(R Z7165 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3726⟩,⟨⟨Z718,(R (R (R Z5480 u38 38) u87 87) u102 102),Z718,Z718⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z6456 u92 92),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3092,(R (R Z7639 u92 92) u110 110),Z3092,Z3092⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4678,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5747 u96 96) u120 120),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6640 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7785,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4912 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1510,(R Z5890 u83 83),Z1510,Z1510⟩,⟨(R Z2669 u20 20),(R (R Z6979 u92 92) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3595⟩,⟨⟨(R u79 Z550 79),(R (R Z5112 u26 26) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,(R Z6266 u83 83),Z1814,Z1814⟩,⟨(R Z2986 u42 42),(R (R Z7342 u83 83) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5523 u26 26) u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z2170 106),Z6495,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3151 127),(R (R Z7657 u92 92) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4737 u26 26) u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1321,(R Z5774 u36 36),Z1321,Z1321⟩,⟨(R u49 Z2510 49),Z6670,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z7832,Z3378,Z3378⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4977 u26 26),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R Z1549 u96 96),(R Z6082 u108 108),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2743 113),(R Z7067 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨Z618,(R Z5155 u36 36),Z618,Z618⟩,⟨Z1912,Z6300,Z1912,Z1912⟩,⟨(R u106 Z3008 106),(R Z7424 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3810⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5557 u26 26) u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2214,Z6547,Z2214,Z2214⟩,⟨Z3194,(R Z7676 u92 92),Z3194,Z3194⟩,Z4172⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R (R (R Z4817 u26 26) u38 38) u72 72) u102 102),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1364,(R (R Z5805 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R (R Z6691 u110 110) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨Z455,(R Z5019 u36 36),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),Z7121,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3686⟩,⟨⟨Z677,(R Z5191 u120 120),Z677,Z677⟩,⟨Z2007,Z6348,Z2007,Z2007⟩,⟨(R u127 Z3057 127),Z7604,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3848⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z5645,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6568,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3228 u110 110),Z7698,(R Z3228 u110 110),(R Z3228 u110 110)⟩,(R Z4408 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4542 u96 96) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2364,(R Z6615 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7749 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4881 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1465,Z5833,Z1465,Z1465⟩,⟨Z2594,(R Z6925 u83 83),Z2594,Z2594⟩,Z3555⟩,⟨⟨(R u106 Z503 106),(R (R Z5091 u87 87) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1789 u36 36),(R Z6242 u83 83),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2929 49),(R Z7171 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3733⟩,⟨⟨(R Z722 u110 110),(R Z5504 u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2095,(R Z6467 u92 92),Z2095,Z2095⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7643 u92 92),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1265,(R (R Z5751 u96 96) u120 120),Z1265,Z1265⟩,⟨Z2454,Z6647,Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),Z7796,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z300,Z4920,Z300,Z300⟩,⟨(R (R Z1525 u22 22) u26 26),Z6032,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6985,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3613⟩,⟨⟨(R u79 Z557 79),(R (R Z5129 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u68 Z1848 68),(R (R Z6274 u83 83) u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7357 u83 83) u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R (R Z5538 u26 26) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6520 u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),(R (R Z7662 u92 92) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4745 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5783 u36 36) u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u49 Z2518 49),(R (R Z6675 u108 108) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R (R Z7844 u108 108) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z414 1),(R Z4991 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z7081,Z2753,Z2753⟩,Z3645⟩,⟨⟨(R u79 Z645 79),(R (R Z5160 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1919 u102 102),Z6312,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,(R Z7433 u92 92),Z3018,Z3018⟩,Z3817⟩,⟨⟨(R u15 Z767 15),(R (R Z5581 u26 26) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2237 u108 108),(R Z6552 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3199,(R (R Z7681 u92 92) u108 108),Z3199,Z3199⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4827 u72 72) u96 96),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5809 u38 38) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u113 Z2540 113),(R Z6699 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5025 u38 38) u102 102),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1712,Z6143,Z1712,Z1712⟩,⟨(R u127 Z2846 127),Z7126,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3691⟩,⟨⟨Z688,(R (R (R (R Z5422 u26 26) u38 38) u87 87) u102 102),Z688,Z688⟩,⟨Z2024,Z6412,Z2024,Z2024⟩,⟨Z3068,(R Z7615 u116 116),Z3068,Z3068⟩,Z3861⟩,⟨⟨Z1037,(R Z5655 u96 96),Z1037,Z1037⟩,⟨Z2303,Z6579,Z2303,Z2303⟩,⟨(R u63 Z3239 63),(R Z7713 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4598 u38 38) u102 102),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1151 u24 24),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2372 u38 38),Z6623,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z7753,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z244,(R Z4899 u72 72),Z244,Z244⟩,⟨Z1479,Z5856,Z1479,Z1479⟩,⟨(R u49 Z2609 49),(R Z6971 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3575⟩,⟨⟨Z512,(R Z5100 u87 87),Z512,Z512⟩,⟨Z1798,(R Z6250 u83 83),Z1798,Z1798⟩,⟨(R u113 Z2947 113),(R Z7331 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3742⟩,⟨⟨(R u15 Z730 15),(R Z5509 u26 26),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2108 u42 42),(R (R Z6476 u92 92) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z7647 u92 92) u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨Z35,Z4708,Z35,Z35⟩,⟨Z1277,(R (R (R Z5756 u36 36) u38 38) u102 102),Z1277,Z1277⟩,⟨Z2477,(R Z6655 u108 108),Z2477,Z2477⟩,⟨Z3320,Z7822,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z317 15),(R Z4962 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1533,Z6059,Z1533,Z1533⟩,⟨(R u49 Z2707 49),(R Z7018 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩,⟨⟨Z577,(R Z5140 u96 96),Z577,Z577⟩,⟨Z1871,(R (R Z6282 u83 83) u116 116),Z1871,Z1871⟩,⟨(R u106 Z2997 106),(R (R Z7378 u83 83) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3771⟩,⟨⟨(R u79 Z753 79),(R (R Z5543 u26 26) u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6535,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R Z7666 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4757 u72 72) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,(R (R Z5791 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7848 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z426 1),(R Z5006 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1619,(R Z6106 u83 83),Z1619,Z1619⟩,⟨(R Z2775 u22 22),(R Z7109 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3661⟩,⟨⟨(R u79 Z656 79),(R (R Z5164 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,Z6328,Z1977,Z1977⟩,⟨(R u63 Z3031 63),(R Z7567 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3829⟩,⟨⟨(R u79 Z791 79),Z5596,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2248,(R Z6558 u116 116),Z2248,Z2248⟩,⟨Z3210,(R (R Z7685 u92 92) u116 116),Z3210,Z3210⟩,(R (R Z4378 u26 26) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z4855 u72 72) u96 96),Z194,Z194⟩,⟨Z1401,(R (R Z5813 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z6706 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨Z486,Z5031,Z486,Z486⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6151 u108 108),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2862,(R Z7134 u116 116),Z2862,Z2862⟩,Z3699⟩,⟨⟨Z694,(R (R Z5463 u87 87) u96 96),Z694,Z694⟩,⟨Z2029,(R Z6440 u116 116),Z2029,Z2029⟩,⟨Z3079,(R Z7629 u110 110),Z3079,Z3079⟩,Z3873⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5676 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2318,(R Z6591 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z7717,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4616 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1247,(R Z5731 u96 96),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6631,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7767 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4907 u26 26),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1497,Z5865,Z1497,Z1497⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6975 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3585⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5106 u26 26) u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1809,(R Z6256 u83 83),Z1809,Z1809⟩,⟨(R u113 Z2956 113),(R (R (R Z7338 u83 83) u92 92) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3749⟩,⟨⟨(R u15 Z741 15),(R (R Z5518 u26 26) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2113 106),(R Z6490 u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),(R Z7651 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4066 u26 26)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4720,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1285,(R (R (R Z5760 u36 36) u38 38) u102 102),Z1285,Z1285⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6663 u116 116),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3325,(R Z7826 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4968 u26 26) u96 96),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u86 Z1543 86),Z6071,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2731 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩,⟨⟨(R Z590 u4 4),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1894 u38 38),(R Z6288 u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3004,(R (R Z7391 u83 83) u108 108),Z3004,Z3004⟩,Z3794⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5553 u26 26) u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2197,Z6541,Z2197,Z2197⟩,⟨Z3186,(R (R Z7670 u92 92) u116 116),Z3186,Z3186⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1350,(R (R Z5795 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u113 Z2530 113),(R Z6684 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437⟩,⟨⟨(R u65 Z441 65),(R Z5011 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6128,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7115 u92 92) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3668⟩,⟨⟨(R u79 Z660 79),Z5170,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2001,(R Z6336 u110 110),Z2001,Z2001⟩,⟨(R u127 Z3049 127),(R Z7577 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3837⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5605 u96 96) u120 120),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6563,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3224 u110 110),Z7690,(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4398 u26 26)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5823,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6712,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3517⟩,⟨⟨(R u106 Z492 106),Z5043,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u106 Z1758 106),(R Z6159 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2883 u24 24),(R Z7153 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3706⟩,⟨⟨Z708,(R (R (R Z5476 u38 38) u87 87) u102 102),Z708,Z708⟩,⟨Z2040,Z6447,Z2040,Z2040⟩,⟨Z3086,(R Z7635 u92 92),Z3086,Z3086⟩,Z3878⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z5683,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2342 u110 110),Z6603,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7726 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5715 u36 36) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2351,(R Z6610 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7738 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1455,Z5830,Z1455,Z1455⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3540⟩,⟨⟨Z499,Z5052,Z499,Z499⟩,⟨(R Z1786 u36 36),Z6167,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7166 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3727⟩,⟨⟨(R Z719 u110 110),(R Z5487 u87 87),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6459 u92 92),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3093,(R (R Z7640 u92 92) u116 116),Z3093,Z3093⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5748 u96 96),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6642 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7788 u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4915,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1516,Z5915,Z1516,Z1516⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6980 u92 92),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3598⟩,⟨⟨(R u79 Z551 79),(R Z5114 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R Z6268 u83 83),Z1815,Z1815⟩,⟨(R Z2987 u26 26),(R Z7343 u83 83),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3761⟩,⟨⟨(R u79 Z746 79),(R Z5531 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z2171 106),Z6503,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3152 127),(R Z7658 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4086 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4738 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1324,(R Z5775 u36 36),Z1324,Z1324⟩,⟨(R u49 Z2511 49),Z6671,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7841 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z406,(R (R Z4982 u38 38) u102 102),Z406,Z406⟩,⟨Z1553,(R Z6083 u108 108),Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R Z7070 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),(R Z5156 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1913,Z6307,Z1913,Z1913⟩,⟨(R u106 Z3010 106),(R Z7426 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3811⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5558 u26 26) u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨Z3195,(R (R (R Z7678 u92 92) u108 108) u110 110),Z3195,Z3195⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4820 u26 26) u72 72),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1366,(R (R Z5806 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R (R Z6692 u110 110) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3462⟩,⟨⟨Z459,(R (R Z5021 u38 38) u102 102),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7123 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3688⟩,⟨⟨Z682,Z5192,Z682,Z682⟩,⟨Z2010,Z6407,Z2010,Z2010⟩,⟨(R u127 Z3061 127),Z7611,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3849⟩,⟨⟨Z934,Z5648,Z934,Z934⟩,⟨Z2295,Z6571,Z2295,Z2295⟩,⟨(R Z3229 u110 110),(R Z7700 u108 108),(R Z3229 u110 110),(R Z3229 u110 110)⟩,(R (R Z4410 u26 26) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4548 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1141,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1141,Z1141⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6616 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3263 127),(R Z7750 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4890 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,(R Z5835 u120 120),Z1470,Z1470⟩,⟨(R u49 Z2596 49),(R Z6959 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3557⟩,⟨⟨(R u106 Z504 106),(R (R Z5092 u36 36) u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1791,(R Z6244 u83 83),Z1791,Z1791⟩,⟨(R u49 Z2932 49),Z7172,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3735⟩,⟨⟨(R Z723 u110 110),(R Z5505 u87 87),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z2104 u42 42),(R (R Z6473 u92 92) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7644 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1267,(R Z5752 u96 96),Z1267,Z1267⟩,⟨Z2465,Z6651,Z2465,Z2465⟩,⟨Z3317,(R Z7798 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4952 u26 26) u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6038 u83 83),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2700,Z6994,Z2700,Z2700⟩,Z3614⟩,⟨⟨Z565,(R Z5135 u120 120),Z565,Z565⟩,⟨(R u68 Z1851 68),(R (R Z6276 u83 83) u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7359 u83 83) u116 116),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R (R Z5540 u26 26) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6523 u116 116),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z7663 u92 92) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4106⟩⟩,⟨⟨⟨Z88,(R Z4747 u72 72),Z88,Z88⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5784 u36 36),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u49 Z2521 49),(R (R Z6676 u108 108) u110 110),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R (R Z7845 u108 108) u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4993 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,Z7106,Z2755,Z2755⟩,Z3647⟩,⟨⟨(R u79 Z646 79),(R (R Z5161 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1920 u102 102),Z6316,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3024 63),Z7445,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3823⟩,⟨⟨(R u15 Z768 15),(R (R Z5585 u26 26) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2238 u108 108),(R Z6554 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,(R (R (R Z7682 u92 92) u110 110) u116 116),Z3200,Z3200⟩,(R (R (R Z4334 u38 38) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4836 u72 72),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1390 u92 92),(R (R Z5810 u38 38) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2541,(R Z6700 u110 110),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5026 u38 38) u102 102) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6144,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3692⟩,⟨⟨Z689,(R (R Z5427 u26 26) u87 87),Z689,Z689⟩,⟨Z2025,Z6423,Z2025,Z2025⟩,⟨Z3071,Z7617,Z3071,Z3071⟩,Z3864⟩,⟨⟨Z1038,(R (R Z5660 u96 96) u120 120),Z1038,Z1038⟩,⟨Z2304,(R Z6583 u108 108),Z2304,Z2304⟩,⟨(R u63 Z3242 63),(R Z7714 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4434 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4602 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),(R Z5726 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6624,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z7760 u108 108) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z247,(R (R Z4901 u72 72) u120 120),Z247,Z247⟩,⟨Z1494,(R Z5857 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2610 49),(R Z6972 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨(R u15 Z518 15),(R Z5102 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1799,(R Z6251 u83 83),Z1799,Z1799⟩,⟨(R u113 Z2952 113),(R (R Z7332 u83 83) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3745⟩,⟨⟨(R u15 Z731 15),(R (R Z5510 u26 26) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2109,(R (R Z6477 u92 92) u110 110),Z2109,Z2109⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z7648 u92 92) u110 110),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4710 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,(R (R (R Z5757 u36 36) u38 38) u102 102),Z1280,Z1280⟩,⟨Z2478,(R Z6656 u108 108),Z2478,Z2478⟩,⟨Z3321,(R (R Z7823 u108 108) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z341 79),(R Z4964 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u86 Z1534 86),Z6062,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2718 49),(R Z7019 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3618⟩,⟨⟨Z581,(R Z5144 u96 96),Z581,Z581⟩,⟨Z1885,(R (R Z6283 u83 83) u116 116),Z1885,Z1885⟩,⟨Z2998,(R (R Z7380 u83 83) u116 116),Z2998,Z2998⟩,Z3773⟩,⟨⟨(R u79 Z754 79),(R (R Z5545 u26 26) u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨Z3177,(R Z7667 u92 92),Z3177,Z3177⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R (R Z5792 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2527 113),(R Z6681 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R (R Z7850 u110 110) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z434 65),(R Z5008 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,(R Z6108 u83 83),Z1629,Z1629⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7111 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3663⟩,⟨⟨(R u79 Z657 79),Z5166,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1978,(R Z6329 u108 108),Z1978,Z1978⟩,⟨(R u63 Z3036 63),(R Z7568 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3830⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5597,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2249,(R Z6559 u116 116),Z2249,Z2249⟩,⟨Z3214,(R (R Z7686 u92 92) u116 116),Z3214,Z3214⟩,(R (R Z4382 u26 26) u36 36)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4857 u72 72) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,(R (R (R Z5814 u38 38) u102 102) u120 120),Z1404,Z1404⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6707 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3496⟩,⟨⟨Z488,Z5032,Z488,Z488⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6152 u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2870,Z7136,Z2870,Z2870⟩,Z3701⟩,⟨⟨Z702,(R (R (R (R Z5464 u36 36) u38 38) u87 87) u102 102),Z702,Z702⟩,⟨Z2030,Z6444,Z2030,Z2030⟩,⟨Z3080,(R Z7631 u116 116),Z3080,Z3080⟩,Z3874⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2319,(R Z6592 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R (R Z7723 u108 108) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4474 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4618 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1248,(R Z5738 u96 96),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6635 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7768,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4909,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1500,Z5868,Z1500,Z1500⟩,⟨Z2652,(R Z6976 u92 92),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u79 Z543 79),(R Z5109 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1810,(R Z6258 u83 83),Z1810,Z1810⟩,⟨(R u113 Z2958 113),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3756⟩,⟨⟨(R u79 Z742 79),(R Z5519 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2115 106),(R Z6491 u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),(R Z7652 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4068 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4722 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1286,(R Z5762 u36 36),Z1286,Z1286⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6664 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3326,(R Z7828 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R (R (R Z4970 u26 26) u38 38) u102 102),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u86 Z1544 86),Z6075,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2732 113),(R Z7029 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3633⟩,⟨⟨(R u68 Z593 68),(R Z5151 u36 36),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1896 u38 38),(R Z6290 u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z3005 106),(R (R Z7396 u83 83) u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3795⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5554 u26 26) u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2198,Z6543,Z2198,Z2198⟩,⟨Z3187,(R Z7671 u92 92),Z3187,Z3187⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4812 u72 72) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1355,(R (R Z5802 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u113 Z2532 113),(R Z6686 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5012 u36 36) u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2788 86),(R Z7116 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3670⟩,⟨⟨Z669,Z5178,Z669,Z669⟩,⟨Z2002,(R Z6339 u116 116),Z2002,Z2002⟩,⟨(R u127 Z3050 127),Z7578,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3842⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z5607 u96 96),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6564,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3225,Z7691,Z3225,Z3225⟩,(R Z4400 u26 26)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5824,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2549 49),(R Z6889 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u106 Z495 106),(R Z5044 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1761 u102 102),(R Z6160 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2884 u24 24),(R Z7154 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3719⟩,⟨⟨Z709,(R (R (R Z5477 u38 38) u87 87) u102 102),Z709,Z709⟩,⟨Z2050,(R Z6451 u92 92),Z2050,Z2050⟩,⟨Z3087,(R Z7636 u92 92),Z3087,Z3087⟩,Z3879⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5686,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2343 u110 110),Z6604,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3253 127),(R (R Z7727 u110 110) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2352,(R Z6611 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3259 127),Z7741,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1456,Z5831,Z1456,Z1456⟩,⟨(R u113 Z2575 113),(R (R Z6920 u83 83) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3542⟩,⟨⟨(R u106 Z500 106),(R Z5054 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1787 u36 36),Z6168,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7169 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩,⟨⟨(R Z720 u110 110),(R Z5495 u87 87),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6465 u92 92),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3094,(R Z7641 u92 92),Z3094,Z3094⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4682 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1262,(R Z5749 u96 96),Z1262,Z1262⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6643 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7790 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4917,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5935 u108 108),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6981 u92 92),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3601⟩,⟨⟨(R u79 Z555 79),Z5115,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,(R Z6270 u83 83),Z1817,Z1817⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7351 u83 83),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2172 106),Z6507,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3153 127),(R Z7659 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4740 u72 72) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1333,(R Z5777 u36 36),Z1333,Z1333⟩,⟨(R u49 Z2514 49),(R (R Z6673 u108 108) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z7842,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z408 1),Z4987,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6087 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7071,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩,⟨⟨(R u15 Z622 15),(R (R Z5157 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1917,Z6310,Z1917,Z1917⟩,⟨(R u106 Z3011 106),(R (R Z7429 u92 92) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3813⟩,⟨⟨(R u15 Z765 15),(R Z5573 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2230,(R Z6550 u108 108),Z2230,Z2230⟩,⟨Z3196,(R (R (R Z7679 u92 92) u108 108) u116 116),Z3196,Z3196⟩,Z4176⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4822 u26 26) u72 72),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1383,(R (R Z5807 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u113 Z2537 113),(R Z6695 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R Z480 u26 26),(R (R Z5023 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6139,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7124 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩,⟨⟨Z683,(R (R Z5418 u26 26) u87 87),Z683,Z683⟩,⟨Z2015,Z6410,Z2015,Z2015⟩,⟨(R u127 Z3062 127),Z7612,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3854⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5650 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2300,Z6572,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z7707 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4418 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4555 u36 36) u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1142,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z1142,Z1142⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6619 u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3264,(R Z7751 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z238 65),(R Z4892 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1471,Z5853,Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6964,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u106 Z505 106),(R Z5094 u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1796,(R (R Z6246 u83 83) u92 92),Z1796,Z1796⟩,⟨Z2935,(R Z7321 u83 83),Z2935,Z2935⟩,Z3738⟩,⟨⟨(R u15 Z726 15),(R (R Z5507 u87 87) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2105 u42 42),(R (R Z6474 u92 92) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7645 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R (R Z3994 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1268,(R (R (R Z5753 u36 36) u38 38) u102 102),Z1268,Z1268⟩,⟨Z2466,Z6652,Z2466,Z2466⟩,⟨Z3318,(R Z7818 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4957 u38 38) u87 87) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 Z1531 86),(R Z6040 u83 83),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2705 49),Z7016,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3615⟩,⟨⟨Z568,Z5136,Z568,Z568⟩,⟨(R u68 Z1857 68),(R (R Z6278 u83 83) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u106 Z2994 106),(R (R Z7365 u83 83) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3767⟩,⟨⟨(R u79 Z751 79),(R (R Z5541 u26 26) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6524 u116 116),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z7664 u92 92) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4749 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1339 u82 82),(R Z5788 u36 36),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6677 u108 108) u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3399,(R (R Z7846 u108 108) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z420 1),Z5001,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,(R Z7107 u92 92),Z2764,Z2764⟩,Z3649⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1922 u102 102),Z6320,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3025 63),Z7446,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3826⟩,⟨⟨(R u79 Z785 79),(R Z5587 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2240 u108 108),(R Z6555 u110 110),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R (R Z7683 u92 92) u110 110),Z3201,Z3201⟩,(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4838 u72 72) u96 96),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5811 u38 38) u102 102) u120 120),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2542 49),(R Z6703 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5027 u38 38) u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6148,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7130,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3696⟩,⟨⟨Z690,(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),Z690,Z690⟩,⟨Z2027,(R Z6430 u108 108),Z2027,Z2027⟩,⟨Z3073,Z7622,Z3073,Z3073⟩,Z3866⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z5661 u96 96),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2312,(R Z6587 u110 110),Z2312,Z2312⟩,⟨(R u63 Z3244 63),(R Z7715 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4606 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),(R Z5727 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6627,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7762 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z249,(R Z4903 u72 72),Z249,Z249⟩,⟨Z1495,(R Z5860 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z6973 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨(R u15 Z519 15),(R Z5103 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1800,(R Z6254 u83 83),Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R (R Z7333 u83 83) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3746⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5512 u26 26) u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2110 106),(R (R Z6482 u92 92) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R (R Z7649 u92 92) u116 116),Z3124,Z3124⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4714,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1282,(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),Z1282,Z1282⟩,⟨Z2479,(R Z6659 u110 110),Z2479,Z2479⟩,⟨Z3322,(R (R Z7824 u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z344 79),(R Z4965 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1535 86),Z6063,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2719 49),Z7020,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R Z587 u4 4),(R (R Z5145 u96 96) u120 120),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1892 u38 38),(R Z6286 u83 83),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u106 Z3001 106),(R Z7382 u83 83),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3774⟩,⟨⟨(R u79 Z757 79),(R (R Z5547 u26 26) u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2191,Z6539,Z2191,Z2191⟩,⟨Z3182,(R (R Z7668 u92 92) u108 108),Z3182,Z3182⟩,(R Z4134 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4764 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1344,Z1344⟩,⟨(R u113 Z2528 113),(R Z6682 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7852 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5009 u96 96) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1630 u24 24),Z6112,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7113 u92 92) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3665⟩,⟨⟨(R u79 Z658 79),Z5167,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1989,(R Z6330 u108 108),Z1989,Z1989⟩,⟨(R u63 Z3037 63),(R Z7571 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2252,(R Z6560 u116 116),Z2252,Z2252⟩,⟨Z3216,(R Z7687 u92 92),Z3216,Z3216⟩,(R (R (R Z4386 u26 26) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R (R Z4859 u36 36) u38 38) u72 72) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,(R (R (R Z5815 u38 38) u102 102) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6708 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u106 Z489 106),Z5034,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u106 Z1752 106),(R Z6155 u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2871,Z7144,Z2871,Z2871⟩,Z3703⟩,⟨⟨Z703,(R (R (R Z5473 u38 38) u87 87) u102 102),Z703,Z703⟩,⟨Z2038,Z6445,Z2038,Z2038⟩,⟨Z3084,Z7632,Z3084,Z3084⟩,Z3875⟩,⟨⟨(R u86 Z1058 86),(R (R Z5678 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R (R Z7724 u108 108) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4478 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4634,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5739 u96 96),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6636 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7777 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4910 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1503,(R Z5869 u120 120),Z1503,Z1503⟩,⟨Z2658,(R (R Z6977 u92 92) u108 108),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R u79 Z544 79),(R Z5110 u26 26),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1812,(R Z6260 u83 83),Z1812,Z1812⟩,⟨Z2961,(R (R (R Z7340 u83 83) u92 92) u116 116),Z2961,Z2961⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R Z5520 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2116 106),(R Z6492 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3137 63),(R Z7653 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4072⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4728 u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1287,(R Z5764 u36 36),Z1287,Z1287⟩,⟨(R Z2505 u108 108),Z6667,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3327,(R Z7829 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R Z377 u24 24),(R Z4973 u26 26),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1545,Z6079,Z1545,Z1545⟩,⟨(R u113 Z2738 113),(R Z7030 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩,⟨⟨(R u68 Z602 68),(R Z5152 u36 36),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1897,(R Z6291 u83 83),Z1897,Z1897⟩,⟨Z3006,(R Z7397 u83 83),Z3006,Z3006⟩,Z3797⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5555 u26 26) u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2203,Z6544,Z2203,Z2203⟩,⟨Z3188,(R Z7672 u92 92),Z3188,Z3188⟩,(R (R Z4154 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4813 u26 26) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R (R Z5803 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2533 113),(R Z6687 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩,⟨⟨(R u65 Z449 65),(R Z5015 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6131,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2797 86),Z7118,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3680⟩,⟨⟨Z671,Z5179,Z671,Z671⟩,⟨Z2004,(R Z6340 u116 116),Z2004,Z2004⟩,⟨(R u127 Z3051 127),Z7590,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3843⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R Z5608 u36 36) u38 38) u102 102),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6566,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3226 u110 110),(R Z7692 u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R Z4404 u26 26)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6890,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3525⟩,⟨⟨Z496,Z5045,Z496,Z496⟩,⟨Z1765,Z6163,Z1765,Z1765⟩,⟨Z2912,Z7157,Z2912,Z2912⟩,Z3721⟩,⟨⟨Z711,(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),Z711,Z711⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6454 u92 92),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3088,(R Z7637 u92 92),Z3088,Z3088⟩,Z3880⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5706 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2344 u110 110),Z6607,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3254 127),(R Z7728 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4538 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1122 86),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2358,(R Z6612 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z7748,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4879 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1464,(R Z5832 u120 120),Z1464,Z1464⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6921 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3553⟩,⟨⟨(R u106 Z501 106),(R (R Z5088 u26 26) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1788 u36 36),(R Z6236 u83 83),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7170 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3730⟩,⟨⟨(R Z721 u110 110),(R Z5497 u87 87),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2083,(R Z6466 u92 92),Z2083,Z2083⟩,⟨Z3096,(R Z7642 u92 92),Z3096,Z3096⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1264,(R (R Z5750 u96 96) u120 120),Z1264,Z1264⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6644 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7795 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4919,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5938 u110 110),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6982,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3602⟩,⟨⟨(R u79 Z556 79),(R (R Z5118 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1845,(R Z6272 u83 83),Z1845,Z1845⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7353 u83 83),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),(R (R Z5536 u26 26) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2182 106),(R Z6514 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3154 127),(R Z7660 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4742 u38 38) u72 72) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5781 u36 36),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u49 Z2515 49),(R (R Z6674 u108 108) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R (R (R Z7843 u108 108) u110 110) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z411 1),(R Z4988 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6088 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z7079 u116 116),Z2750,Z2750⟩,Z3644⟩,⟨⟨(R u15 Z630 15),(R (R Z5159 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1918 u102 102),Z6311,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3013,(R (R Z7431 u92 92) u116 116),Z3013,Z3013⟩,Z3814⟩,⟨⟨(R u15 Z766 15),(R Z5577 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2236 u108 108),(R Z6551 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,(R (R Z7680 u92 92) u108 108),Z3197,Z3197⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4825 u26 26) u72 72),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5808 u38 38) u102 102) u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u113 Z2538 113),(R Z6696 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R Z481 u42 42),(R (R Z5024 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7125 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩,⟨⟨Z685,(R (R (R Z5420 u26 26) u87 87) u96 96),Z685,Z685⟩,⟨Z2019,Z6411,Z2019,Z2019⟩,⟨(R u127 Z3063 127),(R Z7613 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3860⟩,⟨⟨Z1023,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2301,Z6575,Z2301,Z2301⟩,⟨(R u63 Z3238 63),Z7712,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4420 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4588 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1145,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1145,Z1145⟩,⟨(R Z2371 u42 42),(R Z6620 u116 116),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3265 63),Z7752,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4893 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1478,(R Z5854 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2598 49),Z6970,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨Z506,(R (R Z5099 u87 87) u120 120),Z506,Z506⟩,⟨Z1797,(R (R Z6248 u83 83) u92 92),Z1797,Z1797⟩,⟨(R u113 Z2946 113),(R Z7325 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3739⟩,⟨⟨(R u15 Z728 15),(R Z5508 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2107 u42 42),(R (R Z6475 u92 92) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7646 u92 92),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1271,(R (R (R Z5755 u36 36) u38 38) u102 102),Z1271,Z1271⟩,⟨Z2467,(R Z6654 u108 108),Z2467,Z2467⟩,⟨Z3319,(R Z7819 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z314 15),(R Z4960 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1532,Z6043,Z1532,Z1532⟩,⟨(R u49 Z2706 49),(R Z7017 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨Z569,(R (R (R Z5139 u38 38) u96 96) u102 102),Z569,Z569⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6280 u83 83) u110 110),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2995,(R Z7369 u83 83),Z2995,Z2995⟩,Z3769⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6531,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7665 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4756 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5790 u38 38) u102 102),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7847 u108 108) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R Z7108 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3651⟩,⟨⟨(R u79 Z648 79),(R (R Z5163 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1923,Z6323,Z1923,Z1923⟩,⟨(R u63 Z3030 63),(R (R Z7480 u108 108) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3828⟩,⟨⟨(R u79 Z788 79),(R (R Z5589 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2241,(R Z6556 u110 110),Z2241,Z2241⟩,⟨Z3208,(R (R Z7684 u92 92) u110 110),Z3208,Z3208⟩,(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1400,(R (R Z5812 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z6704 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5028 u38 38) u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6150 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2860,(R Z7132 u108 108),Z2860,Z2860⟩,Z3697⟩,⟨⟨Z691,(R (R Z5460 u87 87) u96 96),Z691,Z691⟩,⟨Z2028,(R Z6436 u110 110),Z2028,Z2028⟩,⟨Z3075,(R Z7626 u108 108),Z3075,Z3075⟩,Z3868⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5663 u36 36) u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2313,(R Z6588 u110 110),Z2313,Z2313⟩,⟨(R u63 Z3247 63),Z7716,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z5728 u96 96),Z1235,Z1235⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7766 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z258,(R Z4906 u87 87),Z258,Z258⟩,⟨Z1496,Z5864,Z1496,Z1496⟩,⟨(R u113 Z2634 113),(R Z6974 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3582⟩,⟨⟨(R u15 Z524 15),(R (R Z5104 u26 26) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1808,(R Z6255 u83 83),Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R (R Z7336 u83 83) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3747⟩,⟨⟨(R u15 Z739 15),(R Z5517 u26 26),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z2112 106),(R Z6487 u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3125 63),(R Z7650 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R (R Z5759 u36 36) u38 38) u102 102),Z1283,Z1283⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6660 u110 110),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3324,(R Z7825 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4966 u26 26),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1536,Z6067,Z1536,Z1536⟩,⟨(R u113 Z2727 113),Z7021,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨Z588,(R Z5146 u96 96),Z588,Z588⟩,⟨(R Z1893 u38 38),(R Z6287 u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u106 Z3003 106),(R (R (R Z7389 u83 83) u108 108) u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3793⟩,⟨⟨Z758,(R (R (R Z5551 u26 26) u38 38) u102 102),Z758,Z758⟩,⟨Z2193,Z6540,Z2193,Z2193⟩,⟨Z3185,(R (R Z7669 u92 92) u110 110),Z3185,Z3185⟩,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4766 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1349,(R (R Z5794 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u113 Z2529 113),(R Z6683 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u65 Z440 65),(R Z5010 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1631 u24 24),Z6120,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7114 u92 92) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3666⟩,⟨⟨(R u79 Z659 79),Z5168,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1990,(R Z6335 u110 110),Z1990,Z1990⟩,⟨(R u127 Z3045 127),(R (R Z7573 u92 92) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2261,Z6562,Z2261,Z2261⟩,⟨Z3221,Z7688,Z3221,Z3221⟩,(R (R (R Z4387 u26 26) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4866 u36 36) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5816 u38 38) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2547 49),Z6711,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨Z491,Z5042,Z491,Z491⟩,⟨(R u106 Z1753 106),(R Z6156 u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2881 u24 24),Z7151,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3704⟩,⟨⟨Z705,(R (R (R Z5475 u38 38) u87 87) u102 102),Z705,Z705⟩,⟨Z2039,Z6446,Z2039,Z2039⟩,⟨Z3085,(R Z7633 u92 92),Z3085,Z3085⟩,Z3876⟩,⟨⟨(R Z1075 u87 87),(R (R Z5679 u38 38) u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2339,Z6599,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7725 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5741 u96 96),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6639 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7783 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4911 u36 36),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1504,(R Z5872 u120 120),Z1504,Z1504⟩,⟨(R Z2668 u36 36),(R (R Z6978 u92 92) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3593⟩,⟨⟨(R u79 Z545 79),(R Z5111 u26 26),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1813,(R Z6264 u83 83),Z1813,Z1813⟩,⟨Z2965,(R (R Z7341 u83 83) u92 92),Z2965,Z2965⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R (R Z5521 u26 26) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2135,Z6494,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7655 u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4074⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4733 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1320,(R Z5766 u36 36),Z1320,Z1320⟩,⟨(R u49 Z2509 49),Z6668,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7831 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4975 u26 26),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u86 Z1546 86),(R Z6081 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2739 113),(R Z7035 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5153 u36 36),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1911,(R Z6292 u83 83),Z1911,Z1911⟩,⟨(R u106 Z3007 106),Z7422,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3800⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5556 u26 26) u38 38) u102 102) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨Z3190,(R (R Z7673 u92 92) u108 108),Z3190,Z3190⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1361,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1361,Z1361⟩,⟨(R u113 Z2534 113),(R Z6688 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u65 Z452 65),(R Z5017 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7119,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3684⟩,⟨⟨Z676,Z5183,Z676,Z676⟩,⟨Z2006,Z6344,Z2006,Z2006⟩,⟨(R u127 Z3056 127),Z7596,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3847⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z5623 u38 38) u102 102),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R Z2267 u36 36),Z6567,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3227 u110 110),(R Z7693 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩,(R Z4406 u26 26)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1452,Z5828,Z1452,Z1452⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6894,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3536⟩,⟨⟨Z497,Z5046,Z497,Z497⟩,⟨Z1782,Z6164,Z1782,Z1782⟩,⟨(R u49 Z2914 49),(R (R Z7164 u108 108) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3725⟩,⟨⟨Z714,(R (R (R Z5479 u38 38) u87 87) u102 102),Z714,Z714⟩,⟨Z2061,(R Z6455 u92 92),Z2061,Z2061⟩,⟨Z3091,(R (R Z7638 u92 92) u108 108),Z3091,Z3091⟩,Z3881⟩,⟨⟨(R u86 Z1110 86),Z5707,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2345 u110 110),Z6608,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3255 127),(R Z7731 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4502 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21621 ok21621)
