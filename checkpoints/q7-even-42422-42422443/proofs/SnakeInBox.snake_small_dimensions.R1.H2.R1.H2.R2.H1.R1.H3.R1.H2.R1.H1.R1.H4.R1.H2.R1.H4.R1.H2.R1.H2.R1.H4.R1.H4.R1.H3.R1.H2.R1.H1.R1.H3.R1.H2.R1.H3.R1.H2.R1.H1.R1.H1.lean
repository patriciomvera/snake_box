import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293523) (lf 828760191729549348) (lf 155653)) (node (lf 1319057) (lf 79172890460176) (lf 8707908145663846449220) (lf 1319057)) (node (lf 57729259986953) (lf 963864886311043116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 8560054936911655288840) (lf 1925227) (lf 1925227))) (node (node (lf 756683911430455428) (lf 878294295977984016) (lf 9002812839971183280166) (lf 756683911430455428)) (node (lf 129205167055019) (lf 819747494782369816) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 8265105228598277226574) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599349) (lf 8559955859918876213260) (lf 8389599349) (lf 8389599349))) (node (node (lf 10035244966473436856328) (lf 878296496611885096) (lf 990902974870536240) (lf 10035244966473436856328)) (node (lf 1089973376620322978) (lf 756690506821730332) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407790235) (lf 108858027065380) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 1098992667683880972) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 107214598438966) (lf 936856486981173304) (lf 10537361555)) (node (lf 138001260109979) (lf 9297942731852075089960) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1044946171204460618) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 990873288056471572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1098979471933243428) (lf 1597579)) (node (lf 100617059377319) (lf 756683909751963664) (lf 1062963874825601098) (lf 100617059377319)) (node (lf 5033730061) (lf 837765195719196718) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 8707664918298619166728) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 107212048302096) (lf 93462515286058) (lf 13624270987)) (node (lf 59926403964941) (lf 94566053412888) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416787) (lf 666607518017028104) (lf 16443416787) (lf 16443416787)) (node (lf 7986896951) (lf 8560036924712169029644) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 7231952437086679138354) (lf 5570207763)) (node (lf 7852236857) (lf 783712104586002460) (lf 7852236857) (lf 7852236857)) (node (lf 53332555767837) (lf 909820589593149482) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 945837291111481364) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 116553870278691) (lf 8560280143281303289912) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 7896161319033439420456) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 1099005860212703327) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 9002902902068126203924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1062957271447273508) (lf 10000343173)) (node (lf 57727649128487) (lf 783705507516235792) (lf 1099008065410072684) (lf 57727649128487)) (node (lf 131405666967755) (lf 100063074910262) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 1062924286098374664) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743109) (lf 119859854393368) (lf 8707908131370195288106) (lf 95117487743109)) (node (lf 15839109260) (lf 102259413696536) (lf 15839109260) (lf 15839109260)) (node (lf 9003002017000365523092) (lf 76972189581324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 8560090967907697573900) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704491029) (lf 94565516541987) (lf 8560172053591711318066) (lf 5704491029)) (node (lf 101717107957927) (lf 1134992876326420508) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890928797) (lf 882806688410271800) (lf 123709890928797) (lf 123709890928797)) (node (lf 3187075) (lf 909808493555744788) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1008923977362178134) (lf 1044946171204288572) (lf 990879889489084556)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 6272559592575707807752) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440955) (lf 8707908119275567382548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 134154378182692) (lf 11208417415)) (node (lf 128105521160329) (lf 1134986279256653840) (lf 128105521160329) (lf 128105521160329)) (node (lf 123159329751184) (lf 963883575726948424) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132323209264) (lf 990906276358357000) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 13959135280) (lf 9731956871)) (node (lf 26941189333009) (lf 123152819290136) (lf 26941189333009) (lf 26941189333009)) (node (lf 1835222) (lf 81370236092436) (lf 1835222) (lf 1835222)) (node (lf 68727329366077) (lf 936856484028383244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 8560280139982768406578) (lf 14429642899)) (node (lf 31339772715033) (lf 6715389554328785485864) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585337444088922204) (lf 114362363404356) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522833) (lf 9002812830075578630164) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 138549404860528) (lf 8560181070686570725444) (lf 1269911)) (node (lf 56630687948871) (lf 837764096744439852) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 828737101985251336) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424585) (lf 882798990016725028) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 909824986230177828) (lf 77978150488493595035746308)) (node (lf 319523) (lf 6420169578360718196752) (lf 990906280519106630) (lf 319523)) (node (lf 1663051) (lf 1008900882584829996) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 882780298319101960) (lf 7181262891) (lf 7181262891))) (node (node (lf 92368641532038) (lf 878297594512916496) (lf 936856485773213734) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 92366493253656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045651) (lf 8265105231896812109908) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 765688905285795852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 878304193193394216) (lf 127557308317744) (lf 88520417976457)) (node (lf 4094107699) (lf 6715389547731715719196) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029609626) (lf 120952655151140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 8707908114877520871436) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 9002893914660080746552) (lf 12550627475)) (node (lf 137451504287898) (lf 8264979106917989695528) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990885) (lf 120960238477404) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3162467) (lf 13959135268) (lf 1089541)) (node (lf 127005875364007) (lf 6715389541134645952528) (lf 8707854105766852788298) (lf 127005875364007)) (node (lf 7315628101) (lf 95665565270062) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 7305739390291907379208) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 107212852920344) (lf 801734196187250730) (lf 1155085)) (node (lf 33538393350157) (lf 95662343831576) (lf 33538393350157) (lf 33538393350157)) (node (lf 117112149942421) (lf 74773166522376) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 8707628891700623392780) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 9002839868166017318962) (lf 12013707411)) (node (lf 4093943829) (lf 8264961085922410414108) (lf 4093943829) (lf 4093943829)) (node (lf 8389369941) (lf 107758515421232) (lf 8389369941) (lf 8389369941)) (node (lf 1153058960071049438) (lf 1098959680723779604) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663780156267462668) (lf 123158389325896) (lf 891820483057057852) (lf 85837127663780156267462668)) (node (lf 1507488) (lf 9298113868637915480104) (lf 1507488) (lf 1507488)) (node (lf 7047258149) (lf 630578717843881992) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 8707773011286746021908) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1062958370958917668) (lf 13221666949)) (node (lf 26940786647049) (lf 8264961079325340647440) (lf 9003074072938827055186) (lf 26940786647049)) (node (lf 131405532717255) (lf 1008906379606097974) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 936856483759947784) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 7516741656) (lf 1044932977064558640) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 1135009369000722456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 828739303625916428) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 7231952416195958210572) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 94568939716652) (lf 8117459203021131530290) (lf 954848892909928580)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 990893079467360312) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 1044916484390125588) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1008926176385433690) (lf 129756331606076) (lf 270359)) (node (lf 5704818693) (lf 783720901215895596) (lf 5704818693) (lf 5704818693)) (node (lf 6912794663) (lf 666607515668217864) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 91262686642212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1062970465587003428) (lf 1122313)) (node (lf 1044936279962468488) (lf 9298167898639304491024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 1135023662652096584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 8117513223126915891208) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 927848736091652124) (lf 134148203708464) (lf 13892706443)) (node (lf 62125695672361) (lf 138546787516440) (lf 62125695672361) (lf 62125695672361)) (node (lf 67626206978131) (lf 891794096455729172) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 9002893890470824935436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 9003074055346641010738) (lf 963870385950048390)) (node (lf 8120639529) (lf 7822194198753371848744) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922144) (lf 1062957271447494724) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3473689) (lf 7453313349478921994260) (lf 3473689) (lf 3473689))) (node (node (lf 1826967) (lf 702640708586242064) (lf 8560199085085080240196) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 1008900880974020652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 909801896485879816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 1098971775351734308) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1044932977064558628) (lf 1335429)) (node (lf 1466531) (lf 702640714223419408) (lf 8560235114981610897478) (lf 1466531)) (node (lf 129207314800843) (lf 1135001672419835948) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1062924286098276360) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 878304191582781456) (lf 936859784308146214) (lf 5033271307)) (node (lf 33538393350187) (lf 819749693805658136) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 117655798153302) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706416615636) (lf 882782497342259212) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 720655664502898824) (lf 981891932425502760) (lf 1098993765584617520) (lf 720655664502898824)) (node (lf 4094058533) (lf 7895981168451274506268) (lf 4094058533) (lf 4094058533)) (node (lf 6510321755) (lf 882796792805621798) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 81367081975828) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 936859785516105784) (lf 14698373275)) (node (lf 4094124061) (lf 963862685005971496) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 990907373118521426) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 8117450179329202356244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 129749620326436) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8043555114444149587984) (lf 9003074068540780544074) (lf 8486322024707295297670)) (node (lf 1495254456089477132) (lf 1008901982096457774) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 138554371817700) (lf 8117396129536604045320) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946296333) (lf 95668450738200) (lf 114360618287146) (lf 1946296333)) (node (lf 59927477723173) (lf 95665028186136) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832803989) (lf 114358336872456) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515496) (lf 909804095509233676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013756563) (lf 963864889196724268) (lf 1044932977064640562) (lf 12013756563)) (node (lf 11363716799950966112276) (lf 837755297430192156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 105181121531399715726983196) (lf 115455096930352) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067553) (lf 765693304540315668) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 963883583041880142) (lf 990899676335603772) (lf 121506572230797)) (node (lf 17181376672) (lf 8265123222106065813544) (lf 17181376672) (lf 17181376672)) (node (lf 7852564517) (lf 7231754255613330292744) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 1062963871201722388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 990902974870536228) (lf 4764803079)) (node (lf 57727112224777) (lf 837748700360425488) (lf 9003074085033454960744) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 102262098165818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 936857583271591944) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 774704907479523460) (lf 138549404860440) (lf 891813885987192880) (lf 774704907479523460)) (node (lf 131403384971407) (lf 138546787188760) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 909804096918732812) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747780) (lf 819750800632234030) (lf 8560199075189475590194) (lf 116558702747780)) (node (lf 1107986675685277862) (lf 9298140883638609985564) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778331) (lf 111057050353724) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1135026965952036954) (lf 1044956066809086012) (lf 221199)) (node (lf 116561454579844) (lf 7822239236948668891180) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257831) (lf 8117233999950018412552) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 909818389160312868) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 1099008059235991588) (lf 40133852274697)) (node (lf 32438747504683) (lf 774704900767711256) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 119854821228616) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 945863679390810160) (lf 1187857)) (node (lf 11216124826914795126824) (lf 6715371533333206204444) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 67626072629275) (lf 990873288258060308) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 8117477196528920117260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428896601853558792) (lf 107214598111286) (lf 114361557811256) (lf 10330428896601853558792)) (node (lf 12416630952) (lf 774711502401011752) (lf 12416630952) (lf 12416630952)) (node (lf 17248821457) (lf 945864779774967878) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 8560117993903508357140) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 1044949475913433156) (lf 2214830097)) (node (lf 118211393151111) (lf 8265069181109560524844) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807456308923179341512744) (lf 1044909887320260616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 107756703318052) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 114361557778468) (lf 1335431)) (node (lf 30239724216359) (lf 6862945479326081286160) (lf 8707908146763358076998) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 819750797209681966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 7453286321284087955464) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 963877532305375248) (lf 1062963872409681958) (lf 10403029131)) (node (lf 24741897609229) (lf 963864884028997656) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1135030259722092640) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 1044912086343516172) (lf 8121147507) (lf 8121147507))) (node (node (lf 936836693155217544) (lf 92369916395560) (lf 1062977062656868400) (lf 936836693155217544)) (node (lf 7852154917) (lf 9297933718055750565916) (lf 7852154917) (lf 7852154917)) (node (lf 6241869853) (lf 1044926379995160614) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 882786895388770324) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 107214866939962) (lf 1044949475108126776) (lf 33537050976269)) (node (lf 68723570860061) (lf 92367030386728) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1044956066809110620) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 936857584076898324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 114362363183140) (lf 2483200005)) (node (lf 22542605918217) (lf 9297933711458680799248) (lf 1062970472298020956) (lf 22542605918217)) (node (lf 12322920488879339946054) (lf 1135002771931463726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135037413930598572) (lf 882780298319200264) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321394720907) (lf 13086818328) (lf 936857585553293354) (lf 86321394720907)) (node (lf 11611226252) (lf 1008906378532012056) (lf 11611226252) (lf 11611226252)) (node (lf 134705007206597) (lf 1062924286098661384) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259417144) (lf 1062926485121531916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946361877) (lf 1008900880973791267) (lf 7453367409167124955186) (lf 1946361877)) (node (lf 93696104730989123407855654) (lf 9297996768450533867548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766869) (lf 882803389875388466) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 828743699055116308) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572181645) (lf 963886881576763476) (lf 114362497417276) (lf 121506572181645)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 115462680231972) (lf 11208302727)) (node (lf 57728185999369) (lf 981863889644355600) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034097870) (lf 1008908578629353530) (lf 15034097870) (lf 15034097870)) (node (lf 70926084153393) (lf 8560199052099731406856) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301723147) (lf 878296495806578716) (lf 1098979471933243440) (lf 5301723147)) (node (lf 130853629116558) (lf 116556286296088) (lf 130853629116558) (lf 130853629116558)) (node (lf 15034138836) (lf 990868890211549196) (lf 15034138836) (lf 15034138836)) (node (lf 2072701) (lf 1044912086343712780) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 927848737299611694) (lf 1098992670234017842) (lf 5838675991)) (node (lf 1515577) (lf 85769960947740) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 129749620613180) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 7748434233061047418900) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1099005860212703292) (lf 1319067)) (node (lf 1630279) (lf 819749698234925100) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 747672307484622856) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 1098969576328445988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 107212047581200) (lf 1044926379994775590) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 85769960259608) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 8053981256) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 666609713886167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 89620667629596) (lf 1098986069003108400) (lf 10035172900632860393480)) (node (lf 3959873587) (lf 7822176177757792567324) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 6375735332) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 945870280353005580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 1062950674377441336) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 783718698971414568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 1098987168514957382) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 891794094777925652) (lf 3522845) (lf 3522845))) (node (node (lf 6509830161) (lf 954842291477086224) (lf 9002956971651933814852) (lf 6509830161)) (node (lf 1035945575395639430) (lf 954857686519414828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 6789149491433807593480) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162451) (lf 120952453464100) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90119) (lf 3342675) (lf 97860561813540) (lf 90119)) (node (lf 15100813457) (lf 1134986279256260624) (lf 9003056050843736145988) (lf 15100813457)) (node (lf 57729259970569) (lf 8265123224305089069100) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 801715503818473480) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 774708755769425936) (lf 8560118003799113007142) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 837761893560287256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131093) (lf 8707529812508821061644) (lf 8121131093) (lf 8121131093))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 1062960569982206000) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 756690507358601244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 111057050353700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 9002956940865608237068) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361547) (lf 107214598504502) (lf 7748515317645549535288) (lf 10537361547)) (node (lf 138001260044443) (lf 819747498674798632) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 1044916484390223892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3490145) (lf 107756703416356) (lf 1335443)) (node (lf 96218610196615) (lf 756683910288834576) (lf 1098992671844630602) (lf 96218610196615)) (node (lf 7315628107) (lf 837765196256067630) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930605) (lf 9002812823478508863496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 89619862323216) (lf 114360618188842) (lf 11476885643)) (node (lf 33538393350181) (lf 1135001672419213336) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 74773166325768) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 8707610877302113878028) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 936849889508655154) (lf 5570453523)) (node (lf 3825508373) (lf 783712105122873372) (lf 3825508373) (lf 3825508373)) (node (lf 8389402717) (lf 945849386612178986) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 990873288056274964) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 116559171977288) (lf 9003002001051137835064) (lf 85837127537679366701088780)) (node (lf 516155) (lf 8265096200508301541416) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1099008059235991647) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 936859783100186644) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1098986069003108388) (lf 13221568645)) (node (lf 31338833174537) (lf 783705508053106704) (lf 8707854110164899299410) (lf 31338833174537)) (node (lf 114912858300559) (lf 100063611781174) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 1098953083654209544) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 123158389325848) (lf 828760191729549360) (lf 95118293082253)) (node (lf 1433647) (lf 1008908577555300376) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 747674510333100044) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8707664920497642422284) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 94568939651116) (lf 9002893911361545863218) (lf 117108525670547)) (node (lf 101717107957911) (lf 927827292662120476) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 891813887665029176) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 114359141793812) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 117660831318102) (lf 1062960569982206012) (lf 990878240020267148)) (node (lf 1728707) (lf 783720897994670124) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 666607514862911496) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 9003056024455457079316) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 1062964968028782628) (lf 13355901063)) (node (lf 101166412513416) (lf 927820695592353808) (lf 101166412513416) (lf 101166412513416)) (node (lf 15034097808) (lf 963886874261880904) (lf 15034097808) (lf 15034097808)) (node (lf 1990771) (lf 1044949471886901256) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 120952453562416) (lf 11745239183)) (node (lf 62125695688745) (lf 123153356161048) (lf 62125695688745) (lf 62125695688745)) (node (lf 1835220) (lf 747678908379611156) (lf 1835220) (lf 1835220)) (node (lf 68726792364093) (lf 8117450174931155845132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 95668451278894) (lf 8707854092572713254962) (lf 12282159239)) (node (lf 66524279136297) (lf 6862963506918730334248) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457348640) (lf 945863680263340100) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375385) (lf 828743699323617300) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 138551552344176) (lf 9002902928456405270596) (lf 1269903)) (node (lf 47834057990151) (lf 9297996777246626889772) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500755017) (lf 74770817515528) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457353) (lf 114360618139684) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 114361155076132) (lf 1106053)) (node (lf 352291) (lf 6715317483540607893520) (lf 1044949476047650886) (lf 352291)) (node (lf 6107553867) (lf 9298167914032467279916) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 114358336487432) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368641532036) (lf 819744752043212816) (lf 8560172046994641551398) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 92367030124568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 8265123246295321624660) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 76969035464716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114908697043081) (lf 927848736896958504) (lf 129756331606064) (lf 114908697043081)) (node (lf 3825623077) (lf 6862963500321660567580) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956382669815962) (lf 127550328922148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 9003056020057410568204) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 954870335869190202) (lf 936857586492817464) (lf 14698111123)) (node (lf 137451504222362) (lf 837761897184313384) (lf 137451504222362) (lf 137451504222362)) (node (lf 1876163) (lf 127557308317791) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 7453367392674450538516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3195235) (lf 115454224334884) (lf 872488965)) (node (lf 6715398561535624495238) (lf 6862963493724590800912) (lf 9003002010946742485066) (lf 6715398561535624495238)) (node (lf 6241689613) (lf 1135002771931070510) (lf 6241689613) (lf 6241689613)) (node (lf 110016824881924623630630956) (lf 7453313342881852227592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957195) (lf 107213658325016) (lf 7231925411090868355114) (lf 1140957195)) (node (lf 59927477755949) (lf 954858784151683096) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704470319253) (lf 882780300131205128) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 828739301008605196) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 837764099630121004) (lf 882803388063383602) (lf 14161191059)) (node (lf 7852236837) (lf 819740901605031964) (lf 7852236837) (lf 7852236837)) (node (lf 6241820701) (lf 108858027065392) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 6789149498030877360148) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 13087146056) (lf 909834881834975292) (lf 85837127663781805736230924)) (node (lf 2097336) (lf 8265105207707556298792) (lf 2097336) (lf 2097336)) (node (lf 7315693637) (lf 6567671468958578475016) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 9002920916466635718676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1098987168514752548) (lf 1105927)) (node (lf 57727649128485) (lf 819734304535265296) (lf 8707908158857985982556) (lf 57727649128485)) (node (lf 113813078204559) (lf 9298167919530025418806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 13087146008) (lf 1098976173398310960) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 123151745351704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 76972189777932) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747794) (lf 107213927415852) (lf 9002902918560800620594) (lf 116558702747794)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 1044936275599810616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293443) (lf 1062930883168043028) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 119857707090010) (lf 134154378182716) (lf 270351)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 828753594659684388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 1098999263142838308) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 79172891181072) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 1008923970718318664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 8560235080896750436360) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 891820483057057840) (lf 11745222791)) (node (lf 62125695672337) (lf 138546787581976) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133398278171) (lf 909808494965243924) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 936857583540027404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84626873552489231146975240) (lf 1135014320159031342) (lf 882806686598266936) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 7895981175048344272936) (lf 8120639513) (lf 8120639513)) (node (lf 15101305041) (lf 1098986069003329604) (lf 15101305041) (lf 15101305041)) (node (lf 3490073) (lf 936849887495389204) (lf 3490073) (lf 3490073))) (node (node (lf 999887088542466190) (lf 756683904919994384) (lf 8707773037675025088580) (lf 999887088542466190)) (node (lf 98531217821732469624815622) (lf 94565516771372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 114358336389128) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244363) (lf 97859890708516) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1062947375842476068) (lf 1597573)) (node (lf 3020234789) (lf 702640714760290320) (lf 8560280150977884684358) (lf 3020234789)) (node (lf 1053962173398212802) (lf 819750794525327406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 1098953083654111240) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 107212047974416) (lf 8560199068592405823526) (lf 5033385995)) (node (lf 26941055131661) (lf 94562832187416) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045637) (lf 1008926171352268890) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 909804095509135372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7674566190327676371080) (lf 1008898686447255592) (lf 1044956066809086000) (lf 7674566190327676371080)) (node (lf 4094058517) (lf 8264916049926136627228) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057755) (lf 891803992060379174) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 801722100888141844) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 102265521045562) (lf 8117477220718175928376) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 981877083783888936) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 1044950569250971730) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 134148203708452) (lf 1409392645)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1044950576230367314) (lf 1384489)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 8560117987306438590472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020038157) (lf 107214061027352) (lf 1062942977796046890) (lf 3020038157)) (node (lf 59926403915789) (lf 95665565057048) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416773) (lf 945830694914506760) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950943288) (lf 114358604922892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 963877534184423468) (lf 1062947375842558002) (lf 14161240211)) (node (lf 11363716797751540088852) (lf 8264979100320919928860) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123709890978005) (lf 120952655151152) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034801) (lf 936842190913880084) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 1008919579315667022) (lf 1044942872669356092) (lf 88521223348365)) (node (lf 1597507) (lf 9298140890235679752232) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 936825697433911304) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1098992668220751892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 1044946171204288548) (lf 4765048839)) (node (lf 31339370061833) (lf 8264979093723850162192) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 102262635036730) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 8560181037701221892104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 138551552344088) (lf 909828284765110320) (lf 1171471)) (node (lf 96218677297294) (lf 113257214492696) (lf 96218677297294) (lf 96218677297294)) (node (lf 16577650839) (lf 114358605045772) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 882782497342455820) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 878301994572759086) (lf 9002920932959310135346) (lf 1237015)) (node (lf 1107986675685277846) (lf 1008892085954936860) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778327) (lf 13959422012) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 7305712375291212873748) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 123156241973344) (lf 1062970465587003452) (lf 188431)) (node (lf 125357547602052) (lf 7896026213243641315372) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 114360349671460) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 107214597963811) (lf 828753594659766310) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 783712100156669976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 123152819290184) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 1008913529384468508) (lf 990899676335603760) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 6862945485923151052828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 8560199054298754662412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598984) (lf 927848737836482614) (lf 945857082320977976) (lf 10330428900450345598984)) (node (lf 1531963) (lf 774711502937882664) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 990900776048754758) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 8707691946493453205524) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 837748699420622864) (lf 1062963874422947908) (lf 6509830173)) (node (lf 1035945575865442498) (lf 927836088755142700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751456828358694338600) (lf 1062924286098178056) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440975) (lf 108856349163556) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 990893079265738788) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 756683907067609104) (lf 9003056051943247773766) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 819750797746552878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 7748434226463977652232) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 981891930814890000) (lf 8707908129171172032550) (lf 11476770955)) (node (lf 59926403964965) (lf 981879282806915096) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 1135030259722158176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 1062926485121433612) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 92366493474856) (lf 1099005860212703280) (lf 1204243)) (node (lf 7852154901) (lf 6715398554930970476572) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605853) (lf 1062940778773078054) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 891794094777729044) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 1062963873617641528) (lf 51129237020685)) (node (lf 4094009373) (lf 1134999473396187176) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1062970465587028060) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 8117459186528457113620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 945863679390810148) (lf 4630683653)) (node (lf 57727112241189) (lf 6715398548333900709904) (lf 1098999269317050460) (lf 57727112241189)) (node (lf 12322920488879339945998) (lf 837769591081353270) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554371768492) (lf 891787497708158984) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 95117487743115) (lf 113262784528408) (lf 8560199070791429079082) (lf 95117487743115)) (node (lf 15839109290) (lf 100063074762776) (lf 15839109290) (lf 15839109290)) (node (lf 121510330671253) (lf 1098953083654234120) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710125199416) (lf 1098955282677366796) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 936856486578520114) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1008892084880998428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 1004410480989077554) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105597) (lf 81367887380500) (lf 2105597) (lf 2105597))) (node (node (lf 720662262378037388) (lf 116561319755860) (lf 1044943972181000252) (lf 720662262378037388)) (node (lf 680003) (lf 92367030714408) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 9002641686692668473352) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 8560280123490093989908) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3244411) (lf 120960238452772) (lf 13355786375)) (node (lf 101716168335497) (lf 1008885487811231760) (lf 101716168335497) (lf 101716168335497)) (node (lf 123159329751184) (lf 1008908579166224442) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132323242088) (lf 8707773004689676255240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 107756703416368) (lf 5301723143)) (node (lf 26941189365801) (lf 117655261069336) (lf 26941189365801) (lf 26941189365801)) (node (lf 15034138836) (lf 1044912086343999500) (lf 15034138836) (lf 15034138836)) (node (lf 68727732019293) (lf 1062926485121630220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691175955) (lf 963865988708352046) (lf 8117513246216660074546) (lf 3691175955)) (node (lf 3825655849) (lf 1134992876326748188) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 134148203995196) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 8117369114535909539860) (lf 3440913) (lf 3440913))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1099008059235991612) (lf 1319063)) (node (lf 47834058006599) (lf 9297978762848117375020) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 765686706262540296) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 93461709930532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869319544422404) (lf 734172510832263184) (lf 801731997163995174) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 1134992876326060056) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056162730178) (lf 138546787516488) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 6789068428839538032652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244958226898321416) (lf 107212853674012) (lf 114362497417264) (lf 10035244958226898321416)) (node (lf 3691405331) (lf 7895963154052764991516) (lf 3691405331) (lf 3691405331)) (node (lf 138003407855819) (lf 101161445556260) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 990906276626792460) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 1098979471933276216) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 114362766057546) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 909808493555843092) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 981863889643962384) (lf 8560280149878373056580) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 954857687056285740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 747672308961034248) (lf 128108541542568) (lf 128108541542568)) (node (lf 3195219) (lf 127550328537124) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 882803388063301668) (lf 155655)) (node (lf 1843361) (lf 6198808649475800924176) (lf 9003074065242245660740) (lf 1843361)) (node (lf 1477237857281687620) (lf 981879284820557868) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742763) (lf 828737101985349640) (lf 7315742763) (lf 7315742763))) (node (node (lf 756683911430455428) (lf 878296495001272336) (lf 1044926379994873894) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 92363808899096) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 1008919573745631310) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 9002677717688710758412) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697059469) (lf 819747502097350696) (lf 1098989367538040880) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 9297915703657241051164) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 13959421988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 8560280119092047478796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 8117450199120411656248) (lf 12550643867)) (node (lf 102816283967642) (lf 819747499211669544) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892581) (lf 1098989367538212938) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1062930883168141332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3514795) (lf 108856349261860) (lf 1597587)) (node (lf 127005338443943) (lf 9297915697060171284496) (lf 9002956974950468698186) (lf 127005338443943)) (node (lf 6241738765) (lf 1008901980485648430) (lf 6241738765) (lf 6241738765)) (node (lf 7584194605) (lf 828737102253850632) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 107212048367632) (lf 1062942977795948586) (lf 13624369291)) (node (lf 26941055082509) (lf 819750793317302296) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 747672311309844488) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 765688905688498188) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 8560118010396182773810) (lf 10134659219)) (node (lf 7852204069) (lf 9297942725255005323292) (lf 7852204069) (lf 7852204069)) (node (lf 6510321693) (lf 1098971775352168490) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 1044916484390027284) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 117660831105096) (lf 9003056044246666379320) (lf 85837127663781805736280084)) (node (lf 516151) (lf 954855487496159272) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 8117477200926966628372) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 114362497417252) (lf 10000375941)) (node (lf 57727112241161) (lf 9297942718657935556624) (lf 9003002015344788996178) (lf 57727112241161)) (node (lf 131405666967751) (lf 1135007169977581622) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 7516479512) (lf 97860561813552) (lf 95118293049477)) (node (lf 26941189349415) (lf 102262098051096) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 765688908842614796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114248065300118170422165562) (lf 9002812825677532119052) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 117108525670533) (lf 94565516730412) (lf 7453376416366379712562) (lf 117108525670533)) (node (lf 135802102669491) (lf 8265096193911231774748) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 909828286174543928) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227907) (lf 945837291111579668) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 117660831383638) (lf 1098989367538040892) (lf 990879889489035404)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 6567707497755597504520) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 9003074038853966594068) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 1098993765584617508) (lf 13356032135)) (node (lf 127555698237606) (lf 1008885488885170192) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1062963870396416008) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 878304192388087836) (lf 127550328635440) (lf 13892722831)) (node (lf 62125695688721) (lf 1135030259721961496) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 801722103908155412) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 8560172032700990390284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 95668451344430) (lf 9003001997752602951730) (lf 14429642887)) (node (lf 66524279136281) (lf 774711499716657192) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 990899676537126980) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408153) (lf 7231952420594004721684) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 138549404860536) (lf 936859786321412164) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 954857684640268332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 882780298319003656) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490121) (lf 1044928579017981988) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 945853783786012708) (lf 1138821)) (node (lf 1368227) (lf 702640711539064848) (lf 1062963874557165638) (lf 1368227)) (node (lf 7181295691) (lf 94566053969964) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 990866690986606600) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 878301992559493136) (lf 936857585284857894) (lf 1138699)) (node (lf 1417261) (lf 1134999473395925016) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 9298167936022699835476) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 828739301008506892) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 114909770817677) (lf 954870334661230632) (lf 134154378182704) (lf 114909770817677)) (node (lf 3825623061) (lf 774704902646890524) (lf 3825623061) (lf 3825623061)) (node (lf 1810525) (lf 129749620613156) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 9003074034455920082956) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 8560181064089500958776) (lf 12550627467)) (node (lf 1126002723126591642) (lf 837761897721184296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 129756331606111) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 936856484565254164) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 120952453562404) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 774698305577123856) (lf 8707908148962381332554) (lf 8486285992611741450374)) (node (lf 7315431437) (lf 8265123225404600696878) (lf 7315431437) (lf 7315431437)) (node (lf 139104127639725) (lf 936849886690082824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005387) (lf 94568939094040) (lf 9002812842170206535722) (lf 3020005387)) (node (lf 59926672416781) (lf 981880382318559256) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804037) (lf 891787499385962504) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 76969840869388) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 878304193461829676) (lf 114361155158066) (lf 12013723795)) (node (lf 7852236821) (lf 819740902141902876) (lf 7852236821) (lf 7852236821)) (node (lf 68725718556701) (lf 111057050353712) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 747678906030800916) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 13087211592) (lf 114362363183164) (lf 86322065875085)) (node (lf 17181376672) (lf 963862686750916648) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 990906277163663380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 114362765885476) (lf 1006706695)) (node (lf 31338833158153) (lf 819734305072136208) (lf 9003056064037875679324) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 100063612108854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479523466) (lf 10939727896) (lf 101159096746032) (lf 774704907479523466)) (node (lf 96218744414351) (lf 7516782616) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 882782499154460684) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 936849886958518284) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558232961156) (lf 1135001675037114412) (lf 7748542335944778924082) (lf 116558232961156)) (node (lf 135801968418983) (lf 963856089681149980) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232471708) (lf 107758515421244) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 1098959680723877908) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 119859854573658) (lf 1062964968028782652) (lf 778273)) (node (lf 125908377182341) (lf 819749695013699628) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 91263491948580) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 1062977062656868388) (lf 40133852209157)) (node (lf 127555698237576) (lf 1134986279256981520) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438020455122562727954) (lf 1008926169741606984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 8560280116893024223240) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 909834881834975280) (lf 13892706439)) (node (lf 62125695639569) (lf 6346436651858344083484) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072694859) (lf 114359142178836) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 8707754992490189996044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330320810210796666888) (lf 837769597188259894) (lf 891813885987225656) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 8043555127638289121320) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304993) (lf 909835982755938374) (lf 15101304993) (lf 15101304993)) (node (lf 3522841) (lf 7748461254658811691028) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 774698303697911824) (lf 9002920942854914785348) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 94566053642284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 945830694041714696) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 101158828245028) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1098976173398310948) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 6346436645261274316816) (lf 8707854103567829532742) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 8043600166933097791534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 801715504489578504) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 9002920926362240368678) (lf 5033517067)) (node (lf 59926672416811) (lf 927836086473162776) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908639444) (lf 114358604824588) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 936836693155233932) (lf 1008913530189774888) (lf 1062970465587003440) (lf 936836693155233932)) (node (lf 7852236851) (lf 774704905331245084) (lf 7852236851) (lf 7852236851)) (node (lf 53332555816989) (lf 114360350138406) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 828743699055018004) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 107214866874426) (lf 9002920936257845018680) (lf 1286173)) (node (lf 33539064438813) (lf 1008898681950765096) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892515) (lf 1062964968028889170) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 8707745989688981749780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 891820483057057828) (lf 2483134469)) (node (lf 26940786663461) (lf 774698308261478416) (lf 1062964974739882066) (lf 26940786663461)) (node (lf 61028197556295) (lf 95665565597742) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307833233580) (lf 8707691939896383438856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3020136461) (lf 107214597963800) (lf 1098971775351881770) (lf 3020136461)) (node (lf 59927477723149) (lf 1135002771930857496) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295802005) (lf 990866691188293640) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 990868890009862156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 981879287706239020) (lf 1098976173398392882) (lf 14161436819)) (node (lf 1499191) (lf 837755300114546716) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 127550328922160) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 9002776801278559600660) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 113262784806990) (lf 1062957271447273532) (lf 121506840682645)) (node (lf 565315) (lf 1008898683024703528) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8117197971152999383048) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 8117513229723985657876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 1062960569982205988) (lf 9597689991)) (node (lf 57728186064937) (lf 837748703044780048) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 8265123232001670463546) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 8707754990291166740488) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 878294296783290396) (lf 114361557778480) (lf 3154255887)) (node (lf 130853629149350) (lf 113257751363608) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798001593970114710) (lf 114358605307916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 909804095509331980) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 837765199141748782) (lf 945870282903142450) (lf 1677910023)) (node (lf 1107986675685179542) (lf 1008892086491807772) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778319) (lf 120952655151164) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 7453286327881157722132) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 123158389456992) (lf 1098999263142838332) (lf 778255)) (node (lf 1026937276495052932) (lf 8264961094718503436332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1044926379994693668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926082057) (lf 117660831105059) (lf 91263492030502) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 85766739034136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 123153356161096) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 9003074032256896827400) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 89620667564060) (lf 1044942872669356080) (lf 26939175854089)) (node (lf 11216124826914660876304) (lf 756690504137375772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510733439179) (lf 1062930883168428052) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 8707773006888699510796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345582600) (lf 954870335600754742) (lf 990893079265771576) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 9297933724652820332584) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005126304) (lf 1044943972181205062) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440925) (lf 9002839851673342902292) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 79169669234704) (lf 1098992671441977412) (lf 2214797329)) (node (lf 963883583311200390) (lf 927836089292013612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638249700) (lf 1098953083654012936) (lf 15638249700) (lf 15638249700)) (node (lf 3457359) (lf 111055640854564) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1044936275599491108) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 990906280787542090) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 9297978763947629002798) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 8117369107938839773192) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 9003056034351061729318) (lf 13624254603)) (node (lf 33538124898317) (lf 1008900880973791256) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804051) (lf 138546787582064) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 1098955282677268492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107213658914856) (lf 1099008059235991600) (lf 1812111379)) (node (lf 4094107685) (lf 783712101901647900) (lf 4094107685) (lf 4094107685)) (node (lf 6510321749) (lf 1098969576328912934) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 909808493555646484) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 1135014320964337722) (lf 1098992670636671032) (lf 51131384569877)) (node (lf 8389107757) (lf 7822347321140702724136) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 1098999263142862940) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 8560181044298291658772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 990899676335603748) (lf 4630814725)) (node (lf 31339370061863) (lf 783705504831881232) (lf 1062977069367787624) (lf 31339370061863)) (node (lf 12322920488879339913230) (lf 837769593765707830) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 114358336585736) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 117658683621400) (lf 1044949474168602666) (lf 95118293049483)) (node (lf 129753983303820) (lf 100063611633688) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206549) (lf 1098953083654496264) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 801717703512834060) (lf 2056315) (lf 2056315))) (node (node (lf 1677893637) (lf 1008900880973979692) (lf 7748515314347014651954) (lf 1677893637)) (node (lf 93696104730989123407757334) (lf 85769423749148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 114361155444786) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105569) (lf 882786895388868628) (lf 2105569) (lf 2105569))) (node (node (lf 8117288054694580748428) (lf 1135023667417153620) (lf 1098987168514752572) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1134999473396514856) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 666607514057605128) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 8707854076080038838292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 127557308317732) (lf 11208351879)) (node (lf 128105521160359) (lf 79172353982480) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027440272) (lf 102262635364410) (lf 14027440272) (lf 14027440272)) (node (lf 111225898279995991999184944) (lf 9002920909869565952008) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 108856349261872) (lf 5301985295)) (node (lf 26941189365777) (lf 1008926169741606936) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034138836) (lf 1062926485121916940) (lf 15034138836) (lf 15034138836)) (node (lf 70926889492541) (lf 1098955282677465100) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 8560235103986494619698) (lf 5838921751)) (node (lf 3825655833) (lf 1134992876326813724) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 891820484734795844) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 8560090972305744085012) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 10939727984) (lf 7453376426261984362564) (lf 1319055)) (node (lf 56630151028807) (lf 8264979109117012951084) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 74770012209160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 828755793682972708) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92918464454791) (lf 878287698908119056) (lf 7231925408891845099558) (lf 92918464454791)) (node (lf 102815948431499) (lf 774711497837576216) (lf 102815948431499) (lf 102815948431499)) (node (lf 8043744303020015894674) (lf 138546787582024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 666609714691473420) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872716) (lf 1135014318951071772) (lf 1098987168514752560) (lf 10035244966473436872716)) (node (lf 133603213631667) (lf 8043537106642709839900) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 6375833636) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 1044949472155336716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 7305793459875714990136) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 783718701655769128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 114359141892116) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 1008885487810838544) (lf 8707854102468317904964) (lf 1319069)) (node (lf 57729259987013) (lf 8265105209906579554348) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249640) (lf 8560036922513145774088) (lf 15638249640) (lf 15638249640)) (node (lf 3227987) (lf 129749620228132) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 891810587452260388) (lf 155659)) (node (lf 303139) (lf 6346382602065745772560) (lf 8560199086184591867974) (lf 303139)) (node (lf 1477237857281687560) (lf 1008900882047959084) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8255266891) (lf 74770817613832) (lf 8255266891) (lf 8255266891))) (node (node (lf 92368171745412) (lf 783715955024183312) (lf 1062940778772791334) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 1008898681950502936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995625029) (lf 113257751642190) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 747674506507878412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059465) (lf 878301994170105896) (lf 120960238452784) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 6420241642551826022428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 115455096930340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204256988) (lf 8707854071681992327180) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 8560172056890246201400) (lf 14698127515)) (node (lf 137451504287914) (lf 837761894499958824) (lf 137451504287914) (lf 137451504287914)) (node (lf 1925349) (lf 115462680338514) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1098959680723976212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 111055640952868) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 6420241635954756255760) (lf 8560280153176907939914) (lf 100617059360903)) (node (lf 7315480589) (lf 95665028399150) (lf 7315480589) (lf 7315480589)) (node (lf 8389501029) (lf 7231952413996934955016) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 1098971775351783466) (lf 13624500363)) (node (lf 59926672416805) (lf 837765192095219736) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 828737104602660872) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 765688906493804556) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 819749701120606252) (lf 8707691962986127622194) (lf 10403094675)) (node (lf 7852204053) (lf 819740898920677404) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057693) (lf 6375833648) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 1062930883167944724) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 119859854393416) (lf 9003074058645175894072) (lf 85837127663781805736280076)) (node (lf 516143) (lf 954855488033030184) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 630578717038575624) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 8560199058696801173524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 1044943972181000228) (lf 13221601413)) (node (lf 31339370061861) (lf 819734301850910736) (lf 9003056058540317540434) (lf 31339370061861)) (node (lf 114912858267791) (lf 8265123229802647207990) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 10939662360) (lf 882803388063301680) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 102262634922008) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 76972189679628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 828739301277106188) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 107213927350316) (lf 7748524321546269409330) (lf 85771907383428)) (node (lf 101717107859607) (lf 954848890426392604) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520916) (lf 114361558097976) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3260675) (lf 990873288056373268) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 1135024766928781398) (lf 127557308317756) (lf 270363)) (node (lf 5704851525) (lf 783720900679024684) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 6789068426640514777096) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 765703198936973348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 1044956066809085988) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 1008885489422041104) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 1008922871206674504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 1098992667415445512) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 107212853280796) (lf 129749620326448) (lf 11745222795)) (node (lf 26941055115281) (lf 8053981208) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8707745985290935238668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 107214061633582) (lf 9003056040948131495986) (lf 14429905047)) (node (lf 3825541145) (lf 7600833269868454576168) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 1044942872669577284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424537) (lf 7305739396888977145876) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 138551552344184) (lf 8117477227315245695044) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 981879282807144492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 891787497707962376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 1062942977795899428) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 990889780730806308) (lf 1204357)) (node (lf 1400995) (lf 8264843985735028801552) (lf 1098992671576195142) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1135001672419770412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 1044909887320358920) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 9002902911963730853926) (lf 2885787659)) (node (lf 26941055131685) (lf 783720896249823256) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 8265123247394833252438) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754132) (lf 76969840771084) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 114909770817673) (lf 963877533915988008) (lf 1062964968028782640) (lf 114909770817673)) (node (lf 7852204083) (lf 7822194192156302082076) (lf 7852204083) (lf 7852204083)) (node (lf 53332555817045) (lf 134148203995172) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 765693303332306964) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 9002902921859335503928) (lf 14698111115)) (node (lf 4094124077) (lf 927833887450136616) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 134154378182751) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7748515297854340235284) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 127550328635428) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 7895981161854204739600) (lf 9003056054142271029322) (lf 8486322021408760414342)) (node (lf 7315628045) (lf 1008901981559586862) (lf 7315628045) (lf 7315628045)) (node (lf 139104127590573) (lf 7748461248061741924360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 107213926793240) (lf 828755793951522858) (lf 24740957921293)) (node (lf 33538124849165) (lf 1008901980485435416) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 909801897895477256) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 882782497342357516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 927848737165393964) (lf 990889780730888242) (lf 14161207443)) (node (lf 7852040213) (lf 9297978754052024352796) (lf 7852040213) (lf 7852040213)) (node (lf 8389369885) (lf 13959422000) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 138551552344136) (lf 945863679390810172) (lf 121506572230805)) (node (lf 2097312) (lf 9298122875837170237480) (lf 2097312) (lf 2097312)) (node (lf 7852564549) (lf 630578718649188360) (lf 7852564549) (lf 7852564549)) (node (lf 3309873) (lf 1044949472692207636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 945866977925742628) (lf 2617319431)) (node (lf 57728185999397) (lf 9297978747454954586128) (lf 9003074078436385194076) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 1008908577555415098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1076488969238724782) (lf 7453376393276635529224) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774704907278172292) (lf 13087211544) (lf 882806686598234160) (lf 774704907278172292)) (node (lf 131403384971431) (lf 8053653528) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 891789698409218060) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 8117396131735627300876) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 1135014320024813612) (lf 8117477217419641045042) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 8265123215508996046876) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794719) (lf 108858027065404) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 801722101559345172) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 119859854639194) (lf 1098993765584617532) (lf 221207)) (node (lf 125358554259650) (lf 7600878308063751618604) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 7453151213295266594824) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 882796790993436708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 1099005860212703268) (lf 22541666230281)) (node (lf 1400875) (lf 756690501989793816) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 119854284357704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 8707854069482969071624) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 114362363183152) (lf 13892968591)) (node (lf 11215841098488869093392) (lf 6420223628153316507676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 945837291984273428) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 936859782563315724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598996) (lf 878304194132918326) (lf 909828284765143096) (lf 10330428900450345598996)) (node (lf 12416639145) (lf 8264916056523206393896) (lf 12416639145) (lf 12416639145)) (node (lf 123709890896033) (lf 114362497622086) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 8117396136133673811988) (lf 3244315) (lf 3244315))) (node (node (lf 2214830105) (lf 783705503086870544) (lf 990906280384888900) (lf 2214830105)) (node (lf 127008023109831) (lf 1135001672419442732) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 990866690986508296) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 4026925092) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 101159096746020) (lf 1204359)) (node (lf 1368103) (lf 6420223621556246741008) (lf 9003002008747719229510) (lf 1368103)) (node (lf 1053955576127045770) (lf 8264961095818015064110) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 7231925392399170682888) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 954870333050617872) (lf 1044949473900167206) (lf 9597722763)) (node (lf 33538124898341) (lf 954857684640038936) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045589) (lf 123153356292192) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 945832893064970252) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155233928) (lf 92366493253667) (lf 1098999263142838320) (lf 936836693155233928)) (node (lf 3422855189) (lf 774704905868115996) (lf 3422855189) (lf 3422855189)) (node (lf 8389369947) (lf 990883183862710310) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 81367887282196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 102265521111098) (lf 990906279579582520) (lf 15944730714125)) (node (lf 68723570860077) (lf 92366493515816) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 1098993765584724050) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 9002893894868871446548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 909834881834975268) (lf 4630618117)) (node (lf 31338833174565) (lf 774698308798349328) (lf 1098993771758911570) (lf 31338833174565)) (node (lf 43435743043599) (lf 1135002771931398190) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817644) (lf 9002839845076273135624) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 80999653353768227677749252) (lf 107214866432024) (lf 936856486041649194) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 100060390408216) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416725) (lf 1044909887320743944) (lf 16443416725) (lf 16443416725)) (node (lf 13872496543863466164280) (lf 1044912086343614476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 981891932693938220) (lf 7305793456577180106802) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 837755300651417628) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 134148203995184) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 801722100888240148) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 1135020368882270286) (lf 1098986069003108412) (lf 121506840682637)) (node (lf 581699) (lf 1008898683561574440) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 8707809040083765051412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1098989367538040868) (lf 10134560903)) (node (lf 57727649128457) (lf 954842291477479440) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573265) (lf 981886981401952314) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084186161) (lf 9002902895471056437256) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301739535) (lf 774708756574732316) (lf 1044936275599491120) (lf 5301739535)) (node (lf 130853629149326) (lf 1008922871206674456) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101255893) (lf 945832893937762316) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 114358605021196) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 107214061240366) (lf 990906279176929330) (lf 3691192343)) (node (lf 1107986125593821334) (lf 9298167905236374257692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 127550328922172) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 936846588960456724) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 123158389522528) (lf 1062977062656868412) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 819749697698054188) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 1062940778772611108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79790579942186610048679940) (lf 13087211555) (lf 114360349753382) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 85769423388696) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 1135030259721961544) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 666609713080860684) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 107212853608476) (lf 1062957271447273520) (lf 26939175837705)) (node (lf 1466419) (lf 7600815248872875294748) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1098959680724262932) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 9002920912068589207564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1044936275599523896) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 6862972514117985091624) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 1062958370959122502) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 882786895388966932) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 927820693310210064) (lf 8117513256112264724548) (lf 6509830169)) (node (lf 1035941177349128326) (lf 8265096202707324796972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542568) (lf 747672308155727880) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490127) (lf 13959036964) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1062950674377408548) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 1044949476316086346) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 8264979110216524578862) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 8560090965708674318344) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476787339) (lf 89619862257680) (lf 9003074048749571244070) (lf 11476787339)) (node (lf 59927477723179) (lf 94565516541976) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916741) (lf 630578720997998600) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 936839991353720844) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 107213658980392) (lf 828760191998033970) (lf 3422724115)) (node (lf 4094107669) (lf 8264925057125391384604) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057749) (lf 882798991828877354) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 114359141695508) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 113262784528456) (lf 9002956965054864048184) (lf 51131384569869)) (node (lf 8389107741) (lf 927833889731887144) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 1062977062656868447) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 8707754996888236507156) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 1044942872669356068) (lf 9463472261)) (node (lf 26940786663433) (lf 8264925050528321617936) (lf 1099005866386817128) (lf 26940786663433)) (node (lf 114912858300615) (lf 1008906378532159542) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1044909887320457224) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 117660831105048) (lf 1062963872678117418) (lf 86321394720901)) (node (lf 129753983303820) (lf 1135007169977434136) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470204565) (lf 666609717040283660) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 936846588423585804) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704458261) (lf 1008913530458210348) (lf 8117450195821876772914) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 85769960620060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218709) (lf 990889780932476978) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 891794094777827348) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 981902379597906006) (lf 990902974870536252) (lf 990879889489084564)) (node (lf 1630403) (lf 1134999473396580392) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6124985639985762959368) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 9003001981259928535060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 129756331606052) (lf 13355835527)) (node (lf 128104447402121) (lf 79172890853392) (lf 128104447402121) (lf 128104447402121)) (node (lf 123159329751184) (lf 954876376337989704) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132323242032) (lf 945870280084570120) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9731956875) (lf 819744752848519196) (lf 111055640952880) (lf 9731956875)) (node (lf 62125695688749) (lf 119854821228568) (lf 62125695688749) (lf 62125695688749)) (node (lf 1753300) (lf 1098955282677751820) (lf 1753300) (lf 1753300)) (node (lf 68727329366109) (lf 7453367388276404027404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 9002956961756329164850) (lf 12282159251)) (node (lf 8120639543) (lf 6420241649148895789096) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 909834883244310596) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 8707664924895688933396) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 13087211632) (lf 936857587298123844) (lf 1826977)) (node (lf 43435608825863) (lf 837764096207568940) (lf 43435608825863) (lf 43435608825863)) (node (lf 1908841) (lf 801715503818375176) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 93462515236900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454789) (lf 756694357259911184) (lf 8707664934791293583398) (lf 92918464454789)) (node (lf 129205167038635) (lf 783718697226534936) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929188018558074372242) (lf 8265096221399022469198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 936830095748923404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244966473436872712) (lf 774711505823563816) (lf 114362765885488) (lf 10035244966473436872712)) (node (lf 837769598262853778) (lf 8264898035527627112476) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855771) (lf 107758515421220) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975724) (lf 1062963870664851468) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85232590957988797898440714) (lf 100066497790006) (lf 7453367412465659838520) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 783718702192640040) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 990902975072010314) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 945837291111677972) (lf 3440927) (lf 3440927))) (node (node (lf 15100813469) (lf 79172353589264) (lf 9003002007648207601732) (lf 15100813469)) (node (lf 40136939708425) (lf 963864885774172204) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638233256) (lf 936842190108573704) (lf 15638233256) (lf 15638233256)) (node (lf 3277139) (lf 134148203610148) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p34084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3e1de83ce88370f0420d441587821052209c3c1082549761089262889f1574227444d8aba1132229c55d08a511ee1e1847a845f08341174231841a08c2144c20f05110bfe10882fe8607084418144838786120a23ec3c308f908ae106822a87f30efc1fc44d58ab61352183c211060d0c061088300860b0844182428b841e0a2a1fbc3bf07ed0fce1df83f287eb0efc1fa44178782105a20cc3c1083112061e184808a17156428545078ab2141a282c5590a0914262ac85088aeb0f0492e45578aae15d21fdc3bf07f54bd610792f4a68b07f497452b784224ada93cc04724f112fe02484bea68716dc3465341822e0174116533f82de4cf640f876790a21d9a99dc2d301d6038c040477d8efa075a99cc03b07954cde2db85f7266b1644346480d904a20323dbc8510f6d4cce0c281baa66312c40a543d78b7a0f5a997c18f02a10fee03285db07f54cb607580e7004d0f2e1da83caa657164c00d822ca1c73d1c87181991d694ca6365853d0e0111fe1e1847ea64f05e40d251f7892247da992c1f3104e06943bcc7c90ef14c8e36683868ad3153c2b443d580860f52990c81f109f2144427531f8a9e07cc2908564a63b17442fb4ef7883e10b477b52459f7e47fc2479244a6371c6c39086fc88ff19e423f5319830602f40dd53179f0e473c24791b6a22343e47a6848f222111fe09a847ea62b247c467806f11494c4e0588a008f471f1c3d1531182561202987c01300360202986d30726114c2e00b8080a613016411753078bb21754394530585560ad47455303878604ac23f53018d9a0e221d6c73b07594bfe1e1847e906f20dc3a9c8190ea54bf61df85cf07ed4bee06a82c8a5f31b341c552f7830a070297ac619014e0a22979c72d0d021ba2978c1fb0186045295cc1fd0751499e2d385f29de30b54771c64b0c8e168213ac20b011e09d276fcedf1de23b8c20f8f069de33b7c778841d1dcd3bd620185a707953bc62118edf9dea3bc42148edea3fb109421091fc8fa320643e847a5895e1a3a3cfc5db24cd1d760a081a48d431cf495c42c78e761c0a0adc1f90e6e153c32083a701aa0dcc40d882110d6210c3bd87a510d21d7442082c7059203f407f865f0cc209bc2e3804f011e00ac30285a504ea1e843cf881910921d2c41687950012160c10f815b0d42075c38b81770d7a0e2a977c73d25db08141d742c78c820e9c17280d5058d20f642f886110794bae0718114a5d31cec1d752e78a9e1cdc2b352e584020eba971c09504e50cee1d2833a8ea31d443e652e18682499a96fc09d08294b760c3818308294b6e2ad8637004e06040f552d990d61e9296bc54f0ace068c96ac81d0d9321843b946c78d921b1c2d040d18402038c08b40cd819a0034068422d841a08b2969c09d082d499e1069266a59f4b4c8f992cf23c94b4e9698421083e3bfa969d221085a3bba968c6cb0a7a1c0a08cc20102314b3e213841f1dc14b3632082e30cc111462ae80ef08a14b2e04e8418a5933924732842d1b654b1e96391f308563bfa963c429085e3b82962cefb247210b48f752c38b6a4b0630686349047209441152bf8402045a95ec04524fe009a95dc6c302fa0dea1e9c04907a54ae610283b0a56f19e409a8302a56b038c959c2010221071633486908387070c0ec81c4a563172402983eaa55f08e4956c215255701e4954c7870ea321643a852a7900e21ac3b152a584a20852951c7410f954a86125828f04294a7e2c5858507ed4a7606381ad036607aa41dc84910754a6e356816706a54a660ac869d02e64a5e35c92958ed6209442a5293896e052a948c1dd03b60b643928354a51f0e940ab869f067a1ae4946c7b310d6212a0a8c6cb0a0d052e0a8800f02954a2e94582a7054a36e2945cda7055a37ca045c09b018d0226045800b01114a1e1e09286a51349fc0a352878c32029c20b52858afa17c293fc127024a07aa3c8d27f0f2111463268450a507193416c47078aba193422a47058e0a1c6438351938422464a3ccc55d08a11d363a687988fcf1e5c3eec8190fb91f5642b87e68e831d043ea52818faa49fe42b8832897f0ef425f479b90ae1e6a3ffc7d70fd11d263a487fe906b17141f447438e8620d23ebc7430fad49f61de84b507a11e4e42c8792a4f716dc2dc9042897f16fc25f5279877a16e41e944bf897e0f5293bc79310b21e7293ac4b524e70ef41ea52719d2216e474c526f90ae1e42936c3bd07a549ae424879ea4d3208431dc8430eb918de0b08165004d058e31d85870c6d057e0b1815f004d499e032822ea4cb07f41d7485d8f7a21ac42e526382520c0a34ac07d00fe009a347c6950b121a3a930cea91d4a0acc8524ea9854e0a941478ea89fb73a2c7fe82a11fb5464e094866f060545fe8bf91850842464a8bfc425085645fa92ec183030e106288fc42d235540060ee81e303810856103821485fb08342c882fd04610c261849001223d3af675e8e8f06323b72800d25d20660c2c89a4309a0020c84184831d2029497e38c8185071149761878325200544a67f783192189447e88f9001a2520c541959000a25340841889128a23f405c88f831922f5496e02e806103d5496638f87190322141a92bc04707ad4956022814e9b4b49546d2802b005e39da6d2d2551b7a00d46d25255805a00cc01c8da6a4a70a7c15582b11fb5) (ReplayFast.packedGroup 6 0x11742ab5423827207bc0d2542183e64ea2a0fc6bf0dd55076172865e82b74e940ad541b82e61ee63b587b8a8334dac0d55417a7e20692a0ac5230a5e2d52a09c0410105504621d940f8fea2082a06d0e91dba03dc721540b854a03e2a04c12905fd501e17682eb16e550169a492a10dd14b1639892c4844f0b64111822706e1500e99682d8a8030f0c1e08504a7ff0be486253fd81de0b629fdc185037d4fe6351833aa7ef005c0a347658eca06829cbd3970fe54fd639e855698af1b0435f8c56a73f0dbc1d8871b0e3a4e7a9f9c779034d4fc63bb87c290cf05e43608867034d4fbe0ba9387a70e03e29f6c7670edd2186410870f10c14fae02280c68acf149c2b3529d80de4a729f4c3a30f7a1d2c1bd815305ee0d4a9cfc22105b2079c1aa525983224e7c92c53e784ee4c1607793048dab0d749c7426b80d2085c2ef826a84ff1b5413f838aa7cb01044368026a69b01049a653e3a5424d229f0c1e3022d4f0e02183d0a63f07cc09d93c3263d4f7e0c3853703814f7609d81a29027204c40e53a381ae03f29b6d36d04ee0ebc0ec81dd27454f6e0ee83aea7b3201c40d8568830706040c18694a7af09dc97c52db817e4b6a9d0c17927414f560c08183004d4f4e0c481eaa7430e649d053d182ae05ca9e7c20125d14f360c381c0a7970d2c18153c9a70e03fa9e3c181028606fa9e2c56927874cf40ba53c18e361c8438153bf82c6439a9deceb51d5e107475853bb884243da9dcc6a50e514ede20593b58c8610ea339c6730e514ece0fe92f6a7631d0c3c35101a20210ac21290eca20343cc2109100a75f185c14553ad81aa19043b053ab8fc2101a9d4c527274f1cc49a4536d84ee1c6438e838b03c64db29d2c821106218ec40d92d905da035432092cd1032091407f415b85ca056a9d1d36d0e460e2a9d0c6c106f94e7e95b8388a73b16fc939539b8fc620829ccc25f1b654e5e40484c6a72b01c407f539381a607449ac5391904615829c7c1f900e24e362b4933d02e54e2e02383d0a71301a410b8266a70f1d9c3ad53858f1e1f4a9c1c6c3081613ca9c0c07f018204629bfc0dd08794df636b850aa6f707cc17580af268e4d5441081d10c7603f29bcc0c10176009a9bbc58906054dd602280c8a6e7038408b5371882e4b3a9b7c0e326db09dc16b536b8eea1d9c0b7477d8d921df2433c6eb0ef31de4433536982fa1b0c1be536781c64bc29b2c05904594d8e2de83cea6c305640b9535f8c7e10ea9aec5db07f14d560f99354a6b74d3c32f450983221b5c284535986fa09bc16b535781c60b5a9aad34725aa069a9a9c1a725aa4d229a8c6cb0a111d963648764a69f4c342b4534d90da0212986c82310894c1632682d6a5f7135c1fc52e38b720f3a3e7c7490f9d4b5e2109038a58b4d24957c6eb254320bc40e529da4d203fa947c2451ff547f600792fe9deb1e8c3bf48719052206a437c74b103521b602a805703d51dee004877a908f075c416476181fa197c3b0884690d7123479e48699b7a12446fa40e781ce0b4a430c8310cbd1f163e2882690bf04d433c830490b7011494e4859841a4c3242bc1f325ad214601792ae8acb1cd42b2484986ca4a3a421d2c72589210621391fc906b00c477a482585624c1240cc3a725f51fde30492e28f930edc41a440f8b524a82139c20b04e50ee61dc840e87cb0edc1f243eb876e0faa19ec3a50679087e104821e8437082410d421d84120872164c3a705910cfe1d2833e86730e9419c4337874a0cda1bcc3a306f10b2e1d382ca88d70eec23543e7876e0f9a1f4c3b707d10fb61db83ec88cf0eec233446f877611ba234c3bb08d113ce2a884f28877155421d47738f921dca3e2c7c90f891eee3e487ba8edb1f243b647618f921d820ebc82503ad1dde41287768fcb20943fb475f904a1d7a3e3c8250fc91dae412876a8f1f1f1c3c747558f8e1d52004c81900111d5e40c8756900320644004831908621023fac8430fe91f8e42187e2900b214440247b190a21ec2404c85110111f8642887e0905f218442f481390c2204a3f7c8610fdd1efe43087be905321ac414474b90d61d2a408c86b1021201e43588068fe321ac3f847bd90d61ef23d9c86b0f651b1642486c482ff21240bf48179092205a3f5c8490fd51eb642487ac8f5721643d5478190ae1e0239fc8570e7d1fe642b87f88e2f21c438b482d90de1c5a415c86d0e2d20a643487168d8b216c3624583905a160a3c1c82b0b051e0641485828eff20c42c1477b905e160a0ebc78103ad1dce3c181d68edf1dfc0eb474b8ef6075a0bfc76f02fd00263a580088e8f1d1c00447458e8a002239fc73f0011159e0f9854f0ace2074430877302f2069442f86c10dd2206c9a5c86b0f7a0c6c1bd437787460dda1bdc3a306f50df61d1837c898b154c26244c78aa6131a21cc555087110f62aa843c88db0eec23653498a9e15922b0c54f0ac1158e2a7856287af0ef41eb532f8ab24cba1eac3bd07a905462ac8150a61308349845257877a495a988c3c326214b862ed92e0a68f07e497352eb84024baa96ec3c125b94b7e1e092dea5970f04965529f80b64a7a95dc3a325754b4e1e092d2a5630edc95843d3877a0f4a93ec04724d949d62dc9274a4c7012493e44558aba1152141c20f05050a1e1078286850b083c14245038ab2140a1e8c3bd07a1)) (q (ReplayFast.packedGroup 6 0x3c8c20c841709ca10ccaae87db0fae1d243c184670c3e130c634853509b1554e12882b3042a1e143a095531f66109c7d58417087e10ccaae8fa0aaa7554c213832b1ef5554e3328251056608543c287f90e82106420b84e5086611b4233800509860fe4aa98f9909b615ac2178f9aaaaf36f46eb908f8656372230ec00f001a002c847861d065e4dde1968de28c3b555c30e832f0cca04843bf831b0b0e402c9bb87fb0fae109c8048417087e10cc803955d8b8a100402883e8a6ef11b42728419084e40223bfc31b20251876197861d065a4ddc12282591f9a0d04a39461d8b0a168c1978665024216242c383bb065a0c9c181955d0fbe200c41c846b08da130c27283f9083240942e2840100a20fa42f889a108161dfc30e9054aabb0cd43a6942b1f9a0d0480b42758c0a0a8413a555b868208baaacc6cd0dfd50ae2e3942aaaaf0cbc1968e8ea11f423c8ca51bd8b8a10042f951959d3a0ca476e508fa11e41c48c7c32923b5423e8478df5212b0ca4721508f824216242c385a30b0a00348479061084e10bc82b906b0832105caa4856b09ca10cc82585c5080201441f487db0e9211a426184daa11f0484014800f001a002c10382b304a2085419187850f1a1fe43a98317065246f40278051211e0fe4261846909ca10642139094a11f463c8a59555211d42568ca9153212a55561a08302a37b1fe493787410052003c006800b07761cfc048955506060cd4aab8401237a0fe4261846b08d215fc272821f083242541a09194aaaf02ac03c5555801a002c8a98419082e1394219846909860fe48a5955388021f22aa8d54f2aa24766837832923b15546197832d205d553e7e18f2506563e0aaa6c0a5014e0e2aaa5c6ad28b555262c38585087e0fdcaa3c015082d36c601a802f1b615516022814f2a8700740675541846a0852a9fc84b0d7154f600e80caaa7716dca9cc66d0d2154de42786baaa6b49bc10e5533802a032aa70c03f29c154c6007801d019154be2da85f4aa5b0b14178552b85660852a94c079106e17c2a93c8330be154962e285f0aa470164a0955218cda4bfaa8fc5970515547625792748ea300c41e5875100f1546e16082b90c1e0a2aa8cc58f0c711dbe3db876eaa2f163c31855158216504aa89c15928aa544694a816eaa1f1834969550d80a201eaa85c5970d195426336812b09564bfaa83c00b002e0532a82c30105fe1644a81c0170461540604d828aa9ff163c2e192d308660fa2a7ec10b29f715ac23154f98b1e08c2a7bc619014e0a2aa7ac6550be153ce2c78416a9e30484332846aa9df1d243ed54eda5520852a75c7850e821f22a74c8010f19539e2ed80650461539600a8230a9c7183496554e18106537e00a80c8a9bb012425d83d0a9b713241fc54d9887e4a1aa6bc5c507c9535627a92caa9a71324a68c05b07f1533e2df83cea99b12e41e754cb8cda1a2aa64c60d0c61531e2dc94aea4eb15ac271483b809249d2315c83b0c552f8e148837517c553163378300a98716dc34854c183724952a5fc4010b8a01441f554bd8b7e0f52a5dc3fd0b8a499aa5cc4c9260552de33394b5824611aaa59c12b029952c62df84b307a952be021926ca62319b4988541d8c825072a56c3a30d8220a29c2d385042952ae107820d05a911e623c84d48ce719dc33954a98d821baaa53cf6b233a0cbc80c54a58ad6116aa51c0b103e2069aa50c5bf24f9527e34386891dc5527616b82d904f608942d0549b8c1e18c29dac0dd2769526634e8159098d50460fc80d7282215a2a4bc1910dae141aa02c731280952560fb80712789524e06f80e1004d52460bc86c106f54fd610293f4a91f1cc42899348a91b1444205921c832f07c440d88210e9618ec0cb80f8a74707e49d1548b83f215a2a44c6a302ba0cf2a43c2d9290b1c74932548387420e645ef548182b21a7426247c18f6e1f02a3fd0311c820924873547d8a5e219aa3dd1191ce209248365479849a3feaa3bc5b3079551d695086ec90cf0e644335473a8e651d480e824921ad51d612b82511fd951ce7028e3304963782a38c81f1042213c41886b90e26196aa37c56928ce1eec413546d8942135295ec09b041e4af2a35c09b019d51a61b29228a8cf0d940ab869f06793ade75b82b3055a3fea75bceb7054e3a62a32d06d22320a9478454638c620b02a30c5ed1091517e5f48a9d180e2f542f38848a8bb188c376545b82ce1352a2cc6bf2589515e0fb8172a8ab1a7435a545382ae05645e9522982ae51028f3cedf1082479c2169228825f04cc09781eaa8a318943108c10a89f17ac203544d88e213825a8c5230a4a14445a8544b8086021aa24c5230a4a29eaa23c45508b1511629185250a3a2d22a21c00d002a021aa20c735271b07dc9c6543f80160054067543d830a07aaa1dc18507154f4603893d0a7970bf49e554398c9a03bc22954379fde3ab414c90a0a7f305749fc5435813650ce3078286a863061498053a98cde1a42430c2e7015e3a2a2ffc52f0c421cbc0f993a910c24b122fec5fd0b0a17faa17c0d703e24ea49ebd26901f949660c293d690df1c6492c416b807e031a07ac54f02b221bc2b440f382f20e8c0f880f5034203cc07b876f0ece05aa07ac7750ee21d9c3a580f502d550b62dd868ca857013c10f54298e46141a9fec64d27f9509e0388172a84b) (ReplayFast.packedGroup 6 0x578eaf595e8917f07cc45f53d783f24f5aa95c0352a5556662d39598a76f03749db538382fa4e0a2b2c54f0ac9576e15095e2a973097caed51b18d5a46c2952c02f254950ae122942a9b6300f46d844798d4a11e2a48c399292150d625194b8a7bf07fc9ef4835876a20d23fbc20b0fed4c4615b9434895712ac98855ef83b2078c08a55ed8b8a171c84650b185460a3c85855eb85c20b7447f55e990fe0b6c44155e78caa2dc2af2d473048e09546f855e3811e181413955e18b8a0faaaefc4f508315776020814cabb716dc98e55d98b96173439455d18a765742aebc69f0675575604d809705ad574e9a4940f0879574623895caab9f1cdc31094752841573600e800f021a06dc06455cb830e141a0f4c1e903b6078443695c98086020aae3c323064e37d2ae2c07506c2515aae1c5930b1617d2ae0c06307e956fe1308088ab7b174c1fb55bb80be07aaad7d47328f3094c12c94789ca307ec07081ea9c8b391472895af080247c2728ce511c913916add8e511c8956eead791deab730ff48225251a41e0ff491f509fa13e4944adbc5c7043956d6ada8317065e4562adacfb306323d5aad9d5b306320c5c7d055b39ea60cbc8a555b1ab62459c1978f5cab630c6418b8fc2ab5f100c1ff920a9ca3398c1fe8e50a8b719cc182455d8aba03940f551b18942516a45fc515269122f645e88bf0b4146ae8d58429083e46fa8d5d1b1084646aaad6c1f503ee299aad5cfad20b60cbc91d55a98c8a16829ebc2e501aa4f5c9a355a781ae18fc21e52a9814a13e420c4077806a092407b952b255201daad2c09b0511568e38e87230df94aee0bc83910e6a07cc28a9349103e206c40e884f0f7a1b2435d92bb063606929acc17703c64d62ad0c1f30349567e0fc948eab3b07cc0d3559b8e6a51529ecc73503ee4f64a40559987fa4ce2acbc2b70195565617680feab2719bcaaa55918cde1a32ac7c1b925255636aae958b8fba1e320a7c129029d495e2df9256aae3010cab8530984b64c22ac4d26f0e9d561e04d8286ab0b1d543ef558386820c02ac0c741256155fe00e814e90a3013c428557d8252051aabdc0350b520a941258214a6170104985814caaf3171c027824504394a962d492a4aaef16a410a55758c1e0a22ab9c5a7080609442f9557184b655be02c808687af01241eb530d8c1e18ca32fd30d0cbd55b6337956b82520c12ab4c84f10550fa602985c907d11d1e3a48746aacf4c8435c55658ab6157493555198b0a5462ab1c5bd24f9557e2de9557895a0f3a241c5970905554e0cf8b18aa9f19bc18240db895e1bfa06cc0d901b61cfaa7ac84f0d711dee332877aa9df4c3433053bd81e211829bbc2c50439077e38f81df075d4d763068412a4d7016c1fa51d98e621bb2880c6d703220e2a84ad10127793d0673c8f4108423cf2847c5230d6a37a699093489bab08341324dd180ca4d726e7d3210d69370612b94f488db010c024909508da4ddc6de4dbf86820bf4181446da12a0cbc236460180a60872236d0950086012440090950086012423683251b8d11b60068049008618046ea8de9212a16c433290fd090a00a4007800b1b7e08543c287f908da139420c8dcf09ce37426dfc2331b82556c6df4dc18b220c0c1a08dbf9b8236fa6f4c0490086048484790949bab0abc6e44dd1895a37426e0c2351b85180684a8043009218048478dbc8c0343f484a832f008618046f484251b811efe3df837a8c03002c00780290092010c1e684850c0137062568dee8c031804400c80106320c6c6de48019b8a0cbc6ef46018c3218342cb858f0cca0eec182830306e618046de8df31bb60484193820b011e09d46f087a1068220040048dd908d6014c26183f91bcd180630c860d0b1e1804103832f0b620c946ea8dc11b8e0acc13a83410f3649ac6df87850b0608542e382330bf6374a84ac0431bea012484a8dd6a32b53bc23350fd879a0f3a7d1c6cb0a0531a62c8822e90d3183420b456d8c321062225d3b104290f360238043009200a4006800b0b7e16f41e685b90c3a112c24880b7212a21a205bc00b001a00a422580b70922465205bc00b001a00a4225848b0922476405b907120d6161c2139057082e10cc2b682571ffd15b683095490ad6412c20080512aba1f7c3aa856d00f11d5e2b58458816f002c0068029089602dc248848b249e49d492040b780160034014844b0922476412885a3056608543c2878d0e821d4c3ab84910916161c7d1841708665574634813f028201dc00180b698d303dc634954921f93e8e7d19275084e48aa7d1c427244531a607b910c8897553caab85870b46557caa98c6908963ca47d582510566105c10a84330f0a1d04aae8fa1087e3eca225c5870b46161422584891e4649d478f444b88963e8c24492751f4955862a381870a993e6e0c3850a8897106422584168adb03c4231444b84a20acc10a87850e8210ccaae848908963e6c93a8f98889715641fc843f08963eb427c84d103d615b42714c699e4e3ea463484170f0a10cc3a0955d1f3e10fc7d85553884e554a634c25118d1268618c8f5e8c3b00a4006800b2aa21874aab89a12abf39dc742832b1cf926864d095539f8a3c9c1958f8498d308541578f849343161c2d185852aa63ca478f89a11e3655242138f1c934319941dd85c508022684213842f1e3a))) (q (q (ReplayFast.packedGroup 6 0x15a2a03d407146d58a60b781cf0341589e341868117f21bf4607562586d62a7a585cb0b10a5588e0f38110906f20dc03c46fd8a7e1bf2b10c201076158668cd86af248121c63618870ac2f0b945e155f1946e1b161728bc88b071b142c1554d9dfe03dc732541997960b9451c46dd83de5062073c71d01ce553436e83aaabd7559c2b4555382ce1b8e11083548dbb1b742db902f05561c7437183af24ca08040668e992aa61e94344814b1e4a06645388b0f827e2c3aaa9d02f0e461c74381955320cd4e462209286a4f70bb450346e38b6e40bc36c86e30f4a419a7ecc4af09c51b761ac87230e3a1bfcaf882ab1fb2303c36e86e30dc241ac60690610d7615ac42a9391180d3f66391871d0dfe57c47ec82ab06b2195c97783af24ca0dbc0f6820124f630446058bdb29eb53d42b4527b85561b84837906124f609840668df508c23a7422280f720960ffc516503d8d3e1ae281bd5eb207a108c81b55eb883e10a482854f5903e1a7ca7a4fd985561c747ec8c0f16e21b841d78201153e28d403780891be93f6615587230e3a580437083af24ca076410080cd01123a746fa80f7142a57ac11f838b2bea3f62af8d5f1205d583e02d92fcac034b94afd55f18b72161caf855ffa64215a2afec62116e957ee5ba82ed14715536073871d2bf655341d555fb8b6e41b2ac1c7332bf55536818954d20e21624ac155fb8d3e196c35c95f9909e20faaf9c0e305a5560e391871d075e0dbc0ec960f2c2e0e22aa6c0e70bfa41b276ac821161720c432d40e78e3a039c1d543c996e22dcc2f38b6481cf177c2c383c901ce2c2c15582952c063f7c04d8287059e099cb0e90289da73b5420f8ed2a907038c0fd8116961719542ef85872906560c2df95f12bf62c2c13395f32bf25534749ce93206e109c7484e93885a107c74955f9a07210b474a55f38e4600fcaff809b279e032aac1d4830bbe161c391871d0dfe170460795830dc24184aa69057084e3a7402395ff2bfa026cb0e8266a907161c38e94830b7e57e4af8d023085a107c74790272c0a40a2a41c5df0e461c7437f85c1181e520cac1d0330dbe1a1481684ad17f1039e1e485df0b0e039c818960305223f9c04d8287059e099cb0e905e90b321648da40e78792177c2c396190b7e41040738b0b04ce417caa690552b0600fcb0055458136032a585c5890b0e161439195f306820c0c00b818904620b3c1c540e78b7e41042ef85870e461c7482f954504ce039c82a8b0b0e0653f4ac1c4211d352c2e81884211d365874ad2801d1fce553c5859012aa8b16fc82090310b12161c391871d2be23f9cac1901316161c0c34483131e4e2f8c74d842120aa110420b8413001a007429e814697c706e4aa24b0b86ea2f8c1cf9265161557e6afc8bdeac330f242ef85890b0e1704838961904ce010cb07905f27865804aa68e9b20aa10942569068ac3f00540415619a0e240c42c485872c1e57cc1a09617a4ba58461968f26ac1f40c418a832d202655ac79355fd8e46011cafe95feac1707640f18110ac134bbc22f5205a40a48c42108f0cac0316242c387230e4e57fc04d8287019e032c1688185021a5802073c5870b0a110497a864f01ce105ab00c389287a0d0c0968302abff0e2ca1d818d019d216676d842123850f261e486552bfe090412b885905560a547e695f51fbd21662c3960110b216fc2c3871d2bf22f7cb04960aabf30e44afc560b9f9e3f4c20f954d1fa1216639187270e3a1bfc60794830dc23f646fa88592be558062c385851f9a378c9b2864d2c0216fc811842d083e3a3c9699026ac03177cab885c0abff161c391871d2c262dc437f960305560a542df90231fbe107cad290272a9a40a21e4c3c92062090412b8fd72bea3f9c14895fe8793417c81885870b461c8c38e83c92c060a447f395f501363f5c14385c70586580437f85bf208258746f984032af2581c93782eb2a4d581e01884032b13013cabc958900f15806b0090308793417c81885870e461c74b0596110dfe1c0c34485bf16e62da482085e70792581c7eb960f16c6585caa6905508423a6c04d96191be65876085961b807e032aaa6c7230882553420b5619809e026c14382c30c9a55e45b392870f2e41543a9840b00f22db4078853d0199585e7eb8fe707160b140f182d316bd583e1c8960eac0f40c42c485870e4657d47f39607293a2d8c1ba9012ac235844818561583f606eab09cb710c522ef2b02c44125a5580638e96050e3a4994b0056118e3a2dd41cf960fa4ca2bb2b06c05b07ed582e8188b710482095caff8fd6ac1316242c387232bea581eaf9838b068204c41815605873a0e6c9328b5aabf71c74afd8c0eac07580c15582a91d35580e74782ad20614a7e222929eabeb161c2c295f4ac030bac1d78201144a0e8450255ff8b0e16146f9805926ca556c16795f320263f9c1ba8bdf0bd22f82afec2cf2b0d57ee1cf95f9a4ca2c52a41d265290557de17285f0abeb0b3c1168015050d57ce391838707120b3c051828690b30d0442c55f1859e0a12af5ca0714560e6451c55e985c62faaa41cb152906303aa4ec5890b0a0d04aad8017060d5196771949ca78b07dc9e240f583ee03d2113c0eb044d4eb617293ac9b8316946e054598a2651629e5c06127953ade75b9464a8bb1cbca2e53d183ea4f422b3c3930acd) (ReplayFast.packedGroup 6 0x48b470090c100861fdc04182c500b2426a700c4212401212694f92190466161c2c2864f08c20b0c350825b0c02426a2b3c077046616242b3957b0f0a49bc42485e71c0216fc02180830096005c02c826506de0c0c51b82e52b6e427c18c907e9c033804761d2ef08c538062c291f32dae58342248421244121262b3957b0f0a49bc03b961f046628b4b1f82e50c9a2124021808300960164adb96da909311742c393708acf01dc2c496df1dce16fc021808300b209941b7856680ef08cc2c385a30b0a09b4133836f042e3b0c32b86552daa1e143c4879b0f5a594c700864f04625904af8804b084e01dcb66963e80ef195432b85a30882212403b8e589c030b0c16782ef2bb603dc7005653842e36dc77e96532dba1934b65563987fe58e2761c267042e09b41b78ec31ce23c2407b89ed145228dcb68c73310913b0eb7096532da2179caf845679e1a0c641978ec324ba159ab70d54d247a28b42f38a36adbf594c77f56dd88ba3bf2b6dc45d213154d6a9a8784adb3005c0414eed8f8e2112773ceff253e3c2477383fd1dd95b5e8f9923d07fa4832b6ac2152a5600bc6db56d3805e00d46dc56d18c9a099c11195bd08ba399491e840124194e1e54f807103ea0d641b78bd702ae4e1c0b956cf8e3a587c932816aacaf0be4515565586b20dbcb20869f2cae0b94b2a8a8f28d22f12b66c26d04ce398c1b782172d975954b2095f1109227b2315c62b0f115b260fc856924d349a407c46018b921802b60c18506060e22b5fc7b3067959ae38e83aeac670444b358118ac4f05ec9f9941eac031cb440248019002375c18b8e22a5174a2c6e955f5a336042c71a43318662071e38e92e48357574c0d4c1a9038e06aaae9c6810e5e1dd43bb884f10ca4bcc376870d2d813a8e01c82148663039cb5c8331046a574c1538ea9054a57d475155d3aba60cc4124824b048e521458a9601180e2a7c09c8c0d2c4e58cc3848175252a1adab19c8052c4f19f4b135601953e04e460687352789574e19894852ba557ee09c93c4aba7092412392ef2d7d4a2e18b8e1e900b1aec42a876b02eb05d40e4817086630cc4b638b70866357ec2df85b72c9e0b0c19882a71d520a941758eb71dce57d47518eff2c0e4a2c94f8eed07fa286a198d4852bf6593c326871d16ce0eac50a927b06b20cc22b3ce810caa3a0a24dc1cf03490cc606b81f10cfa1c8c38e863d0e4a4bbc1d78b6f03b2076c39b8a7d02720cc4b0087030d1214345b98b69268e574ca89881f07b22dac40284d508ca126a198c39f0ace50845b1881f07121ec417b8330abf71c741d583590e461c7497783af24ca1bfc0f696c7142a2dc45b78a7d15da57ec39b8139073e58ccb6156c785465b1615382a51db55b0e293942125aa06aab60c6550d655afe93d82e905da58c4a038a3302721ccc9e256bd8d0204e47c356bb96ca0bac50d56b98e3a4994066527bad720ba493d56b9940a0bac576564fad0a593c5b88a3505c22f1ab5bc7310acd5ad62c296b10b0e161432796b387ee03ac16956b1ad1a019432695bcad5f5a941758dd8ad5b130c27056ab89c6138424e84d4ad53062434a56a7986a0b7453556a5ad4a0dac1af89f0ad4b29341ae8a00ad47288c1758bbaad430dac5dd4dd99bb20dac1af8aba9bb331341ae8ae6847b094c11e8dd8ad1341b46f9840320815a1eb439688a097014cadb5007895a0f4278dd04b1e360c6c803569f813a032ab4ec05709a95a6e8d884e0ad0b5a1417582df05d2285ab4cd05f055a3a52b4bd67118815a566128c29155259c4609569385be0ba45bc56918c5231eab47d03720aa410420e9068ad1b0194116568b9bb209046f8565180c2594294bc69f252e4f42b44cfe705263a6a3c8c5c72af21e442f85687855a0a547445045900237d26e7d05f052a3f8a3a2cdeb208a40e237ec7230e3a1bf20bfc6811b9e15a209ec68128a9047672b8e7307fa3932049c6810e5a035c2aa81f50d6a2154425876b0fca075ca56882902de05cc21d811d01261afc09c813d00d605fc3a25685ad0a288416d8a40ad0b0b741738b7cad0727fc16e8ab0ad03018c26883f8acff0d5c1b8567d9c8a59ee5cb82e714b959e6525967183ee59c2b3ac2dd186a30645589675185d59de0ab86d4aceb07e4b38c69f02ae1cd4b385673acea288452e82db2ce62902b3ac2dd05ce2df45cb96738c9a11841fb8e44ace315a440f966f8ece1edc427966eab1300b4ac4566fabae05bc18d86b4acdb19548f9566b84061162b34c72d0d021ad2423c69f02ae211ab33c05900ae0d5ab32c7352cc707dc2b4566180ea17b46f8564fac9e0b8c1768a26acbf0dc41a381eaacbb09842fe565b951e0b8c53e565982ae4e32b2bc9ed146607dcaf5565585ca01c45475277a4ee0872958c7970fba4ac23cac795043958e6b1c8a92aca758fc326845caca30d1c117564f942a0b945af564d80e201d450a5645ac8a417ab25c42708751e563ca87ad05dd5926256938aac8f01941fb56458caa4172b21c9ed05ca2a3ab20cbc105ca28a2b0fc00d2c3d58feb0b8a2cac7b2d941768a2ca7574eac3f9504587fe4112b1dd39b0ad158e65f688491799214e0168de48fc71f8c42956378e6a57aab1acf0b01ee39cab13c7230e3a589ab19c0f7278958c64f682ed14f958be1b2836d16c158b609c962ba67e)) (q (ReplayFast.packedGroup 6 0xdbc13282212be357c4b65c2df05d6290aadcc1c71e6601dc2de85b50c36161497795b8ac83590416f82eb147556e603496cb2b725b341758be928d22f32b66ca4728d2296aadcd6cb2d9e01a431e85e72b72539410b96c704ca19341ac960d08c2519c77e82a502e15b2e38e863d06de09941d8822103da5b1c83f963fac7e0b7c1758a3cad8f5b1c17582e517895b1e51f82df14654ac69588600ad7339c45ec55698d7e55a2b2ac76b10aa40f2b0cd34502c53cce9778f329c3f37c418c8e1e9e67071c03b85b504ce085c136836f06b2186cb0c8f332ca7297c1758bec9e6701dc2da826d038e186c1ac836f04ce085cb0c95ad0b7a18f4b2582df05d61fcc5218a670c9a088c79995bd08c252d2b25ca3718122f640388e70ac3318f4adc961905d658e652d9671148d5866399945f2bdb48345e655b9a13e56e41758a4903ee41faadcca2917aa07d483f5397a72e10f2ad9c41d1dc1519ea33905caae307ec2ae554d85ee4c02953c159253e4a9c0b9553787fa3e82a20c6af288153960fb8f32a96b519c14790b9a1720ff485b5251a4a247d2a33d5b920714a7e0ac929ea89b073c42b5387a70e095c1258deaa83707841ab53ed82ae575a9c3d05d0492398a955c73524194a7e1ed869d098d4866417884ca41b07dca37520b8e6e15a2860c15702dd42f6ad88f249e3756cc78d476583de1d940b750bb83a610f284fc5e72da140d62018401206942666f590390806417283fc5e71e65039e0739524a0970dfc0f54fc1862e0cda7cfc69f06ca1ae2799c7371daa15a210ec569103e206c3db87f1087a08745fa4f09a7da05ba760d29502e501de38e92e500ed05c60b88bd9181239c60ab8e658e6e4e320b8c7330bce39945ea869f02ae1ae442a884b0ed61ecc0b88317067539960fb8569278a207c19795369cb71e243d682f49cab51342714e4b8e3a5882723c5c907d938061ac8be906de2a4c5f69671179936c601792a50802014495547f38b0e1614133826d059e0a1c1b794e486631cd413ac173252a1ad20f4d64b01f1039e419926f0c0101de07383312d7207a4b6380770e3a1c9451a8beb153e01c43f98dff0d420ec460381db04ea097c606835528d22f5a13ac0770c9a1c746ff83b103fa2c5454f86a103b6161c3f9961f050e08cc2d185850e4a36c413280590462020c1a9800f0052010402182150b821e14aa7879b06e604e42318e7f04ea3cca6d8cbeb0e3a193454f8db1088a37fc13283b100b207f40418b150082010c09c8fc11f3e0ff47ca4dff953e0d641b78bd7181a59c46dcd2ef180d36c62c38bc72c3e0a1c6d8826500b2020c020919b06463ec26d8c25b217e212616290988fe701dc51a864d178e2a7c0fa8beb00e203543f988490b7236c42208ee7153e01c49c38427085a391a6d8cbeb153e01c4964484984ce09b410b835906de2f5c606946702ae506a3f9cbeb153e01c411985a32da636e410a87872a9a1d0c22284411caa396c3f985b90842392a3f9c071046639c4133826d0b8a085c1ac836f0bde2f5c9e887b928cd07a607396b92d8e07a2327c2610d4107a622e81e885e3059c1aa41e981ce0cc4b5c807703d230342dc85b70b0e161432782c30466168c17882611cca3b04b128ecc85e3039c19896b900ee0b0c11985a31b62086e178821483d3117407383312d721fcc03b8a3517d62fcc06b85870b0a193c16182330b462124b068dff04ca0d64784952b0f0a1e6c9378e01146a2facaf6863d0e4a2a7c10d83fd07b6412c8448bff008607a426a849f07a1086e06b908d043610f2784d38704c937fe2c2960d17d6161c32782c30466168c12d8dff1d8354ac178c7890f5a0bc26ffceeb1dfa3b341fe8ee10b7e3c043578c0c90930b0c198823301ce168c1368267059e4e1ca9580f70f0a37fc3cd95da8fe701dc51a8beb0b0e161432782c304661174424421b84361fcc3b393d09093168c2c2923d1dfe5534abd960d0f0a1e1c906926f0e8617141fe904b0bde47cc84c85bf2ae2586203bd6c700ed195e9a2868e843b519c5e7407780ee087413085678e3a0eaa10ec56700ee0874760864d2c7e57c4773864d0cae177c4244ec188ba08762d1823300ee16e46d882150f121eb43c285670cae177c38e8725043a1934b1f95f110921a841d881db259e210c22496aa843b195c2dc82330b0e161432782c305de087407b92c8843b0b0c2dc85df1b663b8410e8263042e088411196392b7a3baa10ec5b91dc216dc78087f924de08cc2c4858506de097474f804f043a15fc2e48eeb25fa0fcc00b84c309920c0c77c8ebf091a52d22b3c0770b6e159c1308ee71ccb4904192919a8acf01dc2ef85672c121934b1f95f10e663b9c424d2ef2ca9159e2d180770b7236c411982150f121eb42c385851cca55348f98a2d05de0ffc161920d0c9e112496740778466161c2d180772c3e159c32a88492a561e143cd926f1d8211743268441084e0a1c85d95db058a424c12d8ee78d42118a760c6552c3e161c700864d050e42f4aed82c5212e10b402c95c923e138062c385850c9e5834161920b2bb642f41678601212d212632a85891dfa58242208ef3109216fc0218f0b0106005c02c826506de0c0c18c8ec09093107c772456780ee587c11985870b46159c7848035042a1e143cd926f247a21243268441050e) (q (ReplayFast.packedGroup 6 0x20a426284c708ca0f8c1f0815d146e1e54b108359291105762a787230c7a035ca08874b081213c40bb850b1809013639b8bcf0c9a1aec948871d0466191c32582c300ee18f40ae80f12c420bbc1ac87a90f5e49bc3a9804d152a2a44b8b8a992e2219f434087091546207c9a2920b03e629c2026c1f728a64e34b15802d00f20134028804f0439057639b8bcf0c9a1aec9488bd30a9e1c8c31e8a95152227b454c83a502ba1a7c0fc80d70ad2504440f881b08122024414874b098a13c40bb84650a162a6a5e9cbcf0e3a0eac35d92910e3a0d64b38873703ee514cb158569103e213c5e99455065a5b32948c36f273e088494852b1ac1a0fdc1118262979f2fb45f492b10e4a1aecaa9871d0c9a2a4cb8c873303ee15a440f881b109e1fc45e795a706ca09ae906946904d640f2ad3cbcf06b259c25e7ca292b4e2f3a958cbe909860b0c35d823325621ccc39295532bda2a4ab8cce012c415c5e45688af0b415c564a4894b0b4124fe49d893f0b41554e1b79552ae2706c40674e719ce22002b68c03f010d1c26351815d0e461c9440487b70e1159360fb96e52da2207a823d04707fe40fa35dc71d25ca1aeaa9fc69d100e54faa5ad54b078611cc771540788e6138a35dd2ef0d76501cb26808900ee192c2fc864d08c2398c90393f98bce17b45b84b0f961e2a5c0a08a708e1313149fc846505ee19ea35dc71d25ca52d235bc6bb0e121adaa5ad4b517d55bf634e86b8abcb01dc31a5407ac622a7a903d40718194776af2825328e5373eb7e8dce9c9f393c903840323b95c36398970cae231cd434f86b510aa212c41187e50f6615a40e581c9087a180419e570f8d3e40f417c95eb109607243d995d6ae1b148c2b0570b8d061a045d457098e6a1a042b09707903e2074427882f0d6a1c349795705813e0a1a19dc7b906755c0e0f084d4ae0304fc57c56fd854e5bf2ae2c1572b894e5e0ae9396adff1ba43bc81a4adfb42fc147905ea7c74f8ca5451d98d024762adcc6812b714e5e1ed86a3272d5a1e270968709c55bee0ab96f6adf3092c11a8dfcadef1cc49c6518ba332462c1fe9180a12f127c26a4fd39fa6425aa7ac1f329e95bd6396852303ee5bcea02870d211d5a1e238954aa12f417411a9096a3b31cb48ec5341a6ca4d028ecc52303ee47627e9c24b04823f4a7eac257047e09247ea56479c8a591c1334ea99d525a1ab78c05901055bbe39a86810a461ad438686e4a54f01c495356edaa221ad2b74c36b03ee59c4b748a0aadd70d641b786b50d3e27c2b74c0b50ecb1494a2641d1a7de0e6c09c81d103a61d92b73c13928e94fbe0fa80af02724fbab72c7350ad15b8e0588b0cadc34bbc54e56df86b20eaa99fd33f0ac55b0e09c81f5073e5b0c07b816ca89b04e41b58735289a58aab6ec1f5027202c4a3a56db82ce0d5ab00c6812c014d2e36081f70e62148c9e28569271a501440d81cf269505b609c839f2842149c40f881d0ece1b240b681cf2b415a0e285849d0a9907a640d88210fe218ec0f4567d84923c92a3ac39f2d8547669f191d8832f1cd4340947480ef1c7497281972cfa2a7c03b96830c9a4bbc4ff8a9f02c64d1453b80cd08be0e6c0578ed6acb7596c17482df14fd58c6b6d9630acfb1c74972967cadaf42f478d8401100159f6b6e82eb05be01dc2da96d7032e186c31e8a0113ea27bcb3e96af05a227c2b6ec0772dae1c740cb861b0c7a2a4c55096dd2c420d641b782d115215b76b6b819700ee16d45508a930c3618f44f682e5151e59f4548835f05a151d62939421073e51d2b6bc71d25ca065cb6b96db85d20bac4f556d7832e58c2b6acbbd05ce29b25a3c139027e2d1a587c139161d5b4e5eb946918195b460ab8767109e05cc12b903cad9f30241b28bd4ab135624b1556b58e6a59c4595839b2d694e269c49468ad9b59c451496b524ca2c22b5ac1f70ad2207436481392c564f140e780f703414c969929348ad475a9c60655fbabf6301ab3ec36f04420992b3cca1f05d62dbab3ac1f703ea287ab39d40705d25a8ab30c735177539c612b82491ce156c60bc8764a17b56c4738d0bd1ce241baadad5b520c23c7c18d900aaca70144a5f9045ab0a01e2400c8012089065e9778196ab731b9c38686b49bff2eec1738a6a8fe7084cb3041978e3a0eacb298197038e56e46ff83590fe61934b3996a68fe701dc2da84612cea0a8c14882a91fc61fcc74a567580ee16d481482a521623b5c3f9d6cf0fe559ceafd96752cf1594eadc871d2c7b0dbc1d555fb94ca0b746174dff8e3a37fc1d546ed8d021bb2adcc1c7032e01dc2de85b50b0a593c044864d08c24e1c5b88b97144259ccb3e909900e2002c07596b52d620a94a43808b1b65560e09c8b2aa4f71cd4afd4197a5de065a168c5e72b05065e0e38197296a593c326808900ee16f42da858508c2391484c938707b25ad4b5883f705a2002ca43927b011607bcad682a516de2d9c50a87370ad2503cad355ad9b663bf42018ee0a96b58f417496ba9e6704e40b74e7186360cbc808419780ee16f42da85851e6601a40e396cf2b725b34af8864d2c1a4bbcb2995f10c9a11840cb83592c960bac5338e711499065eb2995f10c9a1c7413283b1059e07f4a338197296a0a9477e4197ab5a28dc6048bd917ea2c5c2a787370ad20e940ab80d7103e065c3b3816cad9b) (ReplayFast.packedGroup 6 0x23166178a95186d1fce0fe836f07611a8eafc86b6881b05c438e92e52be2103497796c6881b593c38e840c8c9720740e786c90345181e0ac869d0bcb0dac1ef458380ee178a21ec69d02b2544435c41d186ca0b420b8c71d25ca07440b8843d09e34bbc570443d83a205c402682eb25de27f20e8c17103a210f49778c96887b1c74972804d05d607440b883dda5de299a0e8d48525de05c41ee8b53009a0dac0e38c7314ca01c405781d087bb1c74972871d24ca05c421e92ef009a0bac524836507b910f602682e925224bbcb3c43dd8e66013417580771492283c0f7813917ea19f434086a314d105c638e92e50fe601340b88ae705d628020b8c64d0abe1fcc03b86bb0a9e191c325804d0e3a18f43928735149e232c46389ff159a232456988c51dc60b9c0fc80d70cc62a242b494112522207c40d882715761edc42787f1074a1a7c9cb843d10522b6c1ec83dd0c0e05c4531835902a640f4aeb86b50ee6179417c868109e2160a527c7350c9a157c3f980770d76191c325804d0e3a18f439282eb2c6227d494885e713e21a7c270817106b20b44af5862303e62e7a3f9c7f3149e157c38e92e50c9a321c63c80770d76191c325804d0e3a18f43928dff14d64a4403880d7189a4e5c648817106b249949f78b5894c7501c26a4a4f8e3a4b943f98a4f25220134175871d28a62932527c04d0e3a4b9495347f3838e013438e8a4f0fe64a44b57967114964994b5a47f380ee1aec0fb864d0abe1184b7288210c76293c0268a63011259ec02687f3144201c406b940b1bd5293e326855f08c207dc03b86bb009a0baca37929103ee5b9439a96a52ce254fc52793452dd151be02682e90c7a5aec83f861b054e59120aec1f72dca207c427873502ae51bc0ae9468ab4f0a547ef55898e6e0beaaa9c52510ad54fe40e882f103e213c1ce86232b7152d65258365027252d45fa406d86ca01b2a5ac67d0d021a8c536548982ae1a7cb3754538e6e0bec9328a12973f280c9a289e894c72e7c1738a62a8335b9434e9566a82f22341b28878a643143426052b191020bac48e52a7ace637fa946d6d505d20bac512509fa51a40f2602c6fb0c710136977804c980306943bcc77925e52fd60ab869f2dd924ce1e183bf2a9624ca026c1c7009924f6398813912792fc60f3811697a705647844b0b9e5208d4797426b83ce0452036c1f72dca4c84135404d809a01b46064567872203ca026c04d00da301a026c04d0acd09ae39a826a809b52140268b0a979f07641d74b0b80da2a7a026c06d162a0d6439a8139009a0dbc29281f72692207c40e87670d9205d40b781cf02ae068c07b8a28809b0134b274a9b8a5a5bfa54ac72d15292a6639986810c422c2c3594a9583e61e523aec17907221d724a2d33d269101b60e3806c928359540b7493d8a4e126a405c045028d1ebe99086b68d471c8c38e86a28f2b0e7c3ca449b83de4d2440f881d0ece1b2424d816e8f2b149c34096f28f0752441cc8179282d1c267b7856b1ed51aee2e585f48d471bfc2f1c60b0c6910e61b7962080db0134af88439009a593cb21863d0d420d641b796410bc601b49a294192c7e188416845e3ac9e1a8409c81ef06de59040ab83590e6605bc3b58855207a179cb1f4439809a57c438e964f2c865b1c206c3e32c7a59021f1c3652ce107a632495a880db2c1c1728a06809b01dc16186bb046601340f480f105e61ea43d5926f0f2a250c4a38ee30cc619345f986470c7a30340368c0717d618d43518c0f0e5a135c5ff8a9f07b625144a08709253e131440585e50bc61fd43c1840d087101b654f8c0d0e6a250c4a38ee303ee01b45ff929117ae0d941f1881f2dc901b60fb8c0d0e6a1934323864b05861c94036479589be013454f804d0d7608cc16181e901e20bcc3d4926f00ee191c325864d0e4a36e460682c303ee1cd4036c5f500da2f5ca37946906ca1a7cabc95ea83d3013403b86bb03d22a7c6068795180e28d43268bf30e12135c5ff87af17d524e6278843a8f5f07d49534795946a07d44a189471dc6303439a96e5103e1e545ff929117ae0d941f147958c9a2fcc51a80d70c7a07d460696e510361fc421e83d9128652d45f580712da507a697781e88e130d6435041e9809a2a7c03b804d146a301c0fc864d17f22fcc06b86470c7a2fac23080710c6a0f3c28e83c70ac607a48f9433d82ce0cf4aa546fd80260084067404da5de0132351d49f0df91316a9f929e87c7213c384867d28a90f7e09f86832dd90cf633c835685f7055c0fb835d2c5901b6110821d02ce58341ab806d2a950876110826682bb562481e40d985ee0e22036c211078619e42d0404d8d7608cc326863d252201340ae8bf1153a2f540ab8939127a0b0c60496cf0bce1ccc84f903d10aa212c3b587c70fca1ecc9e895d705de1ea4937860105f610f4203806d01b10576270864b00ee01342fa87370d764a4438e82330c8e1934161863d0e4a05c41ac815d152a2a8454885e70d3e40f4af588551096072c0e481f90fca1ecc21e833d07be0f743ca4171876237540ed92b109aa0f0c27184730b4105762fa929106b205749728a372ce228a20aec35901e201c4230964b02e2179c82e404d97d22f3c32686bb25221c7411982c30c7a153c39b804d18022a845fa8bd902b207dc1d286a30ad2207c40d88090f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x51523dfc4b109c506ae38e963d03551c461b5893c8dbb04e40ab836505f205e42b393ed0e221efc3da464b8c4252a20d5d2ef038e1c7462c96f106b20ebc0f681d90c9629240d597110dba0b945298b528dbb2c7c36e969694a75aa436ec0b10db906ae524804d03560b0415c8c592de20d6438e83af03da192c13796f106b2071c31e87350c36294c554907f29162ac453b881b01aa4b64165821704ce01a4058852524d1294e39a9695271241fcac1949494933164b7883590e3a0ebc0f6864b03b2071c53397111492055c50781392e3605bc3b187b327da0bdc17c930114a5299e02681ab05823164b7883590e3a0ebc0f6864b0c36071c31e8a6713fe41fc5544a67a71258e483f8a4a8c97071cb898a672e4231243254c59809a06aca0882c0989356240588b58955745ac8bc841f22dd29a601f80c894270e7c531476587b2552a0d5c71d24ca06aa1eec3291f6506ae3b280a9038e1c741ee81ab07564bbc1d7835906de5c440f681d914261b765348b53189204e40ab86dd02de1c2c3b185670f663164aa693ec94d31ccc1728b1f0dba305a509c71d075e07b4977971107560d640548a65141e292439986dd82ae04e4391871d17ea05bc33e87630e021ecc28693ed062a1b720d5c1ab038e1d9497797109417212cb3441ab8eca071c1ee836b038e1d941ee8a0b2a62202c0d592ef16a6326409c8681118a14bc624836f1eea1e947b741ab81524bbc1728b1f186604e40d54a0b838e1d941ee92ef14151e0e0f781390f05282e054971114ca283c534813906d606ae297839f035521c6305863087bb0f7497797208f2b07e4b7247658e3a0eac026879506b20dbc3b28a132e3a071c38e81f924ca1cd405494f50ad2208431d88711562035407c806929be51ba438c1f90e6a15a440f884f0e3a4994391863d05ca19545398aa5032e0e9434f8ab50d6a19f434183af2e321c0455581d9056e14e497c8aad10e22a9a3b2c71d24ca284c0fc80a92ce2282c17287651655282eb3881f90eca2c6a3cac04d038e284c505879493e318840cb47958e3a49944f481f306de27c434f83a506b21cd4391863d0f2a15a4501881f109e0ebcb7581d90cfa1a0cb8c870113f20adc29c92f913f621c44f94a0b86de0d6438e9265015207dcb38876514155cbe31785a0ade309b413280591fc55b7e41786e4a7131cd49c4920c9427071cb89871d24ca284a526c265007e5bc2509ca1301521c74b6f864b8e3a0eac1b7855f2b122d6409c852503ee158c325933e94271c74932871d0756071c5358737142604e40fb835906de29340ab962aa4d349a49a4571d8e3a5c741d554198e6a5062b96d53110155cae34086b6ae5304d4240520fa3ea483c1ff8e669c8f014c7235727807e020ab92c1f92c6d56261728c311646562460d571d8e3a4994b8e572387e2019ab8ed2ef2e3958a60f781392c515c762e585f50b121aec1b7971cad535aa41729697963e305c4628c32ad2b5a541729696ae4330c41728c96ae3f31e41728c28ae3b071ca98846310165b2618195b4a71f1cd4038938f03a65b22b8dca6913fa29244628a0eae331c8c38e86fe94cf5c4c5358a1314ce562452654f58e6a53d40fc8569103e213c81e8abb05ca2a92a7ac73513d253d44f8571395ce2acc1728a00a9db53b403d5711955e2b8417289fc955327d456682e5155157ee15d83af01360764afd56ff8022007c0645639ac72297aa6fc00b29bd5bce0e084b103755ba61fe9524adab5adc563478385f21e0ab69c3fd1e355b3e2158ef2ad9b4f3c31853e38a4e4f8ab5dc5bb0c615ad67dd9067062e4582b54cb5319322314624418d831a5aa2b57c20301ca115c08a56a386a6096c1ab567b814656a2b1dd63b080d59e6310907eace707dc198566f842204c434a5655a2b20c44830564ba05244b418c91caac8b04ac0a45643a39219548e35641a4de50aaa2cc62128b158fe31092c4ac6341c43bfc77f1e4d05c60b890bcac5b19bc181562381ca113aafdc723071256a26e0c5c51b8157e602892ad805e4ab2af8c36b152957b6242854cab53184c145553f8aba116235dc5b70d7554460fd80c3022152d62e983f2a8eb076cb11546f9fc6099a5f8c1db17e1514e1c4828aa82316d435d540b8a164fba7f1c7230e4e1c747f154078c22105a736c5e71cda484c1ff91faa7df152c26053e18132025c0f550bba68a033202fc05f07ed131e34e83db2176131a9cbc0992e2542c605181ea9fc74c1c1184dff83e651d2648c1ad019d321e0ec93e098031c8c381404d838e01325cfc12b028d2b6e858902905223f8a206c1f706d62b4a135c72d0a464d220b8c67d0d6d01de0ed826a809b013403b817105ba0b7c4ff417182e201dc4f7804d05d62ac203bc40d02e201dcb5148c98a424cfa03bd2ef00ed231609c81ef0e5a1a045fa40779192013446282dd081a05c49e7807690e3153c43888be80ef57ec39a9345142207bcb2780770e3a58f4a5a4a638d7e146c0bd8c009193232420681710e3a4b94afd48c9919223142068a6295a71a0439a96f294c71c74972804d05ba1c749328a10919323140e3804d05ba103439a81f714da0dac3ca48c5881a05c461788c5268a10340b888c91641293e292935291930dac02687350736126e09c8525093523161b5840d02e21c7446292651641) (ReplayFast.packedGroup 6 0x58140778de6a80b149c0f994048a6f061c0ff8537037d4d4e0ed83b09b7707ec06181c09b5736ac6dd83191b4d063e0f993528317063c0c5576b807e5daabd7c5cf0be94fce9f986e8af5b08041d457ab8b6e17d2bd4c36b11895e9e2578c8a8cd719ac33695caaf4b064436b8388af4736542478d68af4316dc34557918b120f3a94bc3c10b765e420c5c18b004d113e1b29296889b52bc08c41e7889a113c39281e709a94df6365850a8da706449be46cf8d9e1b4c2d0579f81ca114abcec04924e51f3e2d787ceaf37029420c5799865e341a978c0e525e15e5e2a78c66aaff0034abf57958992127427a95df0b2e11eabc9c047013a0322bc8c60d0b415e3e65f978d865e3302bc5ccf12f130cbc684578799ea5e161978d0c8c130cac6aa40958aaa154404a860907715e0e2c78634af0335041908d4caeff13246be577d80b6021abbdc01702915de6094814caeef55ec6944ccb8656332a3e7c48d07961f3cbbac5510aa61994233577382121572bb8c32d1a995dbe0dc9330aedb33fc1958d4caed70274013576982565772a6bc5550aa6535abb3c7cf2ecb15442a9812108d15d8e3a094beaec301441f343d7896a0f5abafc0e52ebb080408a575b8e760eaaaa0c5b32a815d5e0158078adc71f7c3a0878f10664a9431295249deb082c77a456d814e15b26f3c0651bcd54f6007953ca4b7496c1185047aeae0cbc18c8f50a06b02ccb714de59bca40d48234de78bb60fda6f2cdf11bca0ff46f3575997de1a045f657579e320c6c80254a38b1e161c2fd53f18ce60c024dec17927424fc4a5149bb937626f434189e693771a1434089baaeab3ef47ca841d1f513d1e03788008ceb3fe41978f468ce319d43388728aea716f493657518ba208ba42ec72d0d824e8442e86e88cd319ac3348728ae5f096c044531d84ba4c729a7c62d2e5d4b369a792cca84f07d4a13574f8e6e522aba6c5d70e515d2eaec85f4ae175d2c2fe54f58e7a499241fd70b107d52d66e882d90c9a52d2923cbed17d62d942f490bc974f52ac013932d00b20b6241fcba70d0a2efa351c5e70d4620fa90cd22f249a139c923483f8e6653d2263c63f0e66179c330883f108a20242634f99a4321b9a3f2cf991f5d131e3f284c6ae97098cba4c5d10be95d1e2c885f4ae8b190441457438bce1ae2ba0c59100bd0216042805500b6114ab88c04907a15536399954cad6302a415f5695849254aaa94c0510caa169412b85c5080254a208fc121023e44f29e5c19b033e3cea7cccf8d07fa3e627edc12d27953aa67548fdaad1b16ccb885085837242129f6c7392d294dfe1b293ec867b1ab419e46438c864dfaa95c5ad2a550bc635682f0ac0b176cb4644798c2258120b0c16108f102de24280b6a11f1cb4847569d80b65a72a07d40f241517562ea96b0ae7f1114ade4c6f98e631bc28a8b3cae7b016c02b8f44ae43466c766842d230156261018556a4c3003c00b8086853f0a7cac44fdb9fb65c8493082991d715c6e0219006856b042c160429fae360ad414f82b11d115c6eb8d8e8f05363a9ab8dc2b32e355cce7e99732ae77004400c8086ae73016cade57378b6a18d2b9ac5bd295d5bae2e984492c19444620e8eeea05740ac24690329e433c84832d0651e513c8624684991e4121aeb75886b22215cce7fb9109047641dab98c7332a2541e6071811081bb03747844ef58c123bd43fb465f8e6e197a7eacfd520f154fe08c960b28ea54fa76ac7371daa4d22b94c49f24e55c867ed829b24c15c765b08b6f14fa51a45b948c983e604ec464571b85420ad47ef533f83ee4cfa90dc40307fe486ab89c5ed0bd62b9ab7cd0230842409a997d32f10d1178e2de85e2ad17083c15d4fd59faa5be4b45528f9eca3dd42468f6c9bef09346fb4dfda51e093c11b8dfca51f4a3c719508384a208e484157118b56169c83652018b5216b42d99200ac0f1754116528f847637e28cfc2452c0d460e8c18499091e467a8c1d1890922460a832c48f20c9421602284a72c8941e683c8e0f210a377283cd079251e3f2283cc251047241e2b78ce0f049e3772b75d111092212648785543801e550a842c251047637da6fdd0851c7e378c11d8dfaa10b421481782451f99421611c8251210940ee81d8f190922410a851d10b0536428ab72d54b09c15aa65f88c87022e157402f56998c8a4b2cb115697a30238b42019198ad2b14fc2ab567b9c7a471c20191acac7b19e4b9456398072372a846c051009e4232ad0d699054e3bfc1529698a4a73fdc1598eb2852f0a5cad050a5a1de43ec1fe9108852f494c85282971ff9568685090e705363fbaa07c73729dd4ed6a0793b4a12f138c84b84e0ab230d945fa55899db642cc14c9030ab07004400f80ceaa9b482c2f394eea9eb179c3304fb59f6a12347c854a982f61454ad04f4589aa138219cc69f067121ae4358f44a6b71cdc9ad465f8cbe158a9eec1ef27b911d6271847509c151be13b943aa71309dc15d47c5a8421f149d051eb8b7656428f3c69f06be05fe39a817ea0ff1a0476fc7352bfe566a393c6110882104a309c7270c260a2cb3d809f03d53b06aeb81cf06f5293e0fc8a4e90833b7c8f38841085e10ac8f54a4f8162293a62cc20f0571024e1b5869d02b2024a624c053043d06ae38e92650355299e038817494a701c4524c1591d82)) (q (ReplayFast.packedGroup 6 0x386227cc42d016e085c2bb84f92156109c89c842f227e18642b684f725522b669418db089f310b405b84f9226e4504863863d058a1e743c98601046617f22bbc42d016e44ec27c913708ba109c89c928721560a848a080a9218e58cc2bb85fc89f302dc2169141227634ec217913f084e44e421f92fd002a018c20a84f903d615bc56c4e1d8142110c20a4e198c7a431a6d8c38929ed2b6621680b708b244ea40ac5910b1217d23b7c0b7085a10bc89f913b24ea10b405b842f096244fa2bbc08f0466097c83e900500a60b1401a8576816f10bc3b780b7102a5c4205bc42f016e1dbc7ae8e1b1eb520561e984bb0b7245823b7c0b7084e10bc40a876f24c612b47ad48158b4a10bc05b88150802498c7ab8f5b1e260acc12886472dc603c4aae84332949205605b8427085e205456c861d22ae53747ab4ad99ea653748a44815a29e53747aa461daa9210fc936800b001a53cc1fb43cd887e0fda05bc0b70c3a12cc1e6461d895a02da1e6c42f201e0cbc8b240b7816e003c1e840b7af2220540348137084e10bc30d80a9016e2b6470d8db1079e533c1e8861d22aa0f348a64ad9816e5e4440a8137084e10bc05480690c3638646d885df079e533c1e8861d22b502debc8881500d204dc213842f0c3602a46d88ad922b638642ef80b695b3205409b84270c3602a470d8e1d079e16fc1e69159092245521e6c5872a920f4400683cd082e45748a3843308022b6270ec069229a02de1e794cf016e0f426d8d2ff099236c470c87f522a2386e2dc95569c334b8c8b04db19b6210048a487f5228936c62d292ff098636c43fa8e19201d36c62d290091b62451270cd1491b630944b7194be95b31694806914704a25b8caae4ad58866557240ac427085e1dba3fac4f509011dbe1e793c307a2161c70e8e19001a0f34aef8e1a8ebb0c64195832f1e9d1c0e381871f862e0ca489a47039f0e0c447b046ed8d3a5d0a375c1570ede4dfa374c1f101624eb2349c39f0dd919ae28d96268cd3161c2cb86928c8f09446d8463d858a576a2adc5b50c610dee2cb848081b30dec57380d914020bac550934526da29e456392ef262605e41c88ae30a4a4d521bdd3cf01b10cfe0ef86688397156c9dc40d9a5de0364575970d15c503661bd8a010396038c16c820125de2b8c575881f103620743db87bd105e18f453c80d9067e2a849b792e52a222b1c1d4871f07264d6412d965e867f2bac398839d0c52148c37540d98d7a1b04563946f030a2a8406c833e8c7b2074417881b0f7a207c3db81cb06f6280407182d704de2bac9778ae30e62149c9d0839f158e4db45508629283e1bac56f81910c7a0cfe0e580e305b2085c100870d0d7e2b7c2ac81eb02a60cfc55e939f15160ba4573463d95d6072c1bd8a0101c60b5c137881b0f7a4e84563936d15420e7c9778ae30a4e2074364863d016a06a231ec81d105e0c6ca2e8ae686f72bac9778ae30e6207e41bd936d158e1b0431e881b103a1ef4364882f0c8e29e4293839902f252440d2831b0dd1191e9b68ac70d82072c95c8ae706b20bb41c98a8b25222af41bcc2f906f118f657592ef15c62b9c287c523268d0dee55082eb15cd0de640f881b0f6e1ef41bd8379039e09bc19b821705a913ce2c48630882716ec31a41cb83964bbc57141cb83962bac29181cb15d64e7457387370e3a18f4209865f2692186c3118821154218ec0e58aeb273a193456a871d24ca4b9453c8a012fc25ac49d1441383e6499453c41cba73a2b9c31e850f0396186c32f81f9279e28020e5c75d14f2143c9ce8ae70c9a2b5439b86470e3a18f49688adf0826102c0e58ac724b22a8431291028397102c361817d270613cc40a81cb0fea10ea287c75d14f21c8c38e88cf119a143438187010b76527c7718ad90cd6143c56f475d8a4a1d7455081f3273a2b9c31e86250cbd1d7657381f30e6e14949a4881d0d924e7431e865f0c36233c466936d158e5c64a4f875d15b14e762af96d515d64e749a2852514f15b56a428a79009a4db4b6a57e184de09dc3e28ac6ae1f09bc1bc539d95c64e749a28a78a73b013457393cf14024db4563817907224c4c9aa437782f20dda25cc4b927390406006975281f703ec0e5810090271cdcb874773874a055c3b944f3a692204c27957df84263772beec39b26f55f6e12182450d712b5ebec92ef15ad5f662af84e2afaf1b3416357d586363ffa325c72f0c955f4e97784e2afa31a0487457cf8b4e53be2018750a1630e4c50550738506027c8584237846e08e47024df79bee41caa30c2e50c821cdca77974ea51f1cb4a305183a3064a3aa30c21928c15eee8d591c8a5af0ef4be097baa09b4b5c82657cda3e210b491e57cb8c1a1062be4d04722860c5c7cb57c7885a417abe2c5b5294618c2a28d451181a18a464e57c38b36163431857c18b32162c31857bf8b1e5ef62c385f4af774b3c2b58840af7310fcb0757b7803a00340a356bf8b8e17c2af5c7350bda0d8c10c903d2bd6212c0e4c1c92d7d4f2e9e58e79033a3ab2bdac0f72a5115f6162857caf67026cb0e4f59af663d842468f58af671264247915ea4ef16f4a64457d811e15de2be85790aee49dc139457d842a54d43c2857d0f3609ca8dec5a904a24a949d891bcaa6b54d410a4ec1951204e45804a0b86be0be434f86c114161ecc3de8ec0af63) (q (ReplayFast.packedGroup 6 0x42746f3808900b65b44b5782ad260a176cbd8820d077e138c0b883530c1e0ba434396ba86a7022402d96d1010e010c1568353087e4baa1a9c0892d5e138c257884085d316ec89041718112016cb6882ad02e24bac08783a882e3016c0438043008242746f380892da25abc0b884e31ba2132426082ad0f3e059cbd8956525c208040f583af279e1cac174943d030e42f42f485eb01b231d46298c7118fa07dc1c9945885d30ba42a5819106a60b0430d90bd0bd217ac06c8c7518a631f459f81f707264f8a1a9d2470bd642f20b8d09d0112016cb688087008601043cf8e87055a1754bd8956500d2101c3e38dd102ce379c982820120960d4c1ac81708f8f4dbc606913f0426580a203d09d1ba2379c044805b2da25abc043804300821e7c0b38e87055a01a48a2835306b205c45738c5d192e1f1c9a584068f8f0e4c203d3cf193905c66f396af07b24bac10487e30e6a05c412585ed159a59949e28e93103e207409c884f105e2cf4b77934518f505c60b8885510461f1cb32840715991f8e63985ed02e21f8c2035145a13a02243cf83412f594276156805b27fa56f416c80e3011128f61718a3c9fa310fc43442ad855a0222776cfd1177519c633884809a7745145da4c85972e0b945bc42adac0a016c03483d90bfa021cb6894430082010c64282ad04024f3c84e80e5022a10fc69d914f1dda455439a9665103a455c417914717362bd429186210d25455eb508ec12789455677681f7177e05b4581514fac2a45360c2951aa0a3414478e84af09c2132482b84c329e2413a8a3d1550bce07dc2039147151934ee56c8d3b1b61427615693cf00b65b441fb85850b1e518a7e3c48509c53bb65428a891516455c53742ada27e3214156805b2da201a41ec914f1dda0abcb6296029ddb2dc45b98a7d03ee4552156cc8500b6510cb6885fd2c0a01a41ec8ad9055a3bb4b2d82e30e6e07dc5e48fc717853bb61ec8beb181a2a7c39a81f71f8d3a1e2eb86ad29a10ab61528293055a3a1c72d4c85a13a01a41ec93cf25de32145dc8bb7172a1cb45da85e70c8218842038eed0cb53216b0292ef213a016c04380432da217f403483d91b620b8c8b08c9718e632142f6914ca2c32b641009160a13b016c04380432da217f4b02820125de2dec56c8db1213a45860728115087e34ee2108d3aa13b309461885ed279e0fdc2c88585186630c4346868120de08d484e515dad6e2cf28adc69f2bd5453e8a78b96a2af07cc8aac7370bce58ea8a8caf52d6e2e1a8a7d69316c92f765ee90b117a945369d58642a293204c9674fc78bda58ea750c52703e64b12743d4331f8e09047f24ad99d0e08d456c4e879d42092c7435147a7365c32823c5230a3a2ea2150d0470541451650f82e516f545060ab836528ad44fe9e78162a27b29fc17289ea904b20941d751398b0a545a806c5b3201944de16693d32ae944d6953920687631c6c1d851219dc6168430782d6a0970d2c82550fd8c16183c9ab508ba7fa501c84550ab8b0e542a84dc1dd0e3a0b5a849c41f2321422e94382d4a0fb09ec15d5035a4025a3482085a5207d403601e900ca02359b48f8500da70a0f2a804c35d18353f5e9fe92869fa32dfc1728a229f9f0ebc38c838a9eb71ab41b84f558e76556230bc6170711017e02f83889ea70a5416286052b6e000c1394f4faf9a3bf272dce5b0482092c7eb4e5ba0da08d484d47938c1e1e4a70ccf25062640426d8cdb11f9e090481f4db1849608d48454d3b9a76092c11a90929a77414c1208fd0823f165c08f4ad984823a62412c1dd05b1204e07280df082d1e8633692968f3b0b0404d82ba8f2755d4142809f05b10feeb02879f260a4a6c1fd477b8df65aea3b7c0e305b1197687e83d08c7b183c15b95a48bdf482c40f87e1289d15de2f58737259913e641e865c855f0abc1519602855f20947fe82af1d71116e35696da8777432c18b8f4c85435f24821422b89ea58f2105c5e71025047e13d8ef0816f4654a5f408da06a28b2004c42d016e109c89c913b001213e411580a721561814105808d0b4a10bc89f856b0542401401a811f09c50a8605b842d077644dc21391390456029c85582a10012014470b94432c3e08cc07890c7200a195472d957a877710b405b913b085e44fc2b58427227208ac05080a5002a34ec21f820908b60fd483e83bb09a2013c0f5810f1c2d13e62e385c520fa082489b43bb885a02dc89d8427227208ac05390ab0012082483e84f9218d047e258849d095e3d4489e9143023e0eec3bd422b816e10b4863822b20fa109c89c842f227e017c004913b0aee42ac30c92872552110c56c457784821954156863d0f3a1eaca9644f9848218f4162879d0f2656da115c0090b4a109c21680b7227244ec217913f041244dc86382ad0caa13dc70b84f9200a431cabd824b218e082489b85c50f121e1c3d687430bde15ac2bb80592e5e03c427084e305e61274161954b045515de89086af1fb2450a27cd0c7041244dc2e2823304b64484802957b0f0e1d0c2f786af2a3a450a27bc02b2f69017e30a84f70831002621680b722821dbc7a8800920fa017c2fe4209887e379a02fc25d200a0c8c8904009816e10b43b78f51006644ec217913f084e44e410484f90142110c70e8417250e13d42c790ab023e44f402f808f077644dc02980090f42) (ReplayFast.packedGroup 6 0x7f4a7a8393075225f41ac9709130506960be83db0a1a16740128013032a07c436d81a726da1dcc0d48305028e159c413896f072604e40bc86c1034a1ddc43292f31305209e2ce81f11d26162c1df83c32a964a44987868d104e01bc98a890b1212243c1b5855501ae0e8c0bc813917a5209e0098195004a051c2ce83051001159e2ce858b130e4a4498789230d1a3d1a0d4c773034e4db41ed8e93004a167419a8307032a06a44db899d0aaa159a0d4c15703e214341cf813906ba4dac05881a88efb055c1d2877d28451dce0d3936d07b614343b988b525224c3c45b817911a60e6436081f1032a1674012858b00260c140a388cf0d1a1cb4340880127e603dc1dd8ffe8ee74db446988b70732282c46741a787b607c4749859d0b1616642c981a7125e253c2aa80d710c24a4449492ef127e508441388850ee622ba442c3c1078605ec0bc89370da624b2430c3db034e02c4480886105da251a430ce93125e253c2ce858b0b32164ca1792ef127d1dc646086d3116d069e1ed80af032a008400980c70a1a3a4c2c585990c66218494881a705d6189475c41a7815e0f041e189b513c626041d081a7139a1b4c977899513aa1b04a178ea1052a1f120d3c3a501ae15540f8817b034e1dc43a58157119521861ed81950042004c063858b0b3218cc057886105d63a2c75c86230426248a430c86112391b6e0ca817d07b6008400992ef0db6031c44280af11224c3c44689d511862454175806f1b5122361ed81950042004c063888511224c3c448850d07362232448c59d004a162c010859925220c0c78982890c6a3aa2442c3db25de5d6c1ac8e930b3a162c2cc8593127e221494889292e2a59c4b8b48858b2616642c5859d127e251c0f8850d12020bb4442488d815e4dec6d788cb00de2472442c59d0b1616642c9892f128e5c5c48080d7253a4d1a36dc1950042004c06486db02f920b61df83c302ae05643d5c97d2a96270236dc73b075e07649b692ef07b6143474983bd077e0f041e1845f01624b3c76b8eeb19a63b847778ef90c361bec3798f010a16199424686db0722262236dc0b103e2035c2058435139a27244c788c10e6e49a476a817901ea02da1edc3db25de22721edc8a1114a1cdc28683db10fa07cc74988952692208c31f8555077e0f0c36d889107461eac416869f0d3a2206446954b11311eae1e083c30d7a1b0436188a711361cec5e7850a8db70f6c43e936d110a0f0c1e086d3113605ec39b850d03e64d2440e86c90a1a0e6c05a959c87b73a4c44a85550a1a167401283db111a0e9445287350d3e228431f87ab103620a435e86db2d8222423d5c7350ac11b6e1e083c30d7a1b0c7cd889a87b722941df83c32a96226434e8735252222041b488a10bd2559c2b0417d82fa0f6a263d2ef09c10f6e7498895114218fc2aa801b00260efc44988a52b861ccc2f387ab112e443c26b889910f2020c36d84c707b61314729929104a62202887c89300360ef400983bf08c242760418e448f57228444985e7112a18fc2aa83bf07861eac1ed88992a961b6e446869f074a224c2f3873300360ef400983bf07820f0ca0b887901060b447cf81571cda212c3d988292bae1af436d82f70a06229c789889b0d8622423d5c3bd077e0f0c90991e1090e48420bec7ab268a05f2488c91113ae1cdc4ef49118e661cd44ea417daf8205f21a9d0b1116905f67498c9702fa4a440fe83bd0b3a009418183af24be211c977801b0b26004c1e0845f06a6020cae19647134e52344cf4353877a0f044c883932f7505f664b8e93077e0f0c1a9926526da4bbc395871b213a242c48e89231222242448a891f0aaa035c31f959f0d7e0e8c0be81f91036208c416874b0d3a054c26a890ea13b325c1e097c108be427488789cd136a52344ea510f85da1884885509d878226dc4e8948d13b50d4e2c585990c660d4c4a789e3251a18948874353992e42741de83c12242251c17383532129448664b909d0b16166431982ed0c42443e1de83c12206445420e90f6a13b162c2cc863307820f0c48e89231222240495886232206443c2739114875b07f41d6484793c626744db89d113ce234c4c3863f0e660e8c0be855501ae1b0c0fa8846a0a3107c90e47ab8042004c06487aaa09725bc45b8999118a2672474c8e12a9623b23d5c7ab1d260ef41e097c11f464bbc22f88e901623bbcad98efa9f470f041e18fa290c3084c430456785f223f4012801311a6051c0ab813906ba159c79b46eb85f21baa474c3c111d223cca4688ee9e271cec5e79300953705043428a9a9d7b139c7354e938c9a0efc1e080ef08a93a1e0f081db037d325e0c3940098e31cf497247ab877a0f04420470781de1c1a3d4d25f24c90d4e010801301950b5e310865e856b5ec416b42ada33a418418e91ca82e317f484e80891ba20ab46f3930502e20b0c02d80f1010e5b44014804100865abc1a992e10992138c24292eb041231c4146827b279e0bbc3d487ab0ff21e1c15a96bb0c6213042d1850d042a414415087c708423af2638c2ad02e2016cb68835325c24bac10480870086010489f93cf10821e9485e87c70fc61954b0947e39f0a40c419791da8f8f101c1958702880f101c79483151e25101e189832d20290d4e6f38dd10f3e059c1a982010ab90d4e0ec83a885d31be4379872882e3)))) (q (q (ReplayFast.packedGroup 6 0x1dac94f942712b205f4444488d812622cc2af84e1098659c444648af8126259a3dac3bf0782588c3da88b68c7316742c585990b260efc1e1869d0d3e22f4aa588b489cf23dc2ce858b0d1a00942cc83bd0b26004c1e184e7028e130431c88af2e2a2364af881ef027224fc5318533126d18e627380210b32024c143858b002618e40678ea892030d9c1b488ce89cf07f41d4835909ce162c47b859911da167434689010d02273c31c94510a2e1f8c25891d2920300842cc8093050e42d4819828f21d1139e47688f70b3a162c34685990b260f041e188af2e2a24dc3968681239e471427391d52e0e150449f826b83ee09aa47bc0210b32024c143839f073a0e4c46c892d28761c6493248ed8a76325a3d5c3bf07861a7434f87aa83a327544eb89a90e22276c46183bf078618840e884e12a9625f2475c72f0e5a277a474c5530aa226fa227c5e7089d0f7e1d383de91cf16742c58599077a164c1df83c3117a271444c89c3137e01c42f38ebd1cd923961de83bf0782393a45bc3c125ad1bf606b80d50df91dc61e083c30ee1229e1cc932691030efc1e1888090eb0ecc43a898d1386056c4464897aaba526244ac55f09c10afe1df83c302b2055c15f48918d3e0afa446c3bf0786254caa5895c910b23ec46e88ef11ee21841d386bf2e89218e1df83c3121e552c4834861877e0f0c34e869f11d121761df83c32a262fd44df954b12f5211eb6f881c904f1b3438047b58042004c2a080c88ee7039422a472b874e024c4b047118c7e190437ec9b31d26258236dc0b127ad1b5641787b48a5b266436989ce886f07943944435830a0e121f0c5530aa211ba1efc09312ad0f6ebb187ca86f316cc10a41a7834e27221a9c5c918910afe4c3954b138d069e1e083c326f9069614582be82fb115cb114093812605f41bc802500260efc1e18201034a4db40a392ef07520d641a988fb115223f447981a70d0207dcaa58edf11d90d4e10083af0e3a4d5c137859d0b161a3439592ef26da0f6c1a989db13ae5af446143db873e0e444ce4353a6da0d4c4ce89990e2222da1a9c1f30b3a162c34683bd078605e43e289e711a60d4c09c932126490d4e4dd859d0b161a349b683bf07860d4c4ce898b116e1cb40a0836b03de544c825954b13190d4e2ce802526da0c141ed83df06a6234a1efc17903de04e47b082f912ea261c360872d15350f6e0bc83a30b3a00949b683051d260b0c1df83c10786552c78d83db06d607bc09c8fab19ee0f7c4db89c7086e2f4a1efc13903de0dac0bc86c10e5a2a6ca8989b887b70ef415083bf1e360a342ce858b0b320ecc2c983c10786234c45d8ad7117a14b40a08f5920ca0f8442e8fb91f56199c2d98ef4838f1b24a1141a791ca23f485888e0834b069494883db034a038c0e381a705b10f6e0098025028e16742c5868d06061a8448883df086a570c1ed90bd0bce239a1edd0bd0bce0f6c1af8970886b260c47d89d705f6233a1efc9e3128e27544ef88cb11ee0e8438841a581c6071c16c80132ade06921edc3bd077e0a8478d90bd07fa25c44d689af118a22e21bcd3cf0125069e12d81a58dfa4ad20bec09302fa030c21a417d82fa4a440fd80e3003600842cc8593290e52149ab82890f52556c1d4417d8b3a009401085990b260c0c0be87a9051252149ab417d81c64b94a8892b90e3a4c2416c409382fa069404983df066a0f6c2868e9307820f0ca7a81a726da4ae49a2926506b21c6438e8f9b108e1b544ef89d71332315c9a3839306f11b5685888b72ce226420d3c58b002653d474980210b32117c31a80cb034d159e3ae8702886b4d14be082c087bf0f6c47b802100260f0421a835911f622a434f873303ea055c1f183df11e623ac29f80c925ad10d61ed88f70d4223cc39b86a111e622a40ab86d511cd0cc60fa806f2b29024e0d2809302f9069e1de83c1259d024e1ed850d0126069c45492b90b3a162c19888af116a4a4446988ab119e1a341ce8681042640ca198d36d29ea230c0fc84350662260221ac1f9268e20744178331130e25bc4c186c107264bca198c3590b3a162c2cc8593077e0f0caa588bd11a641fc46741a781264d1445440938126069c0d442e79b8e37841948e2483534d1447d41a781260f6c0fa850d077e0f0c0d3954b25224d1447688d506d6056403781730ece207c2b292ef11e5069e9a288e081270f6c749859d0b16069c0d4868d05ce1a04049929112520e7487482eb1301024e1b5930f012624a4483837100de084c6f040938e5a0dac0fa850d077e0f0caa5809300de2354480890f073a181c569890d0a822452049c681077e0f0465d8e5d1cae37d41038093073a390a049c3b3125e24cc21a809285cf0dac0fa8e93077e0f0c4db894f130e035caa59291138e248c0ac806f05ce4f240b941a983524a444c141a9834e0f6c9879315123e252c17397de834f4db428683db034e4a441df83c32a9607d40d488e5133a2634484899929ea1a040ac869d00de0d9c1988990835316742c5802526da0c1428681a70d1a4a4498781a913ce4c541c98e431c2a0c646f141a98b3a162c012936d060a14341ed81a70d1a004c948930f077e0f0caa581a911fa159c0fe81b9035e5bcc0a641a986d614341c986c10e5a1a049798863109e06a4a2a88ec835340cca0681b90e05069e470898712de) (ReplayFast.packedGroup 6 0xa8615096d321790afe71483fd1c65079e1ff84032319075e11b8df683531c8c38041a7a2fe3b3a009c0132fa505761ac975a81f3481477b91ed084e3ba206ec1f52b21035e8d591c3236a10748e940938722293a012c733089d00867708ef9091a3c02009c021034e004c4e78551119e075c45281f50126259c1d380d5004a275c26b89ad138a01c40ac89df05ca03fc3ad87590ece1d2c0b9817b06b20eb447d40258026075c45280252e9e277a012c01303ae229401088210c76009405881a8804b004c0eb88a50126259c06a88cf03ea03e403889ac803704e4a544013877e0f0c1ed954b0766009406e8021034e0f04ae182bf03ce004c0788735034e006cb3285610a22230200dc7350a9e069c1de83bf07820f0c40f881b0ece006c722806901ae230445a8639119622ec1d285e70c7e48cc90f84ed1051035e0d383c1228225ec4c0843912e5006e40d87f1103e213c39a88b912e2267c0ab83650d3e48347cf946909d25f6c016815d2ca6190a009c7350a9e006c1de8013077e020c275910f1c8a206c0fc88b91356269c1ef8971133e1fc40ab869f0c7e035c3a58939105113aeb32879510f113a60fb962a857f0ecc15f44e7a79e118a21cd66510361fc4a46840b26be12bc90f81d32882488a1edc4e1076716642c980dd0042162c2ce853f09ae22f44d281a7137e270cae185e707664fb41ed801b077a004c1e0808308ae042c4d8840b244e5b3c8f443db804214fc26b89a52b860ecc9f681a7137e0ef41e083db08ae26c420588e51cb20ffc8f443db8782226447380711cb10ece00d83bd00260efc10185732139009606e8021077e0f0c3d589c12a9625f4461836512222754388802511e60ecc3b588550d72179c4d443b3918607bc1df83c32a9625f40ab8f32804b25f40d389c90aa21cac3d5859d004a0c0ca1889910d860be438b87bb26fd0afe23181d7a79e00820e8d33d0ac9069e29c8fa2834b0d640bec73b2c41037606e93450041037606e802102fa00941de80130786051c45484c10cfa069497788c2834b3e8c460817b0e6a22fc28a881f109e566c39d890106be22ac45a843910f2293c058831f10ad05f626180210a7e138206ec021268a004c012814700421cec9e780dd034a04e443e817d27b2024c09c88dd01aa0e9c0ac836b0aa60ef41e181a709823e8c33e88ef2b36215441181d709d615920d3c735012604e446e80d5074e05641b583c10a7223bcb38938d1dbe03d4470806f065a13bc46a836f22dd06969e780dd002600940a3815906d6154c1de83c302de1d9c3b5881f10aa4bbc0d285652b36143433e84c0834b4f3c06e81a50e56227437e8f0902ee05ec0d341a58e7605f697688f281bb07bc0fa887c804316742c5868d0042279c46982bf06d6024c4b583a703a2271c2a981a5076605f44ed85410ad614cc47e89d102721ed40bd80dd136d0ece01089e711a6074444a41a591a607444e38093004a0ef400983c3098206940a341d186d60efc1e1954b09ae261cb3889da834b278c39988ed13a20dac0d2884b0dda26ba0d2c96b13c619043998551034a0e9c1de83c1100e20a4a4084ed09d248ac8df832b2f8240dc83441a5877e0f0c34e889082fb07dc0f789db0a8223f2010c17d074e16742c585990b2614b401088cf0c721cb4b34884b034a230c26b88bd0aa6074441494ad0ee1074632088ca834b18e4b34885510461cb454a88a911da23040adc5130ac10086273852d02fa16742c5868d090a0ef41df83c3101a21dc396868103a207dc35188ed0042130409b885d2a26144c9a4921723fe207c3b3884f02ea1adc1ed8834804307dc340872d05860a341d983bf078614342588ad326925f041c9881f109e5224acd8021110221d4aa588731302056c4b7402183fa00842cc80c326660692351c72d004a0ef400983c3028e218426096690a1a37a20e8c4e702fa203443b872d0a5a0b0c2ce858b0d1a00941de8013078607440a3886111e61304b3484d70a66212c474888483a3139c0be880d10ee1a04396852d074e16742c5868d11da20b432081d10d4607340fa88630f562724ab4966890c723b41e083c30e7a4b94ae188931136179c90c482d80360ef400983bf13aa1cf497295c31356020c450807102391a8e273817d101a21dc340872d0a5a16742c5868d077a0f0c32081d109821a8c09b82e32a262fd495c94f510c60dbc4be41d18a820742351c3bd0786130409b95130d461eac41696ec8d47135c35189a490ef23ec0fe88eb13be21dca7a89d690ef23b44e78877051a0ecc0fb8513269222241c98999030a056cb7980c3114922264769459139d20361de859d0b161a341e18013004a06540a384c10a5a0e7c49e813902fa0b0c406932b111a1a047ba8013004a06540a3813903de0dc419a8888911b006c2c583bd0b26004c1df89d70ad626b42fd80871c89222639686811e9a544c5858862901b0e7c49e813903de20341b788890e5a1a04462951312fa135c4bb4889a5de275a406cf750d421a044eb452d87820f0c1ac880d119e1a8495c89d711f61cc40fb839f0a4e04e49a4881d0d9252a4453852c901b0d64340836b0d42230c95c88a9073e501436087718d7e1dc20bec17d012622cc1b5896682fb22bc04988b30d021cb41df83c112ae22344b084d712ba0564a2a8855101a)) (q (ReplayFast.packedGroup 6 0xe360fb944c870f0d94b26438583ee423a1a8d6992f3d0b7e1cf893c85b707bcb73429f8a46573a121c24d210508ee1b293d08433075c7e48fed04863772040d0a31fed008e0728798803302cc3128760802300649a292ef06a20844107801926460044040892b0432008c17c8927279e15643a588fe84330844107801926461caa040c211041e0064991872b2b0618e2008c01104320a4414780808433006410c93cf110508660f282e512850046108820f00324c8c0f283a7003e004410c873b279e0ebc21c8883018e07b4456892b11ae24ec06a81790a9e08ecaf18559124e1bac4a4423b91ae083c0588ea4843308641468211041e006499181e5003e004411d80c7111e1d6416e8ea48433083c10c83951fbe0a3414f95830d450a7e1078219072a428211dd3cf003108661468211041e0064991872b03ca23d416f820f214102060f2820d041e3fbc7ef82c51f99008e0f28211041a083c85490c5058a41ea00cc1e50422008c106820f002200642f983970476020447f894d04320a7c21a88d70eb60e7c09c81471e590a7e00c85f30102079411d839711fe0864108820d12561c5c17c907a8477079416d8641072e16342cd80190be618cc108820d041e0a7c1c68435070a25e446f8905130a249c28d83a105c61cbc3119087206208ec27c429f8b1a166c00c85f30c660a7c0f282db0c820e5c00c85f3074e0844106845b010223fc4a688ad125624c439786c10aa6252434e882b109e17a41b696fc81030b6c2c6859b003217cc319808085b70e5c2c6859b003217cc31981e5041e24644a182db052d0e16108820d041e0e1c1c2872128350e5e2c6859b003217cc31982010422083c2ac92ef075e1c641c38717053e0e5c2c6859b003217cc31989e1010225321cbc20f072e0a5c04086fd118e27744e982a723b10e5e4a490b1125502060f2820f01010a7e0f2820f12fe249c040c2df052d00660f282110b1a166c10780190ab202042c5897f053e10d44b6859d0c66249c311839704e242ca2cec20f0b390a7e040858b003215644bf872f1116079410788df03e20a7c62c82bb0152186c9d6429f91be163400f859b041e004431980c7124e0e8414f458b8b1a167c34682110046083c008858b0f8e051c21a859d0e2d162e040858d0b3e1a3432f81e50bee0b94108820f0b1610d4be8821127fe265a2c5c211004600440a3858b0d021d7447c88cd02723c5a2fbc2110046083c00885f71146282c340888f0b1610d40a3465f913e079406a8211041e231c4ee81f52162264c1c68435070a272c47a81770aa2146c1cf877c810300642ac808113091566108820d06de0d3a040c8d113ca0d94977967113b1006600c808089f313e4a0f433183fa4f32040c33125de02040f2820f10fe246449082e503f2190429193d70cbe186cb584331a5de02040f2858d0b36083410795e30c660a5c47f894d1106250c39880d503f219049d293472842523c28688d7126a07f42ac8187066206fc9a68fd48eb7167c2c6859b0b2a5c5a3acc8e3015e223a388c7310ad117de108820f07260e7c447843510f50206489801980320044040858d0b2a17dc388474b803208340088fef20ea020411c8e068e571cac495839b11c51cae1c7839111ad1c5e38b8393073a24aa38bc94d071e266a388c20d1fa90cc62ef8661108a22b43af8330861b3c9c186901283cb0794106820f29560b4c38e93da8e071c74a1246fd841e1b5ead390308c73083c31c86a30d873a3c1498fde8d470a3c1528ea68c73083ca1b45fba3aa40b418c912e8b331b2c38045939ffa0cbc7a54213899e0fe20f2c96303ca17ec39b820512bd07960f289550b26236c0bc821312d24f3c44385990bf60814527895e8bf7084c97489688b27084c9a289688427084c4a881e512aa42c44b24351841e17ccb7f82b8842716642c981e512aa167c108858d041a083c22d895b06a20d641b7896512061a742fd89690d1a1b043969669109a20bc3738639124a084c7f482951ffd18e62cc835112ca17ec4b4872d0b2607944aa86c106b20844106845b12b61a74b34884d105e1b9c30d968a8bf708341a8836f1206166400c858d0b2a004431c89250be602042fd8dfa8c7322c4108820d08b6256c1a8836f12060d640ac859903ca2554011820f0022084c9a288db028e04e47878f11052656c21a8c211041a0d3e1a8834f0e364d4a2c9c5930b3307944aa8391072616644b445f3841e4f3c2ced7c30575164e2c989690d0225922c9c5930b334d1446d45939162065401180110272051c78b82110eb90c6e18d900283cb0844107843511b6079409c88b08b170844381903283cb0844107843526460e140ec81e303ca16644b4858b11b60e7c2c9459980224a222c9c59f0b1a1a347c3458b91b60e7c1088023002222c40a381390eba3c5a1c6c1910719045600980e502ce1ab4b51855d2cde026408a45618e6a40f22a0c4c91ba114ce0c28435071619dc38c87f3060514b60dc809d26e9142e63b8b3b0a3631b2277c5c70b5208ec2f944eda1fe441c20e90ee89d744a4874444fa796438a1c6c211041e1b5c1c64439adfe31621efc50b0a0a1b2c2a643db82ce1ab4b5543c39d6243b4216910287830f0471c840123650f061ff83fd1c7d0efe2d783ca877b1cdc27443b380ea374a1d2c40122f9) (q (ReplayFast.packedGroup 6 0x291c4fa821725550406351828d120604049889563120a0a4c47a82911fca100c6ed48f5a05e100c6f14293ac3e5872080c6a3051a23e4473810105220aa47448da72866100c00697531d210406351828d1d1e378c14984031fbe408c080943291cf1a8c14688f50d460a34747829311ce3f7a481c90326222b6a482d02305223f82481c6a3205224061548e9491f340bc1548e9891eb0a4415488e71d1120de35190288f230dbc1338791106d1b4602785c704ae00c42d386d08d470a34151828f054e0a9435188f911e923fe2da93cf11fb54642fa48f5a1663b6c474d7bf2b0d22d6146860f050a50cc00e96850f224c32351c2a7051e0a8c17e828d11d21a8c47a80f1021623e485991d728fe3904ac385a90b1e161c93e91b508064f3c47d836f04ce42ac11891db009622d4a7748fbad262e5a47cc8f511ef0a3489f48f59d8623a2479c4032c3a3902476c28d11b51a8e15282a705460bf414686a31db650cc307801d013e028c14288ed04024f3c1d781eb0c661c642c4838906860c0a477c32f1db923b615182a5054e3b6c14686a32866183c476828485bb286c16e8b7891db007400a82fd051a5a141b787912c3e5464118826691d323a415382a315b64c448e448e9854a0a8c76b479186de01343c848dbac32033241bd51904611e4639d88c71e251b463c885f105ba20da2cdc34129cd0bf6bd688db0b360a34b4288e904da098c2e882fd11da1b44b0148ed851a0bf42e882a7054a3b6c368d7bd2b0d0bf62e880112866183c2da801501460a142cf82fd0da20e22474c28d11b623b414688e911b6239cb0148e9851a236c47488ed807e5512474c28d0b36236c15382a51db6239eb0f943291c30c9c81948dbaf5a239c2cd8fdf052a40c447088db11da09b246dc8e70b363f7c14988db1d1d239ebd6859b051e0a9c85988e711c223a4476c26311d71744a9748e98b361a8c46dc28d007e4ae446d48e78b362384136826500b25eb4b9386a28b375eb42cd48e5910208c2471c88b0195166e15482910546166c744828d257203322cdd7ad0b35167614681628b37238c307931105520a8c2cd828d2eb618cc2ce85b50b763a643578e9c91c75eb414682af01360aac151859b25724fac18f8f2691c35eb4b42459b8b360a8c14882ab05523f7480f93111d19237e09480268b37405c14782a7054a42bc8bc93111d8d0eee1dd859a9093212488548dd86460c9c7ff48dbac3e031a46cd5a124a6442a46bc18b0a0d2356096816891a70c8c193906087770cbc1dd48d1a92e53da467c12d03d523361978f428103373c04048cb865e3df2463c673060513fe27f8436918b0ca41958f4c9187230c191830b1ead230e7b58317224523062da94c8910f221ca1f444daac616f422648bda76a5082089c6c7022517be0fb80750bdd0c6e2b3831b1e2d0216bcf8084838f071c40e48bb915609241258e7280bb018402e81ea8c8b078c96e85750c8a114a33cc1350cf25552235c66508d522de818831722660d0445b48b986fe07aa45bc25b06e116be2d79338916b12647c2848d0926473484291d2856b175415a9604916700740a648b1835a07aa25ec4bd2981122645884891f72124c7c74489890e12247cb48b19f6a3efa457c1fd266522b6312969091573ffc88d82511c2522a620b84150c2a141a452c10d0d19228e16795a8914307ac3758894913f0424081887b03d5227639285d71137008c1fb41dfae8e1a2a031c1df00c51d660ef8758837b077c0de489983be4fc244ac1df2511224e0ef91368ce3077c33842e983be0ba2448c1df20e5223e0ef945a911b077cba5488b83be4f82444c1df24b5221e0ef8e50910b077caec467383be19ca441c1df28791a360ef868c825f077c097463983be18e2436c1df10d9216e0ef885a9103077c983487f83be49fa394c1df0e5107ae0ef81ea90fb0d64a3c91dd2de121ee0ef81ad251121e60ef806307ed21de3c387432a4921d654f887387c62f5a431c4ad0cb92186257854690bb002c9fb485789625772426c36506c65432241c041028d106e241841a905b179c2f58b0290570564274480d83ee0dac76f48078b2e162431a47f38b7a18d23f3cbb90d022eda3ddc00b2a651dfe3bf832f134111ae090848f08d51ed695b86d28f5710bc87b420b86be082a07ec1f901f91b6e29286da8efb208cba747719e9a3cdc18c8f1080c7018cadd41bd8c7206f23b0c0a70c320a1a18dc31b20651d7e0768026818b031405e85f28ebb026cacb475b835a049c0a346ff8d961bfa04cc09919210b5e29182d68bf3174412f85f88eb3174cba6474b8b92014c16283ed0fce1802009c013269d1cae0099402823f004c08f471780265daa367c0130d9d062e009818a8dfb004c5d346ed80264b6a375c01327a90636009818c8307004c0c141e9802607a236ec013293d1b1e00994928d2b004ca32468d80264af232fc0131dc518e600993e48c6f004c9bc462380263bc22fbc0130d8d057e009815e8be7004c31b45a180261a52013c013004d167e00985a08b3b5b2cb53459bafaa3faa1c3c735070d08de11a82368b171ccc376457783ee15da2acc03d2a81090e1218dfc8a3701a4ad74379807a0de227cc4b3299d079600982c303ca4cb221cc72d2b7110d60fc9268872f0e4436e439586be52220b6c1f302d9) (ReplayFast.packedGroup 6 0x222c06748ff8272284a3a7cc4f0e9e30fa47dc4d111d123e65748ae7158a42c455d42138eb2084c39448f391522102476d50306051b4e0ee86d291d3043408281ea8da75c142c788888c7b18f439442dd802a0b7202fc0bf00bd15362a6854b093a1b4a2ced01f0b3a3dca473d543101522de292838c845f220411748b583e607c450f4893892a122242dc4890932491216ec00b05b920de63b883718f9072e0e586a90b3d20de56883e318890a262cb82888e9f42c463a46d7958242c455b46d1941a29844fa95f114bd134e26f857309a607aa355c12f25fd1a9e3538495092e4622353d1850932468a351c4931edd1a363ac83f68cf719ec7c98dd307fe3e7233dc67b08060ff46e6467b9b9610047c4463d8d561a9c2cf46158c2a1ca22cec317224d160e399873518e5150e26084dc880f00fc3ae43df8c1e167a1e0c12f0cf50b3e09f8174855746b48e383fd23710aa623a8f44854f02d40598a0c854b0f0441b91a8850b582cb0a4281a50e4b3a096c7190711031e1ef8548811715cc436402d805a3b0c153402d850a0a9c04580e3005a0b64086966a80bf08bc375805d82be07aa016c285054e022c071812d0552026c063828d005a0a0402e810b1bc60434008902f11ea10048119025008e017a140c02d050a0a9c04580e3025a0aa404d80c700220a34155805d021637cc086906d2d121004023904900bf033c6e880650dd900b6016805daf5a09742fe402d850a0a9c086810b0116038c078812d0552026c0638011051a01746f19031205e095c32a8b9704461a34152802d2a5240941048dd1204e1bb4067804711cd017609682a901160b3c14282a7021a042c07180f10136031c14682ab1be641b412b92ef279e0ebc22c805d054a150c112822100be003c02380bf206a410420382810b06115482492cb00a221bcaf694ee8b07026c071805d080e04342c1440785120bfc85584068b071a8c18990128a870e745cd405f81c6088c3468221059e026c00880cf0dd61bb40f581bf1ba2235422a805f25e90b7600b86fc854f04b406382dd205104b6142808b051a04b415388da825b0a14096808b051a160c0b195d5279e058c231845d019603340ff8543260a03bc0228e87110618f2096c59d050a022c14685832baa586caea803f0dfa0a3408493570c7a224c0c4812d2602058a2cec285051a058c85d80d1011506de0db81b103d50aa606382a90dad0a9e07190fd0b390176086805c854b031c79382ab1e2d0a8e4698f1e850b031c14288f72c050a3e9778458850b3b0c0638901018e0a1404593fd2c1240a2142c0c72c0623ac14780c72c0640bc142902508020ff41518de2850b031c153828f050a580c307828d0da223d415246d1818e580c15180c7050a536481384211d1d0a9e0639028851f031c14296030c1e0a34b9b828e852316d42fc428f818e0a1474796030c1e0a34148828f054b1fcc811428f9bc603dc8178257078a40a4152828f20490a961e2802b00a201e43a796f90e822b549434291818e580c14882a3ae6a408a148c0c7050a022c16782cd1d1e580c30790290522582422a80a70ada02cc14680b508562834816853b116a577c8158a5685230f14147d4d92df1031e045828d018e038c45b88e8818f1b4415382a3051e0a4485982a51db6022c14680c727fa58248e440c7859a026c063885b1f0a1f8c19185b7263a45e2368c08b051a22dc36880e311d3013416c46d185460a4415391d7051e42cc1528edb01360a3436891c902d623cc8da46d185220a9c15188b7210e022c8eb828f21660a9476d82c3051a05ac8da88e91c821b44175919e91d30a9c1518291051a0a9476d828f21665ecc15182a7239122de47482a705460a3c14890b301160a9476d828d059a22dc08688ed00bb011402e48ed9f0a1f8c191831722f244cc1a0866f06020c0c1bf88ce80bb229404c805c916f0344166805902121a347c288b7064645e2474c2a705460a4414682a51db60a3c859808b059a0334a9e88e910b7026c42d81b300c21a32063c0c727d6003c474cf850fc60c8c18b91792b2644ca465c16903d522d62dd8c04906f46ec2018e3a8d8745ec1978f628d475a0445c429191ee0a422ced5e505b10bf646591ca852b46e471e83ff23590a4614688db054a0a8c97784631dad040637a833e8117022c146829111fe1a8c14682fd01160a442da81008523022c351828d2c060a5414882ab11d23f9a14ac6a3052905ae0239544820322d414290bb0b39022e35182fd051a0404b01816b11da0a441558fe71be641b4ac3809b0506095c2c785870d8649f4b44808b021a20dc47d48ed8d46040414ad603051a40c414a8fdf0ec2561c813858724fa239e20f902282d71a8c0809603051a239c14882ab1fce026c141816b0216417a473c6a30202580c1469031052a3f7c04d828302d6042c814416b807e0a340b581fd030a21b4041483784ce0dbc3c8c23111120614a1f408b851a561c2cb858f01360a0cb42826706de08c40058017011655543d446c38d46040441b82dd8556417a154c29105563f9a080c28d227e0402149c4d107e90a16361829105523a22080c8ed02021a8c17e828d11f2239c149829105523a246d394330c1e095c00a801d050a1e4416e42938d4623e497782fd1d1e378c12b80f705ba296c1b7826714be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14244e789328f57007c04487ab10933d044d4832f13991eae4e797cb13a221a20dec1bd08310d6e1ad8abc8a9b0d9c1ae8b8488a70ca422945098a123abc3d590f28a131424214842b1d71142688a842d1d69114e18b90c48787270c1e140779fde403486d401f8a12010c0448077003a007c4ae40778a120224af780430d5201dc9e1973b24c252bc803849f0d8e161c22988a88a1324d4284808925d65d7c4e582810b1e4d941608849005a3d3c7e98b7116be19542a6495596e60dac53e4953a0725f1c74a493593161426044975d01be5d7c2844849a946272a32cd75b1181185689e8a888c233fb479c831721851426434807688a7114c20c447d8e76254a0dec6110c2905d609c817482ab13d423e407793b605c4044973b28864984af78077040218e40aa86a12c421384271871b09aa12841514155a5de5cec044926112ba010caf78201259e278c4e285fd13b6212449a824b01e200b401485a9042a1e243d682ef058a0bd432c87850e820d64a2192eb02e201a40aa8955037a42e4307828b279e14224aac2012bde4f3c4aa83af0e3225b20aaca8502aa2e524f1d2eb26ca4f3c89c49e1a1565aea4efcee1084a47920aad3c5271a04fc0ac8155201a57848ef48dd91ba3c441928f4c93bb3fdc19490e093b75cec044926112ba010c4cc45938b2644724ecc32d1ffd275e18a832b201525160ba81f7128913be02682e8889713bc2d4844a909347c4424921e924749aca688649004519a633496ba8ee3248c7f743bb87761dc2229d5ef2852114a4ead17f1d91274e2928b4085a3190416849d188ae5a1a4e7c43f29e658324e6ce8b1fe210847fa49cba2925d724c1d08b137521262108efc8a9b212485f45098a9a14244c149c99cb636c42168ad89387270c9dd8eb8938f5e9478987a90a95270e20f89c2938b422474f842121211ba639986e89387109c75749b9937258824e0c37f2a3e0c1a4b7c18512dd26fe02d973e937b1c7422c8455137715b4bd294f693731c6c84b49b78d3e055cb39495d8d8e5d72499c56b1265255e4da802d12ae5c721eac5bd096a0f524add2812975255e4ae895712b60b8c5eb49b5805a2f0caf48b64905b20b45ac85ed160126c64d88eec936726cc17182ed148926ce53682e1186d26c64d882e305da290a4d8cc3505c229aa4d7c5852f0513ce2cb84f2935b26b419483111eb926b689883171f0526ae7a48ffb062e43224d4d0f9220a108475d49a7a1a63aac21090ce914b041445242cf86d60b3a369c2cd0da51caea55872a823f161c08f499d8a5e267234ac0110d29188e008862285df00b417742f5805a0bd2179c02d05e524463998910904f1cec41349a5807a51da2acc02d0ab10bae27a84a50b0e106400e858909010066175801893431ccca38421b805a086a4cfc3672d411a4e3968692933b0e644de499b9e723fb419790d892fb51144be8b44933343bc87f84211d65260e4c1898c932f0ca41958f74932b424c8cd42a38546529a4c9d1811ed612648ce48ff83de23fa4c8c1792845263e1958315201d1cfe39f87cb0795263690e8efb084247ba449c48b112647e24c5ceb321de10b488549899c5a092480c495583f657bc08c9615288625524c3d019201a460223ac4e108ea552a4c2d27904d9247e5718ac3123e2b924c1cb5112712606713842d1c6925fea219261010e1384436969d1caa064a4bec52b0a5e32324b9c973167d25ee59490b1166506360c6896e8dff1c1437f854892f330cc60b8c312162307a359c72d0d021aca3a7c74f18ed25de5dc839f15fd25d6a73826692d3148c4b4497396622d048588b2692e331f459f96b718a525be051828a90b7491442d91f7091125b6b41854a92d704bc33849698e624abcb8648478e62211c9a44967a5fa583c9b9496580da2f324b1c10f020e07aa0e5c1cb0e510eee09b83ba92c32a4c5f68bcd07c62fa233dc1d71fda378411f8fca846f379433d83290549075e0eb82370492091c6fc495f814a105205fc0b9017e009a4aecc09153a2f546058be9251e2f124add15b15425bec608495797961cc44ab495985422f924abcbc517822a3c5e180752cb12556930863892a71b2c3944951929e2544817824d1c7d254612782591bc5253e8bb901704a238924a6c499092246ba4a5c4e10d5a425a4a4c45b2c0a552a4a3c18b0a09250e288852515f924de29189368d1716ec345493f82be009c0f5813106ad24f60c5979a92772bd45428b9b05be2e5228ec5250a3a2be249ccbb10a322bfa43ec87d28e524de2978afe8d53010cbbe45dd8d52177249ad04d1d2905a61a1816892670f6c27049318b0a16443454297805a0a5a496c92d1da524be2df926c8527018c14981ea925b109c88f438383d60e0c394492b951a0dac5df4929a1ca381c20190da924f3fbc87282511c0d249608582ae92473cec19790e8855f00b41578fef1d5a0acc873492187c62c9a285cb510a15247e8588ab8921f00ec78848d38212243a151c2a311a60c947d9491d83ea283a48cca0500e22bd248aca2300e22e62368c6d114b5241e483836b2011241e4838ab28d731ccc35c49118e6a1cb464c490f820621fc2d0490d840254fa485c09d08a90266022809892132174a0946ed81721bb2483c35f15492416570813916a5240e2f981ea8c6716ec85586329203) (ReplayFast.packedGroup 6 0x7f40a1814507e51ba62798463142508b642e86e9045a3f525c2c36f04ce497411887a910b926d6008862f0c5a1cec1d781db170a138427189b5139651b25c2cb851727118c17e4b858e760ebc0ec934508c65cb40a593310946054415c856d010925d61b7897496bf4a1c15c4b3389fa538a598cb2105c22c0235ac7350d692c2e17682e1185d1b6e36d8b7e95fb2c0c0588a2295c33ab486d842121bd2b6e9fe876f08b92b66982856d0e0d2b4e018803b1b79122642e8230835f06bc4c742cd841e0b34111827909112b161a0950495870c4c2298fea957b202c55dd72d024a049c4744aa59fde439470390dd254a0144a754623a60a379c311974105a52a6e0f181dd03752a069c38ff72212094470548bb917637d412b906e94db40347fb4a6b9ff2444c1288e0c94c70284434438186860d141c0843703d527261898f1e92232724260475f92221cc439b8c9c81d303a43af4a57a47e47d42018e6694270bf4ab581b483531c740d44939928624e2507d32f26b90fbe1f785dc94172204009411d823a0cac6f249c3a2a6108476241b59386592a0d7c1b5035e07aa4f3c32906563e5a459c00d116527960fa97308dd3286c5cb8af517321ba45bc45cd8b9a0ba24f1c5c72a69155e0ff85568bef004431785f70e0119dea04925d0cee50ea1c0c1eb07020c124efc15f06ad276eb81850493b3005caad49d78a5614a458249d58bd226824c7c00b2ef517ee4c785fa81f702c407d49d19cfa10847bd49cb8d0e1bbc3ac801293934adc0d849c5806e3a524e1c9d72ca9263e4c7906b062245924dac7210e4a072a1a8d02d1e2e066c74742fd85fa0d44830832d1e3d26a643480849337369c12c8e98932b1084216922c91c706cc471498b93160d741b58bd8823b047490d91e30802480a4c6c4cb0e51242e8668e2501ee3b1a358c7352bfe1cd43584879896e530a1f9c06303d621e40748026874b48241ff91ee857f04a444742a787e60fd42c7954683cf0e940f382be811b0a9c04640ed82ca03b204bc0971215262e548835f1541260e05389828d4f06e49ba40ed81da5c8a351c6a71eca1a8c7ba4981930236b246ac523108d0e968c383a51c4d22e646a88b892ff050c0d68063004d25b60f889fc8a9b07e40f989e886b70d6c2a6468994ea20dcb5b8ac08b3f1a1c344859e92d738dc1978dc692bf091c1298dea92af002c1fc462b8c5608524aac9952301252e2f58c0c926b57f45b843559bce0d52499c6a9060519ee806916a89ff36b476882511d19075eba881d6847b13fc0f542199fee382c12690d483af086433d81d70479175e442859e86ab0bc41f995c10bae0d5245ec4332779227e018803b1b8d224e56685e9159d0c1e35483068f3f4a6c3cf485f90fe49523e3c32b22e115362a68a8b06be2a022a6c36b0a991b0e2df94cc8c8b19049ad463d92aa0d9c1b48aa0826304c41c544ed8d86405a182c6a90609125e31296128817525c95b97a486b70d9c1b4835a87bb0c5c89543b1896256221b0d12d062e3df21a8c32b07b90bf617e9028867b3c8481d4085931a02144ef431ba3ea0c6489d42a185420cac18891428543410c18a900483631f1c18d4191935a40ba067c6f50dde18f2042c42b2221007e00f96d100ae022401f889f003e02240858085019e59249fa40cf803e5b4402b805b0112042484b83b1003e5b4402b805b0541021697780892f5a0224042801f018617f408496d110da015c02d810b007e13842718f5b12fe135425080cf0556494419687e4819f02249e78089003e030cb68805b021600fcab7885f03220d44b998b8f172a2e6c57a8b791726102c45e4085810a00b404485fd003e5b4402d810b007e55bc930944300d2013437e8497136a1384067918b05e20d84b8e40cf803e0224b688085021221b4067801f287e5b42067c359003e0224b68805b24c2510c01f804d0dfa138c270805702060424ab780690362220c9a292650e36255cb3391b1067902169778089003e033c06196d100b6042c084886d00ae00fc972871b0e3a5aac4bf808509da06444af40cf803e5b4402d808902160424436803f28864e5c067864509d9217e00f803f04ee4cea42dc4c32b011fd62c293348a874ae4064433d860a217c19e85428a1727647884361ac5e0d845ec4497805a596c54f44898d52009a00fc7f5003d0f0e43f814c803f122400f80892896015c1e181710d4226e2244d2ef003e512c02b83c302e20a864a58370834f216c24484971125007e977801e832710ac384401f803e138a0b6d17f034e275420e8eca803f007cbd68088803f131c00f926128860dc42fe8089078605c403484d72362059c1ed968712c605b49e781c303260ae41bf87c70542159c285902c82db0dc41ed954b005a24cc1a0885f115e209c016816d02c627220b6cb6f14fa2bb40b68b74926742f415088dd96ca2fb42f48bea919f3dc480e831722492126016824b20190f0ea2183c30feb0104930814d010e007c044810f09464bbc1d7871b2e791426aef85970fe913fe27f896a87870f0c9e183c3003e022427184570ad614249e7868e8a131424434884887870f0ca5883c3011212bc28485bb212a1834b6647abac5a1aa609888ce87871eac1e1944b00ae1aa4977894a878702241e183712f591eae1b888dd13350f0e00f87ab0786)) (q (ReplayFast.packedGroup 6 0x86610c895f1311103e3c7840e92c701140a646e58e5a1b9249bc93712c62c1216ec2dd16a22d5c28b8b4e932f4b4c5af497da82a2d742928c9a92c714945dc495d8496095c6de493f9b923e0c1288f16927b1bec33448e1aafe59140a897ca91bf27447bb48878d0e1bbc37a8a0a8f77221c3dd424184823d4a38bd4df0e2d0b7629282dc919b028c4e043ef8c920fba3afc55f0ebd1b4e0f186d2823f004408f43df8422237a107c20f07bd017e0fd805e89a7134c27141df8b6e077a43dc1d910f5228680083c3038519ee33d8aa291370eac84d83a890b715342b247c785ca301a392c54d0ad11b761c88b628d4b1bac0e0467b98222f6c1f18c0a8cbf05140a1802682630c0c09883008c7300b458382e5162916664838dd905ca5a922a6c1f70a9914d639c85350b3118be18a8fea89db13b4305c4550c16238478b460b86420c7c79444ed89da265c810832d1e290ab630582ad06420c94814461393ae25f2305c2ad0f8e40622eec67b202d146622f82a288ab0c8c18e83251f0d0fde13c8a1286371aa417f42dd8a5e146213bcdb308da397a0c6cf81205a0cbc8ea412daabe004a083cdc31e92100479f409f9076004e04f965d013e007c00989e1020e0bf404f82dd020e09dc100807f00220c6c0c6895d003a04a409642dd820e09dc04f82dd03fa0bf4b0f85d300220104a09863900aa21ec8a642dd92120bf20edc4a32dc9063600882b90c1e0632083c36f013e3b0c13b81db020e043c08592ef05720ebc4de82b900221aa42d0827d05fd0a3e309845484ef027c12d8277007e0adc0f295f30ba509de04f825b057209dc14785dd26ce521416e941307ed1776975890906de174c17f95b4851f027c12d93fd051d174e00796d8847b1334265823c825b0ebc096951a87ef0b5416c82b715350e0e7bb832f236d0a564c182b883b7004c0ed860b2d76076c14a8013013e5f0c4df973925e2174ca6996eb0e461c741c183f702120eba1fbd6af2bde502c2714383803e5d7c18dc0bb11a50a5604f805b2e4e076cb9c864d2dd626fc00f81ab1331076e00989e125de027c00981db07061344264829509c50a9618d9038852b027c00f807f00b644e4be183f701ca177415280230b0e24f414a975e8bbb01fc08789631142060c0c593ee84eb1a7c0ab827483b7027c02d8013003e13cc0ed80830082003ca16836f2d91076e04f805b2e4e587c00f825b002644e4231845d15b65a041fc85710ae6111c26781da88e709e40f24383a2725342152d1392992226a14ac0bb0be65dca0edc2b90706546a0b0d4e30571004e9e792ef0026027c00f825b03b6118c392961f002218bc27184e1052a4294a3381ab0cbe1b74239816124a25a740138041065e1f9214ac01100b6272c14a80831fee443402088cc80274bbc04f801f04b6587c008862d09c6138415285dd00261a9423981612d3a009c02082e90b3e13020edd3cf14da24fc977809f0022007c392862f051a118c27184e110b606ac32f847309aa076c9744b338022072a536d2ef127e027c270801f04b617749e7809f09c2138c31680110026167c352847305d25a74a0984c090b7007c12d823321de41dc87d8ff714da0de4242878510b6137238bc0112a621c5a49fd2ef279e2ccc04f805b08c624fcb759727133129b61198a6c96674bbc9e7809f02e2096c49f89cb82e25ce49fe81aa927f027c152c01100b6138c2708083099e132402082e909820a5637a89ca823b1344270409f927e047404f82951c8a0a9489c82012d51047608e893f97ca0a969e78294823b0a549e7809f25ca1c6c38e8c05056e02ec060801113c24bbc22c9357020a080408e837102be23a41528bd309c22cccaa542a580225814076893e823b25d408e82a481db03b42704c05852a2fd6977890c9703188ca7349db89c239544ed474593662e045de82e514490a5614a8be517e90a565fa809f1d8616d42fa85cf052a1d145e7832b241d2fd69778bf48c474c1431140eba96a03ac07783f48c47188c6f385852d652fd604f8463213259ec72280110656295c4f0873b1396138a379ce4d0632385a04fd2ef013e1bcc5f2497f836625fa28cc51919291ed63da830097cb5efc2ad46f3813e1bcc2fe873b075e076415b92f9279e4d14a98836f2e5a0bfc5e781b08de7027c2fe873b279e027c2da825d05721bcc231888d0d9a2e6404246f38e7616d4379888c97a70414a234bcf8b6a1bbc37a888c974f4384886832b1fed2e667eb94f686c30d8419483111ead027e977809e92e73f541a08b8492e32e6c8a88b9491130dbc44482668d1320dc4b9874f0d1257c44b84b859ce20eea597ca7b07c62cba598cacb2f5231d2490c2df159d0b4e4908b3e83cb07941694a138446009a4dac2ed16611ba60f9856889132efc5db8527160508b612b824b1bdd04965cd8b99172a065c57a409f845a4b9438e93cf09e644e41ac890d056e030c9ab809f13c204941338fd512750496092834103610496100888903c624cc0d8409fa5ca1c7415b93570186030438d820110162af404f957d024a4d04b3f409fa5ca1c741b7826724ba027c15b80c326ae122204fd2b525ca1c6415c92b32c16183c04f9452845b26d44f0822d17250fcea648084845b138c25184e1136a13cc89c80110c361ba49b68b8506e208b40b3954b030a) (q (ReplayFast.packedGroup 6 0x445428b970e6e049c4158b91029a044c08281650dda22520a6c14d003e4ad20a6c0d1150a01745cb8737026e0d644158b910aba05340a3957d02f704ac4a48370829b0044253855d04021eec450412780ba03445cb8737150a00442ae813706b2049c06f80e10d8e0f7c095882b06e22e440718948824f0804409405da5de2edc489801f094e1574100835906e2049c02e93452ef2541c0a688b3107e1a3c3d486eb10fe2e246dd80e316de0a0c5bd802d04e2429a093cbb50e662a1c09b8201028e2254abe8aff024e04ac06980e301ca25240f78b7b12be2eac1d381592a263c243f3817b02a22ec2409c01f022d137626e87372cc113765da8733176d07460fb81d102dd129e1b8855d094e08042589779029a21fc071894925de1372405c1b91579084625194b281a331c4068801f0aba1384271837103b6059c08992b52c0a116c10887bb2af9044e082887b11d1034600f80d10bfa138427184b51c8a0474b02855d04020dc422d8211025255f436388b10225200600887bb803e01741b847b58946052a2aec7b50f760104022960b040251d42ae814b26620124022800d094623ca3ddc049002644fa3dcc01302c51ed60a297d28f23004c160405d8286051410086c7022221ec05c805c8ee75cd400944a7894e52ca367ce4b0ee5197e00f82612f59185e8f991e5084647ba2fdc42920a1176638e8c008b83401c8b244c78fea54ba24bc035042911d601794ec847708ec3dc937e889b432470182511fd50fbe1f786ce876339a42368db4874b00945ed4357892e24d21a1c4b50295062639a818885a7055c0f787331281080e10193ec8263138425182092a950186100806115b503b629f8704813f1ca41a488e481332fe42f38bfa80c3018404c80ed013e44fa076c3a517e2321c030801101da239c3dd80b90cbe5f4a076c0610186202c0958099008a55f412e82bb130621740a580bb051a0e945f88c87046603c440a97bf24f204c4169820125de03442ae85c112ce03b2169c3570e3622741d884748133026489f8099074a0b4a04cc3a500c20d0c47381b9017207ec04c8011008a2fc4a4181170f76157436383df0cbe04ac30b938b09de1c1413382971bce391457985fa868701841d28045018655f464382bb04020ebc06883430e32163c1c49500874b00440308045020a043455e887b03d602e42f984c682635c64980876f2a0103b627782dd089a0e94730406197ea018412e88152f7e03b4100836f25de4f3c1d7855b0e321c743b781310b83030c15d854b2a025e943da88131265062639b8c0c81db0184bdf881504ba03b4100836f075e1c6438e876f026304c40d840ed80c25efc93c801104ba030400982bb04020dbc97783af0e361c6438e876f2a0221bc96580ed17e24afc01186c712ce0aa2076c815002204144998389031203b2226ce6120b642345bb43f78406039422b811687171c4cb1b43838706408a1a1cc8704020344444406180c206c41a1820106de0ebc06892bf04ce321c38c95050da60e2a1a1c06127020d0a1e0c5850b1223b21a1cbf10022080497783af01a24afc38d897505521b1a169c44d00250b362de8012841f00b45e6406180c244fc03093cf002616f489c84f3041e49f415c40a38686028c0f5406184ce08041b7806112ea01940719079075e1c749ab81b1063626b447d88b880c30dbc100826701e20184166960b1b4a4ad408886d31d520b4c7e78ac485a720041dd42cd80c20dbc1008267059a04140d8831b126616443c842cd84020ebc38c93cf25de0dbc1338223059a04141068359036208dc35480bf106e2484169852f11210b3610680472716127c25688d715b21162030c2c106de0804133810501820aec97783af0e361c6403085c1059a0f0418d8fdb11990f0610083af0e3a4bbc5f242cd841a0b341fb83c10d2901865f3909700c217625f3c0c104020b340d845d9841a030405d84e10be618dc11885d905512f9615d89bb17a52f365e68bed17d24aac5494b318caa0bca1bfd0bd0caa0dfa400c801217a3c6c32395292c6103b631b80ed08b11aae26686aa9297252c79e4921906e0e7c169ca7505a62cea448c891166230fa448d7091241185eb82861711212f76b2190e08eb31d641fc4adba5de54fa3bfc82d15ea2cfc2f48b3c8dbb2b6c32a96b4886f179c35b438f8dee1bc421b437f8efe45a483883171f890c161c786dd15d90a2660385e71811028e051837f05120c1206dc71b0e42036c9e049ad86fe0c6a4a5cf490806370a1eec3dd204523765ca8b4f18e90f261e488dd27f2252a0c8c9ad1c3206424cac995084e47a2496c013057921664968858883704cc05284fd08352dde9568b770b5a493a5bbc5b125592d7e7108df3063239d25a8ce1f1ce52d3e2f685e918e523360f586a9119904c64999705026127261b0900b139240a2579cbe70a2e2fba56dd0691f7a0c5c8b14a9b976a18845dc4a6d96ea149c5b7496d83de25b2509cb8b16ee0b9450c4a0b8a76070a4e8cb6d16de144c5ba441589fa10524e5c429083e3e924e0cc07181a2a7c9148bd6937f0c4479b49bd84424ff24ccca370d8b00b43628c0c93132f746044963865e39fa471d53d12c5114e79d84531fdd21ae066804511c513be4548504834f21ac27781a6871f0e6c1c78af292bf153c2a985551901) (ReplayFast.packedGroup 6 0x1b1c2e9428ba9f20a2a363c1090206217a355c4b5278519ceb938059050519162e9972709c6495402b805503fe22c2302c5b511f9170607188128b5f375c3758fa08b1f011cb4f45118a22145c5dc457da476465c1938fac829b19cc0a644e58c1a1fca067c58f0b0a033c3fa446f82725c021e6c50d0dc90596b2786a102c909ce24c85ae835f00b412492ac80cb03c4146863700964ab2001d159219601948409015005a08d40d791690b5a000c3c285591d46450c9318f60800715f48a983cd202a06bc8b485ad00ca420411a802d0f3649bc3fc860122961874a6c843f228642b401e86052bb609cc7628003000e4b7ca9a84e5054e15fc261846f0992457a2bec3cd202a06bc8b48065210208d42be8ec5083e450c93c804722ce17043c2878924de1eb4adb95791662012c71180f1010517060d79169083e450c2119165202a16b40329081046a00b475194dd1ec115f60d7842722d10f360d791690d56019484082c5215a1b1c0d79169083e450c02384230b8106be0329081035e0f3416182c5262242b21e6c06521021914711804f079a16d480a857d228600f42d98235005a54d42e185f48c8b0f3480a8065210215f48a185590f0a49bc3cd81af046a00b4085803f0eba42b416286010fee452cbdc9152879b405403290810afa450c2ac878524de06bc11a91670bb6388c085803f079a1d7413290ad02e20b14300914a8bb7171c2ac87870e861e1493785b3046a00b420195792bee21422bed563035f3b142be9143085606bc8b285c581e253ea2bed0151d8a00d40329081046a00b42de97352aae49b4711936322ca0034027849f084a454cbe59497173215f485641afa02a019484082350ab2270c3c487ad130642b416282ee810f015402b81ae80cb1dc48b390cb00ca19548b49159010e171476280f71c460f340788ee68b8b432c3b8916700ca456432a9169010e03c446d83e5aac6118c00986a080cb45643b89167202a16a4865824b0b8a450c01683790f0e1d0cb74914b07ca45a404380f100ca0f346e8929b04122e0420389c280cb1dc48b390150b52432c12585c5228600b41bc87870e865ba48a580650bb61e343e883e522d2021c71180f7106a3b1424283f90412454c20e91650c8a004c5f181b08f3f0adc311464584da1e7a2e2c3e522d2021c86597351c4603dc32243e5a2b240543b89167219600b41f2914b0ec2388c02c80090fce3b121f2c3e50b8a1f748a945c58c3a45621f2d01521961dc48b3824b0b5200b48a183790f0e1d0c20f96e922a6452c1049158810f4054865877122ce092c2d4802d0f76388c1f291690caa021c8a183790f0e1d0cb74914b0b8a05c2043c7bb1c46016402180870b8b1eec711825b06110f963dd8e2300b25cd48a183e522ca10ac2e247e782165c9a1f2c7bb1c4601641f285c59d8a5c9c085915887cb4054865802d0ee2459c12587bb1c465cd48a183790f0a1d0405489c322b208243ab856b229610cc2e283fd2d5a0f923eec42708463b14b2491648f7701a43dd8771202a459c865802d0c8e452c95287890f5a092c13682ef058625d23ddd0150ee2459c865802d0c8e452c95287890f5a092cb0282c305dd1e5e02883ff2ead1e4e12f877380b25b423b8c5fd04ba0c223b0c5a904a24a9420088768ddb16a443b8ea28dd716a4128840100a211d2363c98322a51aae0048ec48c5713d42b643cd879a0224adf901504b6459c31590cb210220e43c785592af6450c322d5631d890f368ac865f22ce432c00f825b210201f408597350ee6450c026876f0c8a0ff48a589c3135e0f32322c02d1786270c1628761215918ae31590810c73096c00f462ba2b2432c2e38217049616a4016862b0be21dcc22e8a2d27fa585a315d73522860ff48a5805b2e4e587c7e889c28bdf21742f0c055001621ec0d9886c8baf5574219845c8a1700b4af342878ee22314285422f809a1cec9e782870bae3c4c3668673068208bc00b9554850f4f3c39d804d0bc2183c3c98f130d9a20943948287068a007446345e1809a0b54b2745d7805a2dc450a92ef16de1cdc5b1934501fe05e41828a4e87b716dc25783db2f4107160e28728894f12dcaee443b91664c62209c7af2cc90f6e37b86f1067e175a1d3c9e7070508e6027823908e90e062d6862a86ab0f3c1e8858512ad0b26baa89cb1f22108c7c542bf8d5607aa141c265003d044e0af811284e31b3415f41ad86aa552a0bdc55d112905969fe8460829b0e0449941278b1216144ec955481ff29c458692ef162601ac58c8731162a598c40f884f162e179c1b5972a81fb01bc1b696f680d72c5458b92ef162607dc0358aed24162c3440f87672b8a2c2442785ef07b20db407e89d5086e2c4430d867d07b61c1207ec06b15da0db49778b1303ee50642f48b1480d72c5c977806b162501b60ac942680d701ac07e806d16124a4431c97ad140d01ae58a8a7101fa01b40fb80fd04662c249488b0700d61914503862102fa2c6207ec36f14e20f8c584406bacca208431d81f701aa03fc03580fd161220c440d87f125b2207c4048735283a1904a30842708760b242f08217043e0bc43cb8b110fba225a06fc60d08250346008855d003e034409380df01c2038c36383df02f5049e1008111017206b448140d19002137a02ec05d01a2157409b820106b2)))) (q (q (ReplayFast.packedGroup 6 0x3e02446cf3b005a3ddc78b83790f1a1d4c73e82b911be03dc3cb92871efa10fc7bc48899eee403446f8485091a19c47bf413d86d604f2443c075278921fe3ce8a6905811ad601681050d6a3fda43dc5ad0b52446235ac105005a442c0168105056243820a0cad7028229ba26dd79d0b1250d2222c69f0d69066e0cd80fe871f19b4a1a40c78ad612bc26d8757088a05342b584af09921344267838f018e55c4231438f871e558243bc4c92a41066e0cd8f851d06067c7de486fab0a1e5a41fd34514191cfe1da805107fe1cfa0aac4c902a915d66a98d55029a354211fc0510b9208fc9bb419d893a04ba0aac49d02aa0074bca419b833606740cc8f0683373b6c0cd91d28a13253498b437b86f614241718a3f070e28ea284ca4b070e29921bdcb0b05c20bb42844181830213f41bd85749027073c40e86c927b914265be8c192cca207c427873525561a7cbed946883770ccc09b81ba8117010c08597930aea020c045846285d70bac2529273001a003c28448019002107c213886b1dca20fc409886f24c63a02437c6c3065e3c2a435c8131002107c4268149008a21ba0a4c801083e21348f8883f10260524901886b10df3e4c19491b290d706e455d84bc8293200420f884d102605241978f928293200420f884d23e2052441f485f81921e74066484dac9220fe4098801084e107c21191fb1e0a4e2c93184b31f760cbc9264831821620c2409c8010846419c400841f207e2004213841f2c9249c4aab480190263bcc21792270c362654a6e88131de610bc913861b132a3e9c82984ad299e2002409c81323d210a491391c1243e202c7d3832920a505260dc8abb029120c62f794129027204c9318fa69027414ca508801865e48ba3f9c5c126811d762d396e88e4f083444344c18a3e1302203c10b080d1a960f9896c882b029420a460b88321d7202fc20d00bd18164ba826c8bef01144bf45c780221a922d7c233136916ae2fb87048b2f4bbc4e3456f949a09b2280c2c108320ae2260c1f7274d120626780ea88334f3c20c816288bb004cbd64419af5a4f3c30783e9859a18c2174c4f900250916bdb83de845f558c00941a5834a41742d39038834b16a42d991f082cb297461382e1172d04bea6a84f50b2e387424095cd025d02367d9821f1f2e02347e285ab085a107c2148e851f563efc2b594fd1bae05347d0805102ca0ffc7e194fb0bfa03c41198fc70ea105960468fc5043e3e5c04c8f4c829b10fc3ab409980621954a9488bd1001023610f808d0026182c7ba408d9f66023412285b5029a3d3430285f50ba2098c0be8164811b05347ba822f1f6602640b181a71d0a069404641a78216236a04cc14d07d2099410f8f971f863d34026802d07fa3e846e88541099e058c17481a7098202621f4c22f1f860fa47a6802d043e3e5c0b8953716c908be7e1814d07d23d34016821f1f2e375c1368418829b0fa47a6814d045e058a20cc40316c90fa67948f4d0492092c2e3414d9e9a087c7cb8f290b6600f40168233042a1e143a0926f029a0184122825b1f863cbc7d9810b1d0a10844d78fab07d63e841fe805307d10fae21f960c829b3ecc46d8e85011a087c46d8e851e9a01340168f97084210ac1e3816308c611747d58fbf0e7214fc2b7843f08864b0c0a68958811b02340b1421f87d6087c12292791f66243423143eb843e0fac7e28fb30ae654bc974913887d7087c2dc926d00160f3c1f58fa10b9e4bea1f5cf29043e16e4936800f001a002c93c8e85079e3ecc26b85710ae622342fe85f52f7e08cc2e8952b084e3cbc3c28fab24de1064280841706a6110c19a88ca843f087c6eb83eb1d0a558c7e28fb3021649f423185872c9215cc7df972729c221b42ba84231f550fae10f8dd72e6a3f141f5842f1f7d0fae10f971b1bad087e7a685af1d0a3f0cab18fc50caa00b479487611f42558c7e2821f1f6608247d5964907d516be7e185af1f8a16f439387f31f551c9e7e180f7005a3ecc30e8fa10c8e3ca22d7c4f71f42109c3938fb287d317241f493770b5d20062d382572aba4a04b7447f3884a555c7df47278c3a3eaa23ac25100a200bc23a8215255a46f43b081f50f0a1ccca8997628b8f375c1228fc28b5f10cc2d74245848a3eca2d7d2871e69091612294c71f2d091632f85fd0466097c1308f291e9a3cbc7ba85590f0a49bc1228fa10c020d4c16183350b31091632f805b2f725c9c7d584211d09087e7948f2f1f661c9c10f82451d0a03747cb80470c3a558c7d58fc5200e0fae2118fbe848b3cbc393821f1f661fcc7e28245085a3e5a122c61d084e3eaa10fc2450b8e013c01795770f0a49bc10f878d0ea61d040348fa10b5e10048de876107d6191c42689e48fe73cbc3938fb301ba3e5c2de97532aae00347df8f4d01ee191c7d08fd1084a3eaa06ec2450b8e013c01795770f0a49bc10f87870e861e343a985a9080655cc03c96bf04721ccc06e47e78616000a3eec43f2a1d1c9e0168f4c8ce3183427a95df0e4e007424086710b121be4a6447bb8f7614bc2918b3a8f77274c63b43ef87de072a2e6c5b5282217d42e691388ee35c9ca70805500ae06da046d345011905862b681608cef070c07f4657896e195c0a541b5819a12dc022954510d63b0c3b881670cee06d23b8c4b11d864fd4270414989620522363c0450292) (ReplayFast.packedGroup 6 0x5610f8da3002a337c0158d251a1e363c10f8da3002a337c69b802d2ac635ac0d78cbd0b66092444483791af21e143ee87d5012a3612015c419056e236a00acd0f043e368c2078d850c1a06bc65e8d8f040e0054692841929b215b46bc802b1ad60edc05580ad0c8e36842ad853508c500ae2078d851b1e005469294d91af206bc65e85b3112d00560478299040e103c6c281af197a0edc6b5842b0b6636742fc8d970056235c0d78cbd043e368c6c782091fa210fc68e801525fa03746d0402b876a103c6c281af197a00ac6c7848f0242172439f804f0c0635e22fcc21f1b46363c24e8670876f103c6c281af197a00ac10f8da31b1e0f5c9b1861d011a12146bc83b700a2237c2e4d76502421d1a207c21f1b4610846b583d7011a233468741af9062363c10f8da3035e17e46d085c91b0a5cd46b58d0f007a101c69280951a6e103c3f6483199be087c6d185c91b0a5cd42108d6a8bf3173ca9745c9835e087c6d18d8f1fa210fc05080a5052611620d7cd0f1af2087c6d197351ad615542a981af1b4216d42fc8d1d00a617241f687df0f1e156469b41af9af2087c6d197351ad60ff4a6b87410f96269410f8da31b1e5cd46b588e51b3a10ac0d7883119bd23966c7848524e9235e6bc8897911234da301c2091a39087e687821f1a6d0f9e2aa855300a20ffc1f3421f9b1e180c6b5841f1b0a087c2d688891af210a40a68d9c8d4f00b412482148c07087c01785ad0d4e337c93c8da104a2180c3c288970429180e6c792791b4215542a885530e821f543fc955d1af218746c2938b0c060ee42428423000e367423484a51b2d1a9e3538da125c620ec242808d11ae1e143fc976511bf127c6cb48d7843e5a5469b46a78566087c6c78555254a1e143a0955d084e35e430e8d84843f32f410f8cdf0d4e10b46b546a7843e337c217971b1b39087e6c786a71ad620c410f88cd8652356a353cd8f0216107c6c2809d085236743538d5b0652023244bc02d1a6d2226016803d0aaa154c124805107fe0854ac583e6846b15542a982350e952086ab1845c8e0f197c2da94c908c61ce4b0f952f112e5f2a19cc3390e5a427a147c707051d05ce03881f5103e20843b3863b02e6074c44446b98e261ae2465c359257123162ef83ea91831cbca3e43c3878601040228110917b197c03085fc917301d41b3817491670e444c848b1aaba014482248a184661a1a149c5730525227609c808a912f1b2c4424285803e017414248918c421b041c98968835f12540d7488d9542179c54f487b86160c8c7ae4475805a2f0c51682e517d5041e0838f111e7e3d246e1887b08e922260fa9394856300b47fd82b12231201e469801e8f3707bc860438baa9a179c1c54473801a11ca2d4c5a913c51e5e3fa97aa8ec305d407b8753872258a2239c01d08e51a1e2fe83ea8cef0dbcbad45fb8bce104a2ebd4131c6d163e95086e6889f0abc2278676854f10fc15344e5acfa374a25ec0130c650a3ea7b828e82cb08cc0b282ed14790fae119801f1fa90c0e59590b116b10a6e119801e82d704a425e41618bf6488420e92388117022c7c182951eee49e473e82951eee022c7c185b902c2555c7c04161819e10bc7c2408b9e2e0a547bb8161019e3e142ef808b1b9224fc7be816b1cfa54ac21387851ef61d0430e85d71ef105ae7be829b1f023c5c0458dc9005e177c49f80cf1f0a0a547bb816b2aee1e143a0927d0b0e108c7bd861d25a62b547bc416b9e2e0a547bb8161019e05ac7c2429b9efa033c7c28303019e3e141f58f7b0536109c73e429b852a59247bb416b851a0a6c0b58f3087d7022c6e48f17052a3ddc0b080cf1f0a18747bc8761051a0acc2c78e7c81170a547bb8043019e3e148038f81011610bc73e408b819e3e1414a8f771efa52bc02190071f02108c7bd858701150c0e32a8f3a84831e6c9378240852b05840678f851efa10a444841af892602320d3c3ff2bf1058679d81a71b92058478b41a7803e01fc7be80cf1f0a042c73e842d085e3ddc8038f8082c303c47be802f019e3e142d681611ef20144a9481af1f060ffc7bb92791c3639f42178f8082c3033c7c281611eee18747bd8427084639f4b248f8082c3033c7c28429083e3e040a68f7a819f033c6e497351eee0fac0678dc92e6a0a540b080132eb505860678dc9100e26bc1818f831efa069c0b08f168607033c6e4973525860c0c46f4295819e3724b9a8f77052a0fae7c0842b083a39f47bd8f7d013a538c0858a690a6e118a14acf17019e3724b9a82950606230446f4303819e372432f8770852b033c6e48f83227213cc7be94fd02c33cec12580cf1b925cd47bb802d0022237c1f592971ef202341fe8888819f1d4cab184e5057216f4a4d87532ac6139415c860f0b7a49b40078e7d079e00443cb8f81084a05847be8f7b0b3e1c9c3439391052a033c181479789ca1d4cab185010b7a0f3c29f84631ef9058627287532ac6140473e84251efa3dec231853502c113963a995631cfa16f41e784ad1f0210942728f7a8ea73cec3a982491e2d1d4e4468f771e7600b478b83790f1a1d4c44a8e7d11be03dc21587971efa3e040a68f78912b44fc46d488d9eee223422e8f7d1e7600b478b83790f0a1d0444b8f7907fe014444a8f7b2a1e53fc219955d2a5e3e0a44bc7dd1ef6225620e8891a9f6)) (q (ReplayFast.packedGroup 6 0x24401b80ad1016339cbb88014812302b401b880b015a00dc087819d012205341038ca107fe33a2103c015040e0ffc115c32f1945081e01b814d002a0cb46a74091802a081c20f8090840f00ccbc38014833b53f401b410f806e53f401b856b006600542a9854f040e1f3c087822b029a31ac15c84c9083e3652087c015040e1f3c01b856b04a6043c0ce8cee821f1264139810f05221f2a129c015040e1f3c01b856b0066094c24c82732f2e1f2c24e82918e820f9c659425399ea107c675422b806e15ac019801519d235c46bb8499021e107c6b64207806200ec650410f8aa2153c24e84f5191502b600480ab998200246658014811f12149c54037806e002466a8015040e5dbc6764037806636346c480370852358201bc01504a612d432e82911b0d00260048015006636340558d891a0a00dc1978cec806f10ac6b080371b0e12a404784db1add023e01b8d8708563584254855510765da46c5808f196102ae00480150066363401b8d87093a354c2138d7b04560c5469e4037885a358421788631b11002601b842d00120a7400a829101563384195808a81570054056829d00121194087832f01550a46254971080130a740568037002a00242178d7f29ba0242004c29d015a002401b80150c3a0c84148842f095a12d4bc542918aa64b8c9e1865d1b260a4465943218fb61d24bba842f0156364419794dd19dd0a76bb68014815b109c01b4009890a005401b80ad053a0c840048d630922339c0d7c56b0f7d00262b585510a9e06bc27a822b0c56151c2a480092862347c62a83751a990ed60168d28864310b401b42b38aaa154c723429d815a043c01b842d1ac906be213842d1abd02b60878015006e498c0d7978b08ca498c175829d065e02b214ec427015506be00a848524c606bc2489798852352fc6b841af8cba33ba087c42f006d02b62138cea811f56340474037806600dc6b4801524c65e1a031c4c9087e0fd44af841b0ae6018a01bc033006e35dc2108d83029a054201bc033021e367c01b83ff1972197c21594fb1b3500de0198037002a10843e78d831b2a02b40a8c42b1b3502b62a8854f0159043e01b8015006615442a783fd035e10843e784931b0636546cd80ad8ad613d463640ab9a0634241758d06811f0acc952403382a20a446b0808f015602b4666803319ce0c842b585510a9e043c2318d4d1806106414e8d1e864310946b242c59ace1004655429181561084148410f821e058c9949330852302ac019808f015a005465f82c5092633642e680ad19aa005404780ab006632fc162849319b215ac2468cd70256153c66d8857193e100c1488be8858b33542a7841d19b215ac2588bf7052300b4663410f8df2058a055c03302a202ac04780ad002a33446af8ceb052235b46bd842b1afe00dc2b587570962111c14c8d810572100c657805b2826043c1e142b98aa6153c3e7977f18d50a460558d7b011e02b466881511abe10ac6bf854f0ad6354414c8d8107fa2fa4059829d14b61064690403382a202ac04780ad002a0a4415c978d00660b146af8499035e35b41908379885635fa190c50d026e15ac2ba8199064200b469643218aa2153c6018bf7141603fa162c01502a202b4bc684212ee10ae615c829919b50ae615c82991b010ae62108d6705335efcb9b429199aa35ec2108d6082a316f405580ad07ae05446758cbf084a555c6784151802a02b4055955f2f1a0cbc68184251a1102ae00a80ab1aa60cac68240ab8c1a023c05680152e6e02ac96085bd2a92331c69a8cf91a5234ac01a83fd035e1f3c24284931a6219c469940ab811e00b42a8854f01564bbc60140ab811e058c29a808f09ce058a047c0ad015616f4a57808f2ea64d8c00697cb095a127c148960b02a25322148c01501563b0c148408f8156005405683d72f1e02ac00a83d7011e0246675832f1a05023e0558015011e4d8cba985bd295e1094048846d1966129465a4091884a16f41eb9363090a024424f95571b210246048828d0aaa1544bba88030ffa1e3c3f583b90af20a646708249092d0a66196832f19f90a462de83d304a733b4103c32f1a0902ae05580150026351c1908d528157004c00a8299040e10840558d4506423542055c291040e0a6400a80ab084210ac01b825300260b1415c8d57035e15d46a742c59a9606bc16242b986420052148c2070532023c00a84210856094c00980ad1b3235246bf82550d5e0a446b994d905710b160a68d42840f081c00a425380260054bc0808f0532004c2e68421085616d46a48d7f0e0e17d465a85cf04a635ca153c6a10b6a5b342314299802a02b40098cc9064a3302148c3fd12b6535a10fccd51b1210ac6b040ab815a005404780ab040f004cbc040ab8926081c66c8493091a364405584851b1210846bf821f1ae604ac0098d4904a6577465a425384a603dc43783e6843f13241534207891a1214146820719aa335c2b5867119a20f1c10f8cc5012a1fb43f487a30fae1fdc1628cc30a82333ca6b83e719b60a4464f421f8832118a103c48d08ba53ec6c38551078e10846bd860d2bbe13d4b0f8a5901ee32c20d7c3fd077e048695194d6811f023c00a40dd81ba328c12c8d0a81bb093c1268cb6815b2254056956300260f9415640ad90422252055c493093233c2047ccf90656349a027c3fd29ad) (q (ReplayFast.packedGroup 6 0x53caa5949729ea323a03cd42b19c500de019800924ae339a000c001090e123c242803701421fec3eb80a4806f1c540e681d50e1600dc01883ff07ce01443ef87410eaa1e3c41980ad0242338412892a50eba006403c412180660114090880b2ef234fa090c033001234f40b58d88815b00cc05680450242202c0dc814f1a7904860048d991a7e16dc9d440ad99da49d46784037806e00cc0568ced29fa33c2056c033007e02b4bbc8d3c815b00cc08585d3015900de0198cb11942202c65a400180021f2c3a087f92eca0292000c0090aa2154c01b976508d2119c000811b0af6198c1e583fd07fe04846508879196d048601980ad19da33cc04794fd040d02b62538008806f1fec3eb8037014b013c15980330012029405694b90cbe338c25b8644815b00cc6798d8b1a3202ae0859522814b0f9c6508657001100de3fd87d705660f9c0048037014a32dc65285b72e91029601b87fb0fae0acc00480a51a2a52e46c540a5806e1fec3eb82b30066042c0528d192e5e342c1918d4a814b0acc0198793011e346c21494fd0241023e0808008806702b4055856b0066023c21580a4824716dcbd740a59a12029467883291aa9048600483e7056632d4a5c8d1682032f3c26340b7891e5d92055c08f0aa2153c0558c6d078e15442a780ab191615442a780ab18da023c019842b016e02b42a8854f0aaa02ac641843f011e002425785510a9e154c64780092362311c6b983fd07fe366465a965d19262b741b28d48816f02ac0d780b68157048c055828d001202dc06f812081570714056808f0012154c2a7810103322d2c59d88f101fe02dc09083c70822110405585bb168a0544b5d872707dd06660cc808f006610ac6aa4199814a00cc0cc819f19e1071605281c30012071437d88610012071429d893c838b04040d7853b0a7a07120e5c3fd1b3d071605280ad011e0f1401980090a9e10842168d8319ea10fc27a8d772f46319c1fe81df1b3d06be04780090aa2153c63683c72f4d040622c80ac814b040405280b7001200cc0478421085a24f46c140b7811e00cc2108378814b06bc0908009096e0024056860d02a216ec0d780a50cda4c0c25584fb09fa00440e58441280e21c400680b6814b002430680a502a316ec37a8630814b023c0568009035e087c22081c502a218342dd80a50dde2cca0a8c5530a9e0544635421f8c1a16ec5078630838b183400485bb2d761ce437781c4835f06bc05641518aa6153c1e38c888243023c019842d02a1040625b8008815b00cc0478009085a36342dd80ad0df61084a648d7a815b023c1e2821e811f002427c8009015a359c2db81211aca35840198101085e023c6b44101806604840808d64815b048401980ad04e61e2cbbb8cfe84e735943a48009096e128467382531ac502b601981211aca02b400485bb024235946b080330cd21bd437784251abe183406f81c50882265a109c6f50dde084a129c48b2ec908ae37d84f30df612bc345412182421d5c6b041218242358422b81239fb20022090d4fb1ac104062128d5e816f4d1447040ad885e35a2047c60d29921dec37786f5002222143d09297141e11040804033801200cc65f808f097e3332050c66702460f82047ccd5011e33742148cd90ad600cc3df8cbe811f00240198cbf096e19a404780090b7600cc65f84b70df61bbc37a8cd9002210742438cd119ae18343d095090396192420b93452afd023e00485bb006632fc25b8cd50aaa153c04795090cda132c05086fb0dde1bd466c8729002210740f48cd114c631fc20a8573057d02860198cbf001212dca65408f801216ec0198cbf096e33540478cd10142029437786f5141e11040e240a5801216eca6440a1927a0022047c009006632fc25b841d127a3362019c033090a002404787492eca128466b408f811e33340528cd9085233743c58cc1198e023c66685b30142334430680090b7600cc01686350ab23a8c661824b0e4e156c66d40ab8c1a2f3c2ad40a5806612bc00440a18066002405084af19b10286047841d1999023e01984b3001100ce004803319b2023c66d81df179e337421480a0811f00cc66c808f199e02446668495006d024627c8008811f00cc66c8009011e122c24a8cd7199a19b426491fd125d023e0488c9f00663364004808f014313e4666408f8806023a048c03319b20024a5e8ccd092a002466a94bd199a15542a7841d19a2273c21f80a1014a0a4c63f408f99aa155462f841d087e334201bc3fd02425662019ccd52a3a002200ac0c7001300240558091011e024493c80152c924e2c24f80ad04565e6400a8033006e5e22019c0332f0a005201bc0150cca024401b85510aa60cbc2118d0b1a0602dc30e8d00845702b404880372716127cb24825324f200cc00a85510aa633d46798cef19e2199421180b719d6187467440ad812200dc9c5849f2c92094c01980150aa2153c0568ca119ea33bc678810b2eea1b7c21187fd04e633aa056c0370456042c05680912716127cb248033002a15442a78d071a1a3424bba86df08461ff46818273902e5e4c0ca8530845708ac00a4253a4c602420cec5550aa65d82048c091053a06741298429006600541958d5884a7024414e819d0c1200520cec033033a3422103ccf1085233d20cec4291a19043e65a8429197102b619780148123) (ReplayFast.packedGroup 6 0x12c03480090aaa005403180051b32352c6c980dd0646121c67984b7083a360421f820904d22e72002c063002a013c015801d009601a401985550806094404880051b2235fc04a841f19e2366c022860b04da34cc15a85db1a2d00161288403006215542a8855300f2121c41a87cb0fa61f343ea87f90eaa1d0c2348467000e00142c0857f00f60ee4933836b1a89024621f820904d22e3a03cc41d1af9018e00a804f0056012c01980090aaa15442a98d0b1a0e34242018095090e338402284b718be268c6318c6507e210fc4a3404f8056007402580690aa6013c6858cfb09921504201825900c5013e0258069003a013c2a08242809f00ac00e804b00d2154c0278d4b09921504201806384d22e42027c009009e128443b404f825604d4191830b19c900ae048801d1a8233fc18e8d4c803b012c004801d012235846b38cff002a195c6b28ce70056358c12988030f1e013a015c015001219b425084c910ee018c23d801702664d4449883f8803b012c004801d1a0a362c0158ced012a361c25084c908fe0c5c69e402b809600746c584031a0a00cc004838f0032563c6c384871b11007600a801d1b3200cc214841d1b3e1f746c0401d8012195c00a804b0806007403c809519e2121c01540798096100c6778d071b2212544248d30803b00cc00485550aa61284264887718c21364007801d08ae53d4064404b8156029403c810f001202dc02580ad1b0e128426484de809702dc019803f000200246b78d011ae2042c14d803d09420224b97808309c6137c689804b00aa15cc2b88d2b047a00b40d582c30b5102de0008033001202dc6b78d0102165cbca7e86571a2635cc6748d2b0196094a05bc0330012016c0568d052da2195c12d8ced1a5e345405b80cba9d2156203cc0010066032c6538d4700f2350a065c0cb01d2328a087ccb1000232b400a8cb50066043c20e87dd195d03a618e8ca8819700040658d6f1a0a016c074832319d903a601996d1001212dca0980110d8e02e446940cb800200cc00480ad019633a425b95150bc2263a065c001015a0c8c68040ad80f200ca052c001014a00ca055c0010066002405594b11ac201e46ae40ab80660024a508caa814b35d46c58079196d0286b0f80ca812b123cbb3883480f3042c01b404f876a4a9201bc05b2e4d00ae00485510aa620d43e5926f0ff211a4050811b19ca58b419a834100f100662d3803107961f343a187d30f1e1f2c3fc87150aa207340ea870b0aa6094442492a51a6211a423380050afe1d4400c85f080030024052802b0002128401b804f01560ffc0568095083e32ba056c033001200fc085961f029e0322055c0370122357c052804f011e35a400480010942077c2db80ab08463592055c009094219b42b587570de21bdc26c801101d1013e01580a5012200cc0a880ab015a101c0908d291a3e33fc11a804f1a2104860048001094200ac05580ad127a00dc1fe8d81083a3662056c091015902ae0528037012204840558d5e824300cc015803707fa21aa01bc001005600dc090815182a20ff41ff8cb682a30244162412180121284a9d40958056024404a8d691956023c2008d66812b00ac1fe83ff196e023c65c4037806602940048001094200ac048810b0e2e053c01b8095015b072c6b4409580660024250810b0e2e060423c94e30c1a543c27d81510886134c39440378066029404e8001001212840858717029e02442aa8553006e02b4694804f1a22422c159874b0fbe347c3a6835313760cd409a962c809f00cc08595232e5e048467340378066029400480010942042c38b814f081200ac1fe842902d5000601580a5012200040198d6307fa0ffc6c98cb3011e3654a7e84291b2100ae0488001006600dc6b181991afa107c6ca802b011e348c6c980950ffe013a0ccc033006e000468380911ac634c42d988891966029408580090e2e53f46c884291b2a18340a89264815700cc2118d65101635340558ce681d307a44c6403780121284048803701d232ac0ce87d90fd61d0441987df0e9a06646b48d291b8254ec6b341998122002433680331a5200ac68f823f012a34446af820d29c6183494b84fb02a22202074c037014a0244019810b2c3e00fc06494f5033200cc01f810b2c3e03240088009094215442a9854f18ce31dc635845918da14a426684771aca03a40db4199806600fc085961f268a03220a7d34503bd00de0a78037001105ae0198d81025e36620a7c0090b7602940b58d0d0332053c6c14199806610746cd880b1ab20ca467a416b814a00cc20f8429029e35fc681880b1aa20ca4675414f8012161c250866d014a00cc96592d309fa110c15f857309c502960488001006600246b08d87014a161c2dd8d8d083e35ec21494d51b1102b6119877307d5029600480011b0e00de2509538800300cc0008047125e0022000c001001200dc67384b7014900de01b80011ac200cc2aa97650ff61f5c1598d11029e02b46b3810b2aba32aa056c2b31a2202b40a7c0090b6e4c74090cd41064633fa056c2b31a2200cc2aa8d672aba32acb978672806f000424280a5006e3534055c32919fd02960008d6108ca0f64019880b014a02843fd87d70566344405680ab195502b600485550aa60144a5f83ed1ace170cbd540a58066011400485510aa6153c69c91932ada))))) (q (q (q (ReplayFast.packedGroup 6 0x460a032cf1500623dcc0278dc7018e3dc412884030b6600447b58f3904da00b42ed80151e560adc77380f1021a041403281a70d520fec7b340c79ed600c47b9805d0a1a031c384882108c5031e01882991ee500c60698dc70062107c7b48f391e2a00b402e8f6b0492031c80640d3885a39ec7b594fd00b9031e1ff8099829a3d9a02ec0991cf63dbc02e8f73018e10947b4975b24ed031e04c8e7b018e3dba02ec09900ba39ea063c42b1ec9026604c8f651ede3dac063841d1ed21f74a87860d1ece10cc06982a71ee1034e0278dc71e72227c2d3955d0fbe1e3c3538f14818f3dbc04c8f6508523dca04cd4a1011a017e33e84ec809f5eb4044805f2e6a013c7b2856f032639ea02fc65f00bd01e6239908a80bf1a84027405d885e3dba027c4631ed500ce0fe93fa806300c4242808d00663d9421684291cf63dbc7b580c70ad653f47b38dc7002201e47b880991e7100cea67808c8063121433e803100663db402e8f6f05d63da4213804e80bb19f40188485085e013e9c58e7a8067121432e4031890a3d948c186a3085a107c73d8f69025e3daa00dc14b0119005600a805d2c9e0134016801b16c600cc5ba86cd006100ce019802d002a034c02e8a1525de2dbcba7881f109e07e489a86d90d0218f40278a950d6e03fc2859265108e1c6428f89d12ba22da2019c02d002a006c5b1805d25de2dbc50a81f9226a593c026870d0d7a00c45ba863d02fd00c639d8f130e522094bad834d06e1006e069805d005a005450a92ef16de44d4399803300361b045ba934501fe05e4527401b803600cc1d180d300ba00b400a8a1525de2dbcba7881b0f7a07e489a87332c9e00c432886530c7e1ac44d08b67061e5c3c982401b8066034c02e802d002a28549778b6f2e9e206c3de881f109e07e489a964f009a1c349c9801b02f203fc9a28b750d020504285863d0d6d00ce1b98015005a0c141c980f48037005401680d300ba44d434f8b610e1a1a5c50a92ef16de5d3c40e882f103e213c40d81f90e66013400d934516ea1a041c986e70066142c1ac86b680370dcc40e86c901fe0c14b5b8b7508fa29f400d8b6c802b017401680d305da27b4069805d226a0da4977802d05da28cc2f48733009a07dc00a8a2900be28e49a2873b01fe04e421e8a2f0d5a1ca423e86cd14624aec515405f80ba4bbc01680d305da28cc89a83690221017610083a9003e080497780d3009a00b41ac93cf00ba4d5c07185c10ede4ad41b882270136028c45280a9068e08a402f81eb01fe05dc0b58181181217a40d8933703210606016818115422a8c293839f2ba656720c0c18105b630420c0c5e9082619f40d8416b96e62dbc53e8a6d071901761ac92ef01a600b4b2d805d0d0e2dcc5b781f7279e00b45ba868106ae2354386838480bb034cb2d8201075e1c6489f93cf06b24bbc016821702d62dcc5b7805d16ea4aac5b0834103622a543d2868f266e128407f86dd2b9627420b5c0d32cb64f3c1ac92ef005a0b8c5e28bc9179604462f480e481eb4d145ba40d3805a2dc401680d3181a03d45eb83630222303c0b587a901fe00b49778a95180d05ae0168111181e303407a8bd706c60bdc2fe83c907d6085c19c4111805a034c07a8bd725de301c6068f13279e0bdc54f801504762faa07ac5fd005a034c606836925de0fac07a975b2572007c60780ff073e253a07ac02d180e0d0478987a9181e2a5407f40e58d02104a069c02d01a603fc5ef80e5268a00b46078c0d0d0200b454f8359268a303c60683932dea36e2072c02d01a64ae407f40d3805a2a7c01680d3146a44d41b6806f25de49ec60340d3805a36e40168bdf153e30341b6873501a602a40168a9f03de15a440f881d0ece1b243a940d3805a06045e38a9f181a1cd40f78bdf02f20e8c00f8201032a044406980e501ea2fcc2b4816b17fe206c3f8864307b2552c2fe81390f6a05120c0c02d17be01349ab826f0f8a4f3c607416b805a2dc45eb838718190586195862e82a32134a3d414f829e11544b5414f9bc2571c6de414592ba13920a0c7110e62163a09ace1b27e904ce37886f70e5102fe0fd93c7002202fc0e181450b8d04ae0f7836b1e65048e00f8e0e8243084c8f5411b8a462ec2087c46f028103ce6e98dcb109236f2074c0151451037651b8a29002a28ca06bc02d0582070c0cd40cb865245e205bcf1d065a409a056c02f2c7102ae74d8e83065e3c32052d055065e3ea2050c675222d02561978fbc8123058430b408f807e028203dd69d2e4d01e635d97bf102a0f6a031c0a30f55013e5b78b730c7a3b7c5b5404b8b7e12cc3484001800203ca019c00127d100c60008828805700ac4878ff0805700f401c8f3c803b114c56189bf1e210016b47800505910066132952304d9005639a89ed03ee055c1b2869f002a207c2b2850d003228e49a280ff027205bcb7687630cfa1ecc413965726fd00662b2850d066a144c518840b216228aa00ac73503ee0e52004cefd0caa3bfa003c1b511c5001619480d6800300140008123001100060048005000200cc6b792791aba023c6bb84292a3a35ca002c00100660024002800729423572003c001000a34046ba8d6f009600cc201800719d201144058d73042200642438d70800f00040028d010652353a002c01d000a34146a3831d1aa50016027802b003a) (ReplayFast.packedGroup 6 0x20d470684291c21032610080f11c1243c432394b721d6431c30280e30f5502fe88c84e31fb212cc889842921e9028e00a80a2816f08cc7ea801507920dc47fd8341089a26ac18c86571155028e5b78b6514fa2dcc5b881f70715018e064806301460dc2031c28d00c602dc03f8118816f018c0648419051a080435a807f022d018e100828d005a032405b80bf06de177c13386d300c2195c031801c81a70c5c6e140b78192106405b965d02163ada05bc0c9083201849e78797016d032647b8296818f01849e78632817f0a3403f40a386de007c20c82af083200b4146801104021ad404d80a3022e00742ae8112816f00b415890e48167013cb9a82af01665c6c00f8233295e16fc2d1973524c60b0404581c3089e03fc06b835111de3a8c3c487ad0caa020417a40b3ae36531cb9a91d7009e47442178ed8814b00b4050cba713ba195c7a140878962021a040c0b1016603fa03fd2ef227e197c00f806906b2020403f80a506de270405080ff268a19ec310923d051222342f396fb17b1029697784590c724ff4977807f01020d6400f806906de270405080ff268a00440c195710cf6054c31080a51cca2f5460482d1178902965478a9105a22a82050c9c101420a245ea8a9d181204e416940a18a4a07cc2b1881f0ece213c0ba8a91154222342b0407fa27e249489f807f0206236203fc201005a0204977975d003e01f432f807f09c6013c852811d120206dc05f4081a5de007c700913f003e01fc492802d221602049a288ac81032364a358080812f168408186a8812b2054180403b807a2b4a01cc03b0072214a047c1f70e6a15a440f880929321d9c34e9361080258da033c05709f222f476140578b7252bcb8540558bda0eca027c04f24fa16349e1849f008e017c02a80c70b1249e4033804f008e031c085805680cf007c084810300fa24cc354954b0b4218dc44580a506960a0a02ac04f00aa042c93e858d003e042408180b90b421aa402380578d5624bcada4055809e49f42c3971b2e6a1aac023892f00be587c04795c90ba6015402b82bb172607fc29b886d11064b2c4b7828f0e061bf2027c0670d425924027806700be4e2c24f8095012e1c844ed8047013a150a04bc5032b965e4a04ac05f24f2011c4978067009e498cab1898510fa025406784630af9025602393452b46032404b8518809f017c93c8067012a261443e80a1008e24bcab19263009e02dc05d927d0b1a011c27085f3137102de0be835681430254033898524c6011c497805f05461164050968706b5028693e858725961b3a04ac6a100cf4bbcb2480a1008e24bc03395632636568c23e40678142011c49780c700c249e402f8095016e498c93e938b020a16142c4858d093e525c07a81e10316019ca4e8b8501a503d6a4b8105021a011c03088e90a0a594404e83eb02be0c1c069d6d712e102de04a80a1008e24bc063806124f2017c64380b7093e2e7cb94858501a60fac10087f281a7184cad540b78a0e1414391809d2f3e22a204ac0a1008e24bc063806124f2030c05c8187002a02dc5f8957109de2a04883849f012902de0638047125e030cab18061002a02840c3927924c649f447485852ca20fac06940a1a5de558c023892f018e018493c805f01ea498c93e96490b0e4b2c5e995a30222046c05080f1015200b400a80c3016e049c83492150c8e39ba093c0511536195458082db1779046e535822d02a1044606783eb024e2e1207ac0c7279e031c023892f00c2044407a80c3002a0d5c88540f5818e011c497806124fa49e42c280f50a960d0cad54111a4f22a0207ac0cf05ba0fac0fd87f2818f4e2c25a804725de031a069c3570b25033e288811b1765031e4978b92816f200492540a5a87e05a44804095a08e2ee42948ba2809f3dcc02791a680bf0254ab19263016e13e4052805f06565842052d071231e023202fc05f0115025627c80b701a60254256865d26c6498c0524095a4c613e406380f5015613e49318095018e03d4067832f1dba109417e861d238903d608880f51d1e1094814861d204d044674e842520c2187482b40f5865a39dc212812f0c3a3c72063c111205a3c8c196906a81570ca4195808c812b498c06980b709f20254052d24920c60cbc7db40958cba12d405b84f9015613e405b80950cba12d40638425014a48c2063c0b7012a03d430e80c681eb3a6c21290550c3a417a04ac0d3016e13e4834924f2486197425a809481a7132424f8354816f13e405b83cf07a2161400583f909925c449c5865d01ea034c91b8f030c3a109c91240f59d2e416430e8427209d02de27c84ad01ea02dc830906b0c3a108c82b40b7895a03d405b84b51e460cb481640b781ea12d405b861d025d02de07a84b5084602da097cf1f065a40a207ac4f9096a12b417e811101ea1874046842306524712088c0f5011a0ca48ea40f586560cbc04540d3865e0cac7bf40c789f2490406384b5065e3ec2063c3cf07a219742c2800b29b648d204cc3250fcd019602380cd0192558c3ce405f865e40c202ec03f0581014654686211511013e197901e806301740188f6500be1b0c046403180623dcc02780651cf6108432c8f68809f3dc479c80311ee6013c6e380651cf63dac02e80f704ae10847b4860d0ef6031cbe780510131031e7b5805d00623dcc1e284850ce2)) (q (ReplayFast.packedGroup 6 0x11427087bf09c6128c0ed8843108210fc0d64063822e1cec020811300aa1a840168045257203fc031898b12160e7c33d41178756044e977806a81d328e45518bef181e0e9460840bb822600b405d80e92d8d044e016899881d300b407482e5151e04461f18bc0804b00b40128474806b044401e80351dc104464e29038821b4bbc082c05508c5038639881f70146038416f80c701fe0434088811325220412089c0a30e62038416f80ff0222031c50a8a370d0217b4209411180564ae2086c0e105be03fc0fe810d00560ea2086c0e101461cc406380e9146d03864c5836b06ce03840fb80a3181a038c5e44105944e28d4071c64105ad03869488b72818f05cca4540a3805a031c070868106d6015400a80e301d201c405140e3abe203fc1b792b881c30154063836b0d021cb401692ef146607d4038827514922f545fe86ad02ce03843e38bc481c3005403586e2818f00b49778015018e2f6494886c50193015451b40c7805a0cd405fc055017d006e587801a81831cd40ee81e3271e5254054832d06260ca40dd406b86b2015400a802d06de2584012c0bb017e1ccc2f3806b14662f540128a9c80d700b4074802d2e4a1a7c54880e5292a2f6c09c806a817f28dc6048bd915420624b3b40bb980e21d460640b797f62fdc5e883e3152d018e01680dc80ab00acbd640518e3a57ea015c055019200ac05b8051279e080403180bb017e4bbc00f83592a7e08bc06085e70bd62eda060c62128f625dc0638bb6817f02ec0318055019202fc015805125de02dc0708b5503de04e41cf850116aa1cbc9e780a9018225f431088670cd6316c64997a52afa022a070c36f016e0d642f380d710aa1ddc3b580e112f62ca49b6869f01c62c7a070c36f279e0d641cf962902ea02a403492b3256a018413380e10fea08c205dc055017e00ac05b8051279e02ec1b792ef18ea2cec3a788ff02720e7c636850101165e94060957c81774bbc0648055005602dc028835918ea2cec46e839f018d015605d8063019202fc01580b700a24f3c1ac92ef0a0231dc64d8b570182179c09c957d05a63ebc625810b06de01545dc40bb80c6032405f802b016e01449e7820106b2004497783af0a0231dc64d8b570e36030405d85e702720b4c0c88c4b02f6051c1b789df02be5ec4154410389ae2eba064c0c9279e01449778c9881eb04e40ab869f05f20cec3cd40c9805602dc02880c9073e4bbc5a940c980a200ac10080c925de0ebc28089050e320304045875b2afa0e22064c0bf01920dbc07a852f020631343c18c5c820704e40f781032f5230f2081c6c10ef2229a07ac30316690326064801f00a22d4c1fb8371003e018c1ac8b010efe2d6459e8b4300ea2284091872d0d0213144028de711762d348d88b4681930d6409c852f01922e2c62e8c5100ea17b4b0040c9827207bc36088a70eea1ddc3b3886525e631e445c8bba817f014427880bf00a200ac9e7835901920dbc97780f4818f1884397868102062a6432d870d018d040e34087130e1e3e6435940f595c62b9448f8ab90bce4db434f8aaf01c7190454c40c980a200ac9e78201003e17f49778ae3150e2b94a9f8621169e08bca3d40c7907a1b9a05fc05100ff4bbc565405180564f3c3af835900fe02fc0288391093600ac9e7807f017e01441c88179018e0dcc2af82012a7e007c1b788f92d6e2bac1058abe818f06543af80a9018e51240c740c7832a1d7c2af88b712fa063a028d3cf0ebe0d6428080a900a204e416f88b7193a554c0e783bc80a307cc0ca93cf06b251240638aeb15922ba42f3838b26da4b9c4d09637156a1a7c1718abf06de0142063c0a903e60e7c54a8ae7158e0a7c31094591bfe19f456f813722020adc3f140bf80fe00ac0638501279e0d6406180bf14f229ec53b85e72e1a18844d040bf818602a49e7875f06b2598c40f881d109e1fbc06480e316b21a041f180bf0825038e29183590c4210c406b8b3726da2c8c320857729ca2c0c201836f2df62cb206bc681086d032606193cf16ba2d6c59c8b2f26da0dbc59285771609031e03f806300564f3c3af855f06b2031c06180c1019207dcb31881f103a213c41780d716ba2d6c59785e7071610dc1b789a10cfa1a0c00f8b05029225cc5a4938702623f5206bc3930a4610343258b58819329ec4488a76818f140401540bf8efe0dbc595407f80560d6403f855f279e02fc0fb850101862cf45a08b3f02fe1a043dd86210e1a211a05fca75016f030c280407f80564f3c28080a9016e01fc56840b7832a157c16d8c7d0f760e3203fcacf13e22b32015c06300fe00aa035d34500d5028e05196b91819028e4db85fb17ad018e40a88bd279e4d0a015c06325de0d6405b80a306de031c03082670cfa085c01580bf01c6035c0648413180d035e06b80e3953a2a8454886b70d3e212c0e486b081af0324399841328bd03266048bd90312598c0ab82fb103e03fc3db833705ee0be43d48be0817f085c1078289111a07dc05f80c92416179c40f8bd90ece1edc0ab8fc102dd03264398c0c817f085c10784e31fb212cc84c8de504125a3a015c35900c64bbc05b80a300c2031c0158ffd09c63f642598ff908523fc2015c06325de02dc1ac80a3018e018405f806106de018c27084e31fb2195c25084b30986121401595770f0a1e343fc87d10192) (q (ReplayFast.packedGroup 6 0x94095813d0e361cf427184e105560b04195807b0942494209ece45003e0dbc01585d30356231c932848313910096012801e8257007c009802482071dc4943809081f7048c9b840f18caa00b409540e1849e00bc952823908961e141b2964080db266c127824d1b6d006e00d8153153d006e07880e1153e006c5ff812b18e228d45f5807100da1da431d80fa81e3301c070852500362ffc54f815902724cfa070cc0d01fe03846039345181e1cb454f801b17fe58946388a3503ea040c5f540e1828e1cd454f801b17fe09ac40f884f027901f60fb934925aa22ca00dca9f003601f46038beb01c2051a03ec01b0e7a135c9a2807d25ca28d203ecbf9181e303433f872d17d603c40fa807102922f5c347807d079204fc1b5808d06de541c2eb414986ca09d200dc14d181e0524606868109ae1a3c00d4149980e05340a48c0e829b4f3c0a9814d02a1054e1b58c0c82a328d4603812b0312031c5f5414d89ae052c07f813918e204ac51a80cd010239e2095cdb9025603fc9a28c0f153e05260708bea825704ac51a802b029204ae54f8525025603c40f98195002a30340c4885b103e05341b7839517ad0536bad839f181d04ae09581cf01e2065460681c710b504ae0788195181a216c40f876702550526bd68a34828f4d1460740c5819a0212034c1f1016201a2047c08f268a0312081c68114a503461b580c2819f018495c40c5811e53d404780cf0a1a4ae405ec1fd030e0cc403081be811f023c49b8c71017a023c4eb8af90a5e2ea205ec08f126e02f404789370a5e28940f8810317362a3403880c312564d843b588550b162ef2047c50d011e031497789390a562e8c9e78a1f01622a1c068949717120e4436580d10a0e030c1b58177027222d450f81a10eea1d9c5338b9481a32a1c2388bab02b2030c068880f0eda04aa068c46508e252045d540c595ea03140478aff14de2be41e380c318e2022448c8af908de052c341808d09f2372a062c08f15fe29bc0618af5017a080c26b836b16021dfc22b8afb0e66131457b40bd81862bd45378a0509ae2bec1b580c316021ccc0fa8071105a4a62047c5251286147453781f701861cd4580920b103e1f84427836b15ea20b405e808f1f3e10a457d8af1080a11c43b240bd9602030c416815d134102e6468856c80c30184a7a84e080c302f403080550369018632b8011018a02e4403806101a1031647180bd808a084400880c5017a06cca7a83af09c61c6c2fb84d4804f009c111872a82830dbc0744137aeb21a040518aa0804b0d6401592ef06de0092098c1612251048e3078122825f197c231412788023702092c3e902c502b601786a6807b00f4056404380860ec208ac1152572242208ac3d5282621749a287b881c70cbc8d240d5867e4a5a061c0c325de2eda061cbbb01c62efc0618b0301aa2dcc1d080150bfd03560618b0301c62efc06a8b8d17761b041cc81f30241035608a936d15162dfc0718bbf0e62030c2af848914462bf406a89150869045601581152f5a288a08aca8b01c62efc06196dd1605038e9e78a2301c604545b98bbb01862c0c9b686da822b030c58185251776030c58193cf2fba288a071cb8d0abe4f3c51180c3160605e426e8092818704540618b73073a030c5b986290db200549df40c3824e2eec9a28bbf0186288c0fc812501c62dfa093c0c3024a26c2061d2b901860a12092d345177e4db45c683930d822eec54581f70243148cb1f411b903e20743b386c902de073c0d141198a4223244098562822b4d145df410b95122a2c2f38a8482135c4c449409d90ba00a41224097951228840388b9680fb01c403e836b059e4a5435b407d80e203c4347813f011a541ca098e13005a028c60840698c422302011c0230e2e007c01581090216197c04e8dd5012e234c4614023a9c2042c32f802300564662011c01f29c2177c027806902160424015807d231609944918de70046114408a8fe280d35384027801f0232042c1198069014200b401595f5130e1214363899302fa19a208cc10b009e186c01589548197032c018411786460c7414a404987e6210a014c045058200a402480128053011401482c080835d6cbe24029805201042da970a80530034014804500920104031828d022e0464024804100c6046c18e892882373fc46ee84031ff504660068029008a01240208063051a045c43e80630142018c02480450232273418e8ae0823301240318041008a00a40068fd110d210cc08c8e8b1fe237747f98ffb085622c42e28ff882330c74552411790fa38147f690d72aee1e1486a89a70e823f444348ad521a1018e08d8063008a0b0430d812f021a046408b800b024a37442ea929b02420ab2092c10d0082049c8ee86a12eb64ae408c80491c8a0492097c041021a049c8ee86a12eb64ae408c811700920d3c097861b23d60494b4b9099064a295a097c045021a012495c93311085049e08c85fc8247186496741198082098c13688eb0231047e63d8a6105ca30aa08bc11b022d047608f93fd08c24dc208bc0450082045c13682630ba254bc1608062822f018c02282c10016046c95c80490082045c1ad975b2f8a1a84022800d12764cc40f396971fa205b208dc0630092004c08cc063008a0b0208bc1d723b9018e00a8041022609b413185d12a5e018c08986a10092) (ReplayFast.packedGroup 6 0x960808025230200ac014881506de47d481c82a5065e49747c640298bfa009605080252022004c0809180804b009401491f1005e028400992cf025e01041198ee1058640e4abd87890f5a0bcc07b8e49006f096c03c402f805247c4020918125223762012c02500aa00dc0979039005247c405080250f3e4044020823323e616941618e49005e086a020c025014205c404482571c9100a601280290c0a0104012805b00aa04bc02e80828083004c8c08029004a015481c826d00b602b2014d1f1004a028401681712c0a392484483eb0112404400991812072069407085e7018500960508029004a01048f890110112092c81c4041805217f2012c025002600a4020402580264604014802500aa02848f8802304aa321450d402981ce08cc8ef812f014200b408091810026098412d91f3202240e48f88023034a4224a9286ed106620e47c682410f1e00a485b957b1dc2026c2f78061235a0f7c94982a0820346b418e903881cf40e40a080e7002609b2073c0a123e239248ef91f3024e20cc3a092ef2d5a52fa056c32328263e32012c02520720b0c0569181063a46b2056c23323be028400991f30b5a039c72480ad0f0a1e1c93787430c02049c844825d23e1039e00991df0142597431c91f1004640440739088804b40e400f8e49014204048c0802523be040c8f985ad015a1e1c3a1812723e200ac09d4103825e0adc44d4101a3be028481c801f1c92004c8f985ad015a1e1c3a181270bfa47c2012d439025e040400980248203040408181158bfa008a081c101207202848c082471dc2015408a81031c91045600f8101a07202848c08247006a3b848ef8055005a04048f881a5004609b4abb87870e8654948088115029104060508247058600b408082150f0a1e2493787ad0c020bbc84480f704be3922080c5ad0b62040209ec217002a00b423a8221179904be09e8147025e44fc8f9413d827a051c0508015025e47cc009811504d904f60a3812f23e6004c8c0813d2071052609e9180820347d408091f2828f40e40a0c02b23ea0cac8d6413d86463e3209dc32523e904be05080f123e102e61b7867a811b0c3480f406d86460c2c7af4043aabe0234b9a804f002602e403393632ea6127c021812f00da11b47358ded049e38ba097c067027502e60469735009e16f49b1926d093e09da046d36301720234b9a83d7002612b409e901b0a3604ba09ec01302820c9c835813d20dd05060098f251e4604f612c812e811b5cd4009808d027a019c10c413d8026146c046d3632e6a004c046808f04da02e61eb801300ce0a8a046c4ad011a004c05c91a100ce465a05cc3d708a902361eb8013027a4d8c25680b9011904f612885df2e6a04ee009812f84da023a046d1a30646023205cc32f064a00c2036c06d09fd024653f946113d500e601c8f188057024401597ad01234bbc231813b2f56172c2ca97bf0b220f6c2e884f90b6e04040488843019a04bc9fe82bb0172260c25093a882775eac9a287f4825f4b4c048412d88da38ba095d28708be024208ec50d2fad03ee39184492a8e1a32062d3e70d11004e07d836f0256004c2de84f907a649b408e800f09e65b22009c013025600ac3dc811d268a1bec06f80c4825700ac761411da5de047400981258056118c091c06b01410476ab185bd0e7603ec936800d023a4ba40ee812d0b56209c2c886952a35047601580fb06de047423185bd24da003c1e9873b0bc6231cada411d840a4ba2081c0f7143503ee977802b08c603ec05082e9002903ee0508015059a004c1e982fc81f3016c3ac40c1873e227204bc6a50a9a247203dc5fd1c1d00fe00f864f00f6007c32f803f04c2025c2a1407b825e007c13094c7018216d42e6807a818304bc00f80a104c2097c32f94c7259e5c8404b908b09c20bc42cc40978cbe587a019c1fd0066018497b4089811201545448ba5027e030434286d90d1e023498580f9012e390a07cc0fb018202245d28685151204fc36c8055144207d41cf8393073a2c045c58b7103fe10ec0c286a10e7a030c347827f024a1cb4303808d175a01847ad93df276606f4a6e80f881f703040448ba5151201545da84c1103e1d9c0618097059d03060448bbd268a052c5448ba5160204ec061899f00620d645de9345160202245d292ef176a2a2402a8735012e4c7a044ca8925de2ed40448bbd01f62c049778bb501862a240fe8089177a015451081f91236245c340836b02062e2c0c2808f04d65bd41c291e70826203440f870d0d361a645c18bad0f62211c0b3861f0c4e07ac3c080c12a4d040e54480c306d602245de868125de2ed41c996f481132a2406192ef176a0154510808f0f2a207c3b3899f172e022404b846314ce39842a28ec081f757c406140278a1a4b1cb0f89a88047008c95c80271c8a24243f280fb0555008e01190a481f70ca4a334087810e504a03dd75b0091009e85280232f59009614082bc8047015401294391c8a587c013804d0026008c07d892c8047391431c80252872009c026801300f61c74a3383590ee2155c011407bac3e174c08e803f02060792013ce452c3e174c01294390022007c31c802705aa00fc0919371004a391431c82d903ba587c00f80110ba6009c031802d002601ac3f2807b097a050409b925080f700b49a293ed161d009672294670056)))) (q (q (ReplayFast.packedGroup 6 0xa6015801300224d14066938902be00a4b0383eb01121764286867d01520d6497492ef03da030c26e803502d6059c209838d0caa04f49d68aee80534d140a9801100265f5c2cb8133068a58b2008c01103064d140a9954f02be00ac009873b00520dbc0bd879d05760a2c133402980263d6c3ce82bb00a200a2008c18325de004c9a280c506e241f4015817b04ce0894008418786223d42062c183268a054caa7845b04524bbc062827b002300442714183a68a03320c0c1050f3101566df8ac4806b015401a40dd80aa03720bfc05510bd024602a8090812f015404b412b80aa04aa05dc055017505f602a891881d30154074406580aa0192003c055000d05ee02a887e82f301541bd417780aa504a0b9c0550d4905c602a8a1282df0154392416d80aa174a0b5c0550c2905a602a874482cf015469d416580aa5cb2008c0110b3d058e02a89b282c301544d8415f80aa537a0aec0552e4d056602a967482a70154a9840cd80aa03320a8c05513f1053602a89fe8293015450a414780aa28720a0c055142d04f602a8a0482770154519411f80aa27b208ac05514a9040e02a8a18820301544f940fd80aa282207dc055147503e602a8a4481df015451f40eb80aa27da073c0551405038602a8a1a81bf01544fa40d980aa299206ac055143d02f602a89ee814f015452140a580aa27f2049c0551401023e02a8a24811b0154508408780aa27a2042c055148101f602a89fa80db14ec05e40678b3a01b4046405f80aa53ea02cc10d1c79014e02a852c80930c5c04540418646022a01fc3290626377a01bc055000200d676180a0804f009c0278e8e804f017c01380b30086378c0109025206213dc7f7402780ce40a2010c10d238d006602a8018801300240708f00801301041e2800900421e44766402180820f140108843006e015474a808700f9008602083c50b76008411580488043010474a85b300120a341e28035006e00fc77e80131d9a093c10a87850e82015400880210df61bd4377862d1df6021404780271d3e220406a81ab0141009e77e8041078a009c21980591dd6008c02987c880b303ec049400980820f14004816301be1bec0424009814a006c01b803f001100de02083c500560362010c0a10586010474a85b3078a00d401680211dd600dc11982150f0a49bc3008e9f00023bac02083c507fe4e64011403780820f1408a8000804300840b88041078a00042fe95ac804300b40208e950b660f1401a8233042a1e143fc800100aa120431180eb0986134426480371d9a1b8c01082652b5a0164a09807c80433be402083c500562054780802108d652dc73f925d1d7d00de02083c500264b3c053803704ba422a01bc041078a004c9678eff00023bf4ad6803701e1038674a832b1dad0366ad680d88083038474a8f010082258a070c4f91dc1036600080a0812b1b5437240938e52133c07c407f80261a8203ec3231cfd000602a807d000201fc50d80c325de2e54399801505ca2de49b68b8701264d145cd812f1509024e5ca8b8715ea05e4049407f800202541b8807d05da01fa04ac07d05da000400a816525722834bad8a610d42296c9b696b714a101f6016801b00022e5c0b2936d18a201f40628c7b012a1a8495c915d18e50316bad809580260aea03ec02d003600045cb816526da31442fe83eb18f209e44518095018a31ec9a292ef167a160c6398acd06e201f41a4847d18dd0316016801b00022e5c0b2936d18a20e4c016801b00022e5c0b2936d18a209bc63c80d9018a1f0a06cc6c114ba4e841be8b3d039e53d463980fd1599031652e802d003600045cb816526da31441378c79104603144ce8b3c818b53d4639966515990256350975b257231cc8ae8c7a80ff00b45168001143617f41f5816504524db4528807f07260e4441f8a6080ff00b45168001143605949b68a5114ba4bbc52f873313ea00b45168a5b00fe2834368813900fa1cec045850d0cae16aa03fd345025e2982000c00100fe4bbc04a407fa5de031403f800114b630fc63a8c4f020603ba062c00125220dbc35080e6812b00b4073936d17d101fe03f8001818a157c230810101c24a449b68001159a036455b8ac10dae0be456893452eb629d4009839117ba02548964001820203849b69291023e00046218c41148e0dacb32881f103a1d9c364812f188a4d143b08b26825f599440e882f103e213c1b583930d0210e432a84128003157c08080e125224db408f81f702ae0d741f18c7914be000459f9345106e1b041c98120800304e41c88000823f314c1f18c3a8203157c016847515262fb4035929112c90316062847527fa4bbc09e40c5818a03849f389bd0206040403f4103a68a53d43a74101a5de296c61f8c4f18ea03be1cb8b3a818b03844de93e70abe193407781010026040c062873b05822264231972d1391040e00981fd05820c6c030846313910406bad92b90d11038655480e1023e5d6c977836f0202039a070c0e125de039a070caa901c20dbc080c101185231e41728a5e820304041f18c1305ca291a080c3e318810386554855f0db24ae407095f12e3e1b42073cc7314b60b9461240e1941a2cf41728b1c815b1424045409b8bce17ac061404389f2010a041c04f058101e62d292850701002600480a08083498c012402f8caa0222014d3af0e51) (ReplayFast.packedGroup 6 0x5f4c04e8aad117e206c3de80a7154e02c608d97d6814f0e449b4409f80a24d1433b8907010a029c04f97d2814f0f8c58d409f813a014433b81f90272027c60c8c152e9e145405880f6813f1cd42af807902ae56440e8867d0a1a1c12042c05d00a2021405380f90e664d1407e81f3013e207c33b80fb072a01f204fc0850e661ba202ec05d013e029c04286210a461a040cb884701fa1c3495c807d06b20e1204fc73100a202ec04f8ab325720dbc60d96771851027e04f8034817b00b4547409f8176014404f92b915620dbc1f18c18813f143c40f884f013e02ec34088cb0d6d02ee0fc80bb16462c8458e85e70d021ac43899678817707e4388881d105e02ec05e96dd156502f631085270d2502ee61a95f1156102d69a28b22815b0174b32881f281e213c35c40a5800e13b2051cc33073e2c7a03dc1b1256e021a02ec1f903ee01f202bc007006101460198034809b011403d4019a98e00642dc970a8033017402b810d026a048a003c0ad000e006497780a4803300d4056801500320dbc02692ef0175013601a80ad002a00641b78657000e0144026802d044e05dc00080e9014604dc03e888d2c69029641d8079014902b603f82c1019e0592052c7bf011b04144214025800201e4082802480eb023480e80e3006101ce039807500f9009e0108027008902860828e62811b1154046409b810222ba049c36701a1021e19e80ab0159020604092ef0249020695c80cc801300b4b70855f001200d403592b88013157c03e80cd0102002203ec0df010e4bbc03e811f019a02d4004c105001101f6086809b01ce037c04392ef02e6045c0a680a525ce206c3f88079012601f497481dd01420aec2b68101017a04549db879901d5040604992ef00f20aec2b6810d01be021c0b98117029a0294973881b102201f49b6845102024e0c075411b895e3d5204dc14d25de037c03c811701261b64310854b0135045e049807d01be021c28a81168127024c08bd2ef0149024e06f8087022e039c1cf814d01261a0414f4117a5de029404e80ed02a1037e9a280e729ea037c0a680a50e6e4ae4049835901da035c0a8885500da208c0ad807c81db1214bec404785ca19043d388451032011c33040db820a028204ec6cb0a72045a04dc10524710236792832720dd00b6016803480a34d14949800f0295011e2ef821704c9011604d8088802f0b04977812500a1003e00780ed024a5d6a007c01300f2027439c853f011900361a08016800b046c022800f25de01e439d80052e3206c47aa888e800b046c00692ef008a047403c80db0e7606f402384af0009047603c86cb0a720b1a08dd2ef00f24d140bf410b826213ac001c3110005009e013805904a20082029c01f0087014c713810b008638d2085c0531c4e046c6d6810b084e38ac2178e31023a0bac096411d80a61b0c713410b821636b208dc053009e389a085c0531c4e042c25c842f1c61042e0298e2724c6053a029c05300fe38d2029c053085238c2029c10b00a60b9a085c3c50215014e029841f1c55042e30d898082130424085402791ea009a030c06124a904660308164822f01fc1634115835600ca07bc1ef023503d60f9811881cb01e437f403d807a249a06cc35f01e900967a7802508064b22062c0210806016204fc5e7000102460488a86813b004c184408d89da06a4138870080ff01fc03cc07900265d6c4f04079820a004c1564027804e408a019c03300f20b8c97782e101b217f400f803d07d6058404e835906e20d0404f808d152a0e440b18f130229027e04e85fd00f20fac1b88341003e00f401982e105c64d143d481690726045203cd2ef02ce05ac04f92ef02ce05840b5803301120b9432084dd013a004c1ac802d027a031404792e903b204e40b793c509d220ac40f881b03a6051c3d892d900f2022c1c8817125f23d5498097d704de19f425782f727520b2c2fd83330b46214203cc09d06e2018c03c957d129103160b592ef018a059a04ec033013a0b841728088813b058404e80e525de4ae40b3813d2be205aa072c09d00660b8c97792b901b20234af8814c813b0274bad8162813b5d6c0474033813a4bbc0198b0b01dd00ce9778161013a03941768ab102f2007c072809d05da2ac4037805902c20db439a803302c64d14bad85af002604e41c88945023a3082019c01f01ca02741768ab100de01640b0836d03f257c434083930b5e308495c92650066497c28683410aca23143d740e582c2027404280bd0bd20db407b934501ca05a207bc09d02c202f41b6873501fa04e44438000818b57c40b0409d81864bbc5bd814102d60dacb32881f103a1d9c364809f15de0274b61817502d203dc789875302e1027e0619665103a20bc40f884f06d602249a292b902d21a0409796690d6e05c43868655079a00ca04ed2ef16f6050400a80c302d6599440f876706d607e4577809d2d8604e40ba81690062022c07b80130722046c08e817080f3018c5cf405d8026020a00bc2ff0602005c6344051820a0ab201ec05904ae008201dc251254a4ec403c4039807200ec80d831f205900ee194832322e900e67c88f23022e00c2014c03b007a00e2008c0110d9a00ac009934502fe01940af8153019a059402e9389057600a41338055071226ec0f18051013e1bdc39c8181025501469c481ab0039)) (q (ReplayFast.packedGroup 6 0x403540418002026a004c0010011003e000800e807f000406e403d800202e200dc001003500ee00080b68073000405f40378002262200ac001002900ce00080fe8057000433d40298002262a013c001029100960008a908047000409d40198002302a00bc001152d004e0008aa080230004064400d80022f52005c0011811000e54e8001801a000c01a80010bfa007c014800a801b000c2fe8035000201141f580330022095c12a8053001a004c32b801f002e00fc0134013806e006400982c10232006400980030bfa06c41438033007200341f580452aa1006600380030bfa006443e804500e9006600f8003800e000c01582fd000600ac27680030032017c977836f1222138a001c003009e00ea001c10d00fe00d40008023004a016c0ae8002807701fc1604039a7120172019c2c30065000e0018952805f4a4402e402580064262010c0031e2100760018ddc802f000c6de400b9be2000e03f80030042001c00b800300da21f4044800b005e0092001c0170bfa005c00e80890072195c0014039800e005c00e8089006a002c1bf401d806a002c03682490496007432b811916a22d7c6d58019085a1bca017c04d0caa019a012c00b00c50076021802b003a0924125802e803b010c015800b00da0094226825101a5000e005801d0ace00f401580390caa000a014c0730009005e036801704da0086015800b013201a402b40178016005c001802b000e06c2001c00b0322008432b8002804b002c1dd802b1355005e0098233002e4bbc009800b004a195c085806b0582033c03240258106010200bc049023200b4005806d003a159c0128017005200f42018039201a1954242803b0db21a3a024c0130f22001c020c00b003a00f40788038807b0c440244039801644cc1948f5e805f002c036928a802f002c036805906520c446e2400380160cac001400b8016013c005802f00fe005a017c66f0095002e036802d00720d64009802f0cfa195c015800b04660fac01e92e106520514083400b800a002c01c8013005e00ac036821d298a4e2432b8113008200da021c06d01560a1c1248058805f00bc01c8013000e01c2017c0390026010c003806d01560a1c01e8021005e1f8a021c02d001601b4119821d000e010c03d900d074d002e0058050808301b449483291295002e01c801300da0104242800b04ce00ac02a812900c2005a02ac06d04ce00ac03b400b890a19e41a083c12752021c09497790016015203bc36f00f50106003803900260104038c02b01560e9c3f1842905fa017c0c6404180da00a401682330072004c13390350b36085411b8787201a1d0c02083291e7a03cc7c48f95024e3e4a021c06d015603141c14041805a01b402c802100ee46d409391a8807300b400380390056029201cc06d0082010c018832922d6008420189510bba04fc247849500fe1bac8b98039155605548b6406d800e01b4086836080db001c036807102da0574b16805b2fa64bbcb4d407180fe01b4038801f02da0dbcb1640718582010401880cb06524334078802b004101b600380ab01660e9c27680130fc610a40c6808b065e017c8e54069865e1c7a031c61106160c8c79b4041863a0102026c87b119d0096012832907b900960c3808a80234db402e4005a5de004400f800500c6036c00a803300024db4012807102fa023c06a96b70205009600080450bfa0282008c00500c653d4008808f01aa03842fe80890e5e598c95c80c3008a0d642fd80210dc22682008d4f5003e018c00885fd0002011403880a08023007c031803700e20132002d7d3000a4bbc03c80110e0a12b400f85fd004a00d2008d2ef00f212bc259808c800b018c04980c325de13749a2873b02b202a4002810f01ca015c33e80112a262eac57d80f51741018e0168a7d150a022403e92ef150e030c2fe81090f2a207c427806314de4ae49a28359151a00844d086e1086d018e04492ef01224db454183910041011e3be804680bb4bbc02e808500d10176be9806d00c602045e280ef00f2017458f80af07363b6a036c063178a1894617405d80ba018c0408bc500f201440fe809b030a07040a18545097614ec299856d18660e7442c406380ba30bc0288aaf00d2018c1b78c17012e4ba46198681013a1ea403682f7185a18849bf86bf0a2e025204ec051012e4ba4619806306de305c0348aaf2f522c7a04bc05d00f202c40fe8b1f00a201a4557806306de305cbd48c3280c70174557806906d601e415d827d25725d6c1d483ab163e028c61981d90e324334060838900c621741ef406980d230c202ec05d25de01a4557405d816a01740348097187230cc02894f5164a1a841b780d91839025e03480b500a24bbc03c8c31005a2f1433b8c17268a0aec17c8b1f04de4dfc1c887c106ed01a6042809d014d017697786d900d2017405d92b880d34bbc04b806900ba2c7a05dc05106de25e2034c0b525de02ec05e806901dd02f61cc86c1024102ee02e8c2e816b308c9778085183d029e02e8c38813b021405a8c350e6e2acc028867705f6306a042c05d013a2ad4042805d013a1cd40fc80512cca207c053836f072a3072053c05d013a4ae4592809f82720dac02b409d813a014404f836b268a029c09c805706de00b408840a7805a03fa04fc0bd013b1cd42af807905764d14137809f14e6) (q (ReplayFast.packedGroup 3 0xb4003802106b20dbc001974f007a207c4278001002603b40128017001e1112000c01b005a008400180430e6e0dbc1ac80c70001000e00d802d00420dbc00380030032002c00681f5268a1ccc0ab869f0066179409c803b2b22003e33e800e8043006c016800700421cdc023802f2eb600aa010c02d008a000a003c02d0062010c1b78007004200a40168003006e04e40208032806300b40038035005e00c4014c1f90e22207c4278001005a006c0148038806300b4001800d06ba00c409c8049a57200ca01ac01b05ca00d201cc0d7007100260378008803700b400d40458016006404f83ad0065000600089608087) (ReplayFast.packedGroup 1 0x977801b005a0004011807d0022000c00a80270bd20db40564003805a000403e8011007e0dbc04f80488003000400f80050012005400e40018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34084 : (runProg 6 (evenMask 217) (s34084,get4 s34084 0) p34084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h76 h82 h88 h90 h94 h96 h100 h102 h108 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R Z7215 u82 82),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4749 u76 76) u124 124),Z7766,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1828,(R Z5406 u124 124),Z1828,Z1828⟩,⟨Z2700,Z6790,Z2700,Z2700⟩⟩,⟨⟨(R Z188 u76 76),Z3984,Z7331,(R Z188 u76 76)⟩,⟨Z1064,(R Z4924 u76 76),Z1064,Z1064⟩,⟨Z2134,Z5824,Z2134,Z2134⟩,⟨(R u26 Z2978 26),Z6898,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z379 u40 40),Z4192,(R Z7542 u88 88),(R Z379 u40 40)⟩,⟨(R Z1283 u90 90),(R Z5070 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2341,(R Z6199 u82 82),Z2341,Z2341⟩,⟨(R Z3226 u94 94),(R Z7021 u40 40),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4460 u120 120),(R Z7645 u40 40),(R u79 Z645 79)⟩,⟨Z1492,Z5221,Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6619,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7124 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7237 u82 82),(R u65 Z30 65)⟩,⟨Z948,(R Z4781 u120 120),(R Z7801 u40 40),Z948⟩,⟨(R u38 Z1931 38),(R Z5451 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z6816,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4040 u120 120),(R (R Z7400 u88 88) u94 94),(R u65 Z233 65)⟩,⟨Z1086,(R (R Z4950 u76 76) u124 124),Z1086,Z1086⟩,⟨(R u108 Z2165 108),Z5959,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3031 63),Z6929,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4250,Z7568,(R u1 Z415 1)⟩,⟨(R u26 Z1301 26),(R Z5099 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2361,Z6319,Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7047 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4561 u100 100),Z7682,Z692⟩,⟨Z1520,Z5292,Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6707,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z7144,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7255 u82 82),(R u65 Z63 65)⟩,⟨Z977,(R Z4810 u120 120),(R Z7832 u40 40),Z977⟩,⟨Z2006,(R (R Z5614 u100 100) u120 120),Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R Z6837 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z285,(R Z4104 u76 76),Z7486,Z285⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4992 u76 76) u100 100),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2187,(R Z6035 u82 82),Z2187,Z2187⟩,⟨(R u63 Z3128 63),Z6968,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4301 u120 120),Z7594,(R u26 Z478 26)⟩,⟨Z1369,(R Z5156 u100 100),Z1369,Z1369⟩,⟨Z2387,Z6455,Z2387,Z2387⟩,⟨Z3318,(R Z7087 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),Z4680,(R Z7709 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5314,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),Z6733,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3593,Z7170,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7277 u40 40) u82 82),(R u65 Z128 65)⟩,⟨Z1016,(R Z4867 u100 100),Z1016,Z1016⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5762 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2884 u40 40),(R Z6865 u40 40),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4140,(R (R (R Z7515 u40 40) u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1188,(R (R Z5051 u76 76) u120 120),Z1188,Z1188⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6103 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3195,(R Z6994 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4356,Z7627,(R u79 Z551 79)⟩,⟨Z1402,Z5195,Z1402,Z1402⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6543 u40 40),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3399,Z7106,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R Z4726 u120 120),Z7738,(R u79 Z747 79)⟩,⟨Z1782,(R Z5361 u124 124),Z1782,Z1782⟩,⟨Z2652,(R Z6752 u82 82),Z2652,Z2652⟩,⟨Z3654,(R Z7192 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7219 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R Z7778 u40 40),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5413 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6796 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3992,(R Z7355 u40 40),(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,(R (R Z4934 u76 76) u120 120),Z1074,Z1074⟩,⟨Z2142,Z5839,Z2142,Z2142⟩,⟨Z3008,(R Z6902 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z390,Z4208,(R (R Z7549 u40 40) u88 88),Z390⟩,⟨(R u26 Z1289 26),Z5075,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2345,(R Z6219 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7034,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4484,Z7651,(R u79 Z656 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5254,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2527 113),(R Z6639 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7128,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R (R Z7241 u40 40) u82 82) u94 94),Z35⟩,⟨Z961,Z4786,Z7813,Z961⟩,⟨(R u38 Z1941 38),(R (R Z5471 u100 100) u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),Z6820,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),(R Z7412 u94 94),Z247⟩,⟨Z1090,(R (R Z4956 u76 76) u100 100),Z1090,Z1090⟩,⟨Z2171,(R Z5987 u94 94),Z2171,Z2171⟩,⟨(R u127 Z3061 127),Z6944,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4264,Z7577,(R u65 Z440 65)⟩,⟨(R u26 Z1305 26),Z5123,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2365 38),(R Z6363 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7052 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z696,(R Z4576 u100 100),(R Z7688 u94 94),Z696⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5297,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2545 49),(R Z6717 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3545,Z7150,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7263 u82 82),(R u65 Z70 65)⟩,⟨Z982,Z4834,Z7842,Z982⟩,⟨Z2015,(R Z5647 u120 120),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6841 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4111 u76 76) u120 120),(R Z7498 u88 88),(R Z295 u102 102)⟩,⟨Z1154,(R Z5001 u76 76),Z1154,Z1154⟩,⟨(R u108 Z2217 108),Z6055,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z6972,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4306 u124 124),Z7601,(R Z507 u76 76)⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨(R Z2396 u102 102),Z6479,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,(R Z7092 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),Z4696,(R (R Z7716 u40 40) u94 94),(R u15 Z727 15)⟩,⟨(R u38 Z1730 38),(R Z5325 u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2610 49),(R Z6737 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R (R Z7174 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7288 u82 82),Z141⟩,⟨(R Z1020 u82 82),Z4900,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2105,(R Z5773 u100 100),Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6870,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4160,(R (R Z7521 u88 88) u94 94),(R u79 Z341 79)⟩,⟨Z1195,(R (R Z5055 u76 76) u120 120),Z1195,Z1195⟩,⟨Z2301,Z6135,Z2301,Z2301⟩,⟨Z3200,Z7000,Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),Z4366,Z7632,(R Z562 u76 76)⟩,⟨(R u26 Z1409 26),Z5201,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6563,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3436,Z7110,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z753 79),(R Z4733 u76 76),Z7745,(R u79 Z753 79)⟩,⟨Z1788,(R Z5378 u100 100),Z1788,Z1788⟩,⟨Z2665,(R Z6756 u82 82),Z2665,Z2665⟩,⟨Z3663,(R Z7201 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7224 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4765 u120 120),Z7784,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5417 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6804 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4004,(R Z7370 u40 40),(R u1 Z201 1)⟩,⟨Z1078,(R Z4939 u76 76),Z1078,Z1078⟩,⟨Z2146,(R (R Z5860 u120 120) u124 124),Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6907 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4236,(R Z7556 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1293 26),Z5082,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2350 38),Z6255,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3239 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4500,(R Z7660 u40 40),(R u79 Z660 79)⟩,⟨(R u26 Z1506 26),(R Z5271 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),Z6659,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,Z7133,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R (R Z7246 u82 82) u94 94),(R u1 Z39 1)⟩,⟨Z969,Z4794,Z7817,Z969⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5504 u124 124),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6825,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4062 u76 76),(R (R Z7437 u40 40) u94 94),(R u38 Z262 38)⟩,⟨Z1094,(R (R Z4963 u76 76) u120 120),Z1094,Z1094⟩,⟨(R u108 Z2175 108),(R Z6003 u40 40),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3092 u44 44),(R Z6951 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4290,(R Z7585 u94 94),(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),(R Z5128 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2371,(R Z6379 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3267 63),(R Z7071 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,Z4628,(R Z7693 u94 94),Z706⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5303,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2550 49),Z6721,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3566,(R Z7156 u40 40),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7268 u82 82),(R u1 Z92 1)⟩,⟨Z986,(R Z4839 u100 100),Z7852,Z986⟩,⟨Z2027,(R (R Z5669 u100 100) u120 120),Z2027,Z2027⟩,⟨Z2863,(R Z6849 u40 40),Z2863,Z2863⟩⟩,⟨⟨(R Z299 u102 102),(R Z4118 u76 76),(R Z7503 u88 88),(R Z299 u102 102)⟩,⟨Z1171,(R (R Z5020 u76 76) u100 100),Z1171,Z1171⟩,⟨(R u108 Z2224 108),Z6071,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4318,Z7609,(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),Z5186,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6503 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R Z7727 u94 94),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5345,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),Z6744,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,(R Z7180 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R Z7292 u82 82),Z159⟩,⟨Z1025,(R Z4905 u76 76),Z1025,Z1025⟩,⟨Z2110,(R (R Z5781 u100 100) u124 124),Z2110,Z2110⟩,⟨(R u113 Z2952 113),Z6881,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z4174,(R Z7525 u88 88),Z353⟩,⟨(R Z1204 u32 32),Z5060,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2315,Z6155,Z2315,Z2315⟩,⟨Z3209,Z7012,Z3209,Z3209⟩⟩,⟨⟨(R Z589 u44 44),(R Z4432 u100 100),(R (R Z7636 u40 40) u94 94),(R Z589 u44 44)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5205 u120 120),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u108 Z2497 108),Z6579,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3451,Z7115,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R Z7751 u40 40),(R u15 Z760 15)⟩,⟨Z1809,Z5393,Z1809,Z1809⟩,⟨Z2670,(R Z6761 u82 82),Z2670,Z2670⟩,⟨Z3680,(R (R Z7205 u82 82) u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7231 u40 40) u82 82),(R u65 Z26 65)⟩,⟨Z922,Z4772,Z7794,Z922⟩,⟨(R Z1922 u102 102),(R Z5440 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),Z6810,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4028,(R Z7381 u40 40),(R u65 Z225 65)⟩,⟨Z1082,(R Z4946 u76 76),Z1082,Z1082⟩,⟨Z2156,(R Z5870 u120 120),Z2156,Z2156⟩,⟨(R u63 Z3019 63),(R Z6914 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4242 u120 120),(R Z7564 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1297 26),Z5087,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2357 38),Z6283,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z7043 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R Z4508 u124 124),(R Z7670 u40 40),Z688⟩,⟨Z1510,(R (R Z5275 u100 100) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6691,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R Z7138 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7250 u40 40) u82 82),(R u1 Z43 1)⟩,⟨Z973,Z4798,(R Z7828 u40 40),Z973⟩,⟨(R Z1998 u40 40),(R Z5508 u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2804 u102 102),(R Z6829 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z275,(R (R Z4084 u76 76) u100 100),(R Z7454 u40 40),Z275⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4987 u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2179,Z6023,Z2179,Z2179⟩,⟨(R Z3096 u44 44),(R Z6957 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4297,Z7589,(R u26 Z471 26)⟩,⟨Z1363,Z5137,Z1363,Z1363⟩,⟨Z2380,Z6411,Z2380,Z2380⟩,⟨(R u127 Z3293 127),(R Z7083 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z715,Z4652,(R (R Z7698 u40 40) u94 94),Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5309,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6729,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7272 u40 40) u82 82),(R u65 Z117 65)⟩,⟨Z990,(R Z4863 u100 100),Z990,Z990⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5702 u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2877,Z6860,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z315 15),Z4128,(R Z7511 u88 88),(R u15 Z315 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5040 u76 76) u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6087,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3177,(R Z6989 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4340,(R Z7617 u40 40),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5190 u120 120) u124 124),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6527 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z7101,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R Z7731 u94 94),(R u79 Z742 79)⟩,⟨Z1765,(R Z5350 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z6748 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,(R Z7187 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,(R Z3976 u76 76),(R Z7317 u88 88),Z164⟩,⟨Z1052,(R (R Z4919 u76 76) u124 124),Z1052,Z1052⟩,⟨Z2125,(R (R (R Z5786 u100 100) u120 120) u124 124),Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R Z6887 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4182 u124 124),(R Z7530 u88 88),(R Z375 u40 40)⟩,⟨(R u26 Z1236 26),Z5066,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2330,(R (R Z6179 u82 82) u88 88),Z2330,Z2330⟩,⟨Z3217,(R Z7016 u40 40),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R Z7641 u94 94),(R u15 Z621 15)⟩,⟨Z1469,(R Z5212 u100 100),Z1469,Z1469⟩,⟨(R u49 Z2510 49),Z6599,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z7119 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z767 15),(R Z4744 u76 76),Z7758,(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R Z5400 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6767,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3697,(R (R Z7211 u82 82) u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R (R Z7216 u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z4750 u76 76),Z7767,(R u79 Z793 79)⟩,⟨Z1834,Z5408,Z1834,Z1834⟩,⟨(R u49 Z2706 49),(R Z6793 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3986,Z7340,(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,(R Z4925 u76 76),Z1070,Z1070⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨(R u26 Z2981 26),Z6899,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z380,Z4194,(R Z7544 u88 88),Z380⟩,⟨(R Z1285 u90 90),(R Z5071 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,(R Z6203 u82 82),Z2342,Z2342⟩,⟨(R Z3227 u94 94),Z7026,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4464 u124 124),Z7646,(R u79 Z646 79)⟩,⟨Z1493,(R Z5244 u120 120),Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7125 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7238 u82 82) u94 94),(R u65 Z31 65)⟩,⟨Z949,(R Z4782 u124 124),(R Z7802 u40 40),Z949⟩,⟨(R u38 Z1932 38),(R Z5452 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2768,Z6817,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),(R Z4042 u124 124),(R (R Z7404 u40 40) u88 88),(R u65 Z237 65)⟩,⟨Z1087,(R Z4951 u76 76),Z1087,Z1087⟩,⟨(R u108 Z2166 108),(R Z5963 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3037 63),Z6930,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,(R Z7571 u40 40),(R u1 Z426 1)⟩,⟨(R u26 Z1302 26),(R Z5100 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2362 38),Z6327,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R Z7049 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4562 u100 100),Z7684,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5294,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6711,Z2541,Z2541⟩,⟨Z3525,(R Z7145 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7256 u82 82),(R u65 Z65 65)⟩,⟨Z978,(R Z4811 u124 124),Z7838,Z978⟩,⟨Z2007,(R (R Z5615 u100 100) u124 124),Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R Z6838 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,(R Z4108 u76 76),(R Z7489 u88 88),Z287⟩,⟨Z1129,(R Z4998 u76 76),Z1129,Z1129⟩,⟨Z2189,Z6039,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6969,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,(R Z4302 u120 120),Z7596,Z492⟩,⟨Z1370,(R Z5169 u120 120),Z1370,Z1370⟩,⟨Z2390,Z6459,Z2390,Z2390⟩,⟨Z3320,(R (R Z7088 u40 40) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z722 u94 94),(R Z4684 u120 120),(R Z7710 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6734 u88 88),Z2594,Z2594⟩,⟨Z3595,Z7171,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R Z7281 u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4880 u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5768 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2912,(R Z6866 u40 40),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4142,(R (R Z7518 u88 88) u94 94),(R u79 Z334 79)⟩,⟨Z1189,(R (R Z5052 u76 76) u124 124),Z1189,Z1189⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6107,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3197,Z6997,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),(R Z4358 u120 120),Z7628,(R u79 Z555 79)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨(R (R Z2476 u40 40) u44 44),Z6547,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3432,(R Z7107 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R Z4728 u120 120),Z7740,(R u79 Z748 79)⟩,⟨Z1783,Z5362,Z1783,Z1783⟩,⟨Z2655,(R (R Z6753 u82 82) u94 94),Z2655,Z2655⟩,⟨Z3656,(R (R Z7195 u40 40) u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R (R Z7220 u40 40) u82 82),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4755,(R Z7779 u40 40),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),Z5414,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),(R (R Z6799 u40 40) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3998,Z7359,(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,(R (R Z4935 u76 76) u124 124),Z1075,Z1075⟩,⟨Z2143,Z5843,Z2143,Z2143⟩,⟨(R Z3012 u124 124),(R (R Z6903 u82 82) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z392,Z4224,(R (R Z7550 u40 40) u88 88),Z392⟩,⟨(R u26 Z1290 26),Z5076,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2347,(R Z6223 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7035,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4488,(R Z7653 u40 40),(R u79 Z657 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5255 u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2528 113),(R Z6643 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R (R Z7242 u82 82) u94 94),(R u1 Z36 1)⟩,⟨Z964,Z4787,Z7814,Z964⟩,⟨(R u38 Z1942 38),(R Z5472 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2775,Z6821,Z2775,Z2775⟩⟩,⟨⟨(R u38 Z251 38),(R Z4056 u76 76),Z7413,(R u38 Z251 38)⟩,⟨Z1091,(R Z4959 u76 76),Z1091,Z1091⟩,⟨Z2172,Z5991,Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R Z6947 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4266,(R Z7578 u94 94),(R u65 Z441 65)⟩,⟨(R u26 Z1306 26),(R Z5124 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2366 38),(R Z6367 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,Z7056,Z3264,Z3264⟩⟩,⟨⟨Z697,(R (R Z4580 u100 100) u120 120),(R Z7689 u94 94),Z697⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5299,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2547 49),Z6718,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,Z7151,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R Z7264 u82 82),Z88⟩,⟨Z983,(R Z4835 u120 120),Z7849,Z983⟩,⟨Z2016,Z5649,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6846,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4112 u76 76) u120 120),(R Z7500 u88 88),(R Z296 u102 102)⟩,⟨Z1155,(R (R Z5017 u76 76) u100 100),Z1155,Z1155⟩,⟨(R u108 Z2218 108),(R Z6059 u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4308 u124 124),Z7604,(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6483,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3325,(R Z7093 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z4698 u120 120),(R (R Z7717 u40 40) u94 94),(R u15 Z728 15)⟩,⟨Z1736,Z5326,Z1736,Z1736⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,(R Z7176 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z146,Z3881,(R Z7289 u82 82),Z146⟩,⟨(R Z1021 u88 88),(R (R Z4901 u120 120) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2107,(R Z5775 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6871,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4164,(R Z7522 u88 88),(R u79 Z343 79)⟩,⟨Z1198,(R (R Z5056 u76 76) u124 124),Z1198,Z1198⟩,⟨Z2302,Z6139,Z2302,Z2302⟩,⟨Z3201,(R Z7002 u40 40),Z3201,Z3201⟩⟩,⟨⟨Z586,Z4368,(R Z7633 u94 94),Z586⟩,⟨(R u26 Z1410 26),Z5202,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u108 Z2491 108),Z6567,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3437,(R Z7111 u40 40),Z3437,Z3437⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4734 u76 76),Z7746,(R (R u79 Z757 79) u95 95)⟩,⟨Z1789,(R (R Z5379 u100 100) u120 120),Z1789,Z1789⟩,⟨Z2666,(R (R Z6757 u40 40) u82 82),Z2666,Z2666⟩,⟨Z3665,(R (R Z7202 u82 82) u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7225 u82 82),(R u65 Z23 65)⟩,⟨(R u26 Z875 26),(R Z4766 u124 124),Z7791,(R u26 Z875 26)⟩,⟨(R Z1918 u102 102),(R Z5433 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6805 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4012 u100 100),Z7374,(R u1 Z212 1)⟩,⟨Z1079,(R (R Z4942 u76 76) u100 100),Z1079,Z1079⟩,⟨Z2153,(R Z5864 u124 124),Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R Z6909 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z401,Z4238,(R Z7561 u88 88),Z401⟩,⟨(R u26 Z1294 26),Z5084,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2351,Z6259,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z7040 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4502 u120 120),Z7663,Z669⟩,⟨(R u26 Z1507 26),(R Z5272 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),Z6663,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7134,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R (R Z7247 u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z970,Z4795,(R Z7820 u40 40),Z970⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨(R Z2801 u120 120),Z6826,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4064 u76 76),(R Z7442 u94 94),(R u38 Z263 38)⟩,⟨Z1095,(R (R Z4964 u76 76) u124 124),Z1095,Z1095⟩,⟨(R u108 Z2176 108),Z6007,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3093,(R (R Z6952 u40 40) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),Z4292,(R Z7586 u94 94),(R u65 Z450 65)⟩,⟨(R u26 Z1312 26),Z5134,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2375,(R Z6387 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3269 63),(R Z7075 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4636,(R Z7694 u94 94),Z708⟩,⟨Z1659,Z5306,Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6724 u40 40),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R Z7157 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R Z7269 u82 82),(R u1 Z104 1)⟩,⟨Z987,Z4845,Z987,Z987⟩,⟨Z2028,(R (R Z5670 u100 100) u124 124),Z2028,Z2028⟩,⟨Z2866,Z6853,Z2866,Z2866⟩⟩,⟨⟨Z300,(R Z4120 u76 76),(R Z7504 u88 88),Z300⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5033 u76 76) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2225 108),(R Z6073 u40 40),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),(R Z6982 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4320,Z7611,Z512⟩,⟨(R Z1390 u95 95),(R Z5187 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6507 u40 40) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7098,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R Z4710 u120 120),(R Z7728 u94 94),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5346,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6745,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R (R Z7181 u40 40) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,Z3922,(R Z7308 u88 88),Z160⟩,⟨Z1046,(R Z4906 u76 76),Z1046,Z1046⟩,⟨Z2112,(R (R Z5783 u100 100) u120 120),Z2112,Z2112⟩,⟨(R u113 Z2953 113),Z6882,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z356,Z4176,(R Z7527 u88 88),Z356⟩,⟨Z1205,Z5061,Z1205,Z1205⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R Z590 u44 44),Z4440,(R Z7637 u94 94),(R Z590 u44 44)⟩,⟨Z1447,(R Z5206 u124 124),Z1447,Z1447⟩,⟨(R u108 Z2498 108),Z6587,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R Z4739 u76 76),(R Z7752 u40 40),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R Z5394 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2671,(R Z6762 u82 82),Z2671,Z2671⟩,⟨Z3683,(R (R Z7206 u82 82) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7234 u82 82),(R u65 Z27 65)⟩,⟨Z939,(R Z4774 u100 100),Z7795,Z939⟩,⟨Z1923,(R Z5441 u124 124),Z1923,Z1923⟩,⟨Z2753,Z6812,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z4032,Z7395,(R u65 Z226 65)⟩,⟨Z1083,(R Z4947 u76 76),Z1083,Z1083⟩,⟨(R Z2159 u44 44),(R Z5871 u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6915 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R Z4243 u120 120),(R Z7565 u88 88),Z406⟩,⟨(R u26 Z1298 26),Z5089,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2358,Z6287,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7044 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4510,(R Z7671 u40 40),Z689⟩,⟨(R u26 Z1517 26),(R Z5276 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2536 113),Z6695,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7251 u82 82),(R u1 Z44 1)⟩,⟨Z974,Z4800,(R Z7829 u40 40),Z974⟩,⟨(R Z2001 u40 40),(R Z5588 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6830 u94 94),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z276,(R Z4092 u76 76),Z7465,Z276⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4988 u76 76) u120 120),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2180,Z6025,Z2180,Z2180⟩,⟨(R Z3097 u44 44),(R Z6958 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4298,(R Z7590 u40 40),Z472⟩,⟨Z1364,(R Z5153 u100 100),Z1364,Z1364⟩,⟨Z2381,Z6412,Z2381,Z2381⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7084 u88 88) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4668 u124 124),(R Z7702 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5310 u120 120) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6730,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3579,Z7167,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3869,(R (R Z7274 u40 40) u82 82),(R u65 Z118 65)⟩,⟨Z1004,(R Z4864 u100 100),Z1004,Z1004⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5703 u124 124),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2880 u40 40),Z6861,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R (R Z7512 u88 88) u94 94),(R u15 Z318 15)⟩,⟨Z1183,(R (R Z5044 u76 76) u120 120),Z1183,Z1183⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6091,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3185,(R Z6990 u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z524 15),Z4346,Z7619,(R u15 Z524 15)⟩,⟨(R u26 Z1396 26),(R Z5191 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6531 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3394,Z7103,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R Z7732 u94 94),(R u79 Z743 79)⟩,⟨Z1770,Z5351,Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R Z6749 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R (R Z7188 u82 82) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z165,Z3978,(R Z7321 u94 94),Z165⟩,⟨Z1053,(R Z4920 u76 76),Z1053,Z1053⟩,⟨Z2130,(R (R Z5787 u100 100) u120 120),Z2130,Z2130⟩,⟨Z2961,Z6889,Z2961,Z2961⟩⟩,⟨⟨(R Z376 u40 40),(R Z4184 u124 124),(R (R Z7532 u40 40) u88 88),(R Z376 u40 40)⟩,⟨(R u26 Z1238 26),Z5067,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2338,(R Z6187 u82 82),Z2338,Z2338⟩,⟨Z3220,(R Z7018 u40 40),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R Z7642 u94 94),(R u15 Z622 15)⟩,⟨Z1470,Z5218,Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z6603 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7120 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),(R Z4746 u76 76),Z7763,(R u79 Z786 79)⟩,⟨Z1817,(R Z5401 u124 124),Z1817,Z1817⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6768 u94 94),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3699,(R (R Z7212 u82 82) u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R Z7217 u82 82),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4751,Z7768,(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5410 u124 124),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),(R Z6794 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3988,(R Z7350 u94 94),(R Z190 u100 100)⟩,⟨Z1071,(R (R Z4927 u76 76) u100 100),Z1071,Z1071⟩,⟨Z2136,(R Z5832 u120 120),Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z6900,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z383,Z4202,(R Z7545 u88 88),Z383⟩,⟨(R Z1286 u90 90),Z5072,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,(R (R Z6207 u40 40) u82 82),Z2343,Z2343⟩,⟨(R Z3228 u94 94),Z7031,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,Z7648,(R u79 Z647 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5245 u124 124),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2525 113),Z6627,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7126 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7239 u82 82) u94 94),(R u65 Z32 65)⟩,⟨Z950,Z4783,Z7807,Z950⟩,⟨(R u38 Z1933 38),(R Z5469 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2769 38),(R Z6818 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4044 u124 124),(R Z7409 u88 88),(R u65 Z238 65)⟩,⟨Z1088,(R Z4953 u76 76),Z1088,Z1088⟩,⟨Z2167,Z5967,Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R Z6932 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4254,Z7575,(R u65 Z434 65)⟩,⟨(R u26 Z1303 26),Z5101,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2363 38),Z6347,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),(R Z7050 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4568 u100 100),Z7686,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5295 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6713,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,Z7148,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R (R Z7258 u40 40) u82 82),(R u65 Z66 65)⟩,⟨Z980,Z4812,Z7839,Z980⟩,⟨Z2009,(R Z5616 u100 100),Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6839,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,(R (R Z4109 u76 76) u120 120),(R (R Z7490 u88 88) u94 94),Z290⟩,⟨Z1130,(R (R Z4999 u76 76) u120 120),Z1130,Z1130⟩,⟨(R Z2212 u44 44),Z6043,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3149,Z6970,Z3149,Z3149⟩⟩,⟨⟨Z503,(R Z4303 u120 120),Z7597,Z503⟩,⟨Z1371,Z5174,Z1371,Z1371⟩,⟨Z2393,Z6463,Z2393,Z2393⟩,⟨Z3321,(R Z7089 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z723 u94 94),(R Z4688 u124 124),(R Z7711 u94 94),(R Z723 u94 94)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6735,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3596,Z7172,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7282 u82 82),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4898 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2083,(R Z5769 u100 100),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6867 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4144,(R (R Z7519 u88 88) u94 94),(R u79 Z335 79)⟩,⟨Z1192,(R Z5053 u76 76),Z1192,Z1192⟩,⟨Z2295,Z6119,Z2295,Z2295⟩,⟨Z3198,Z6998,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),(R Z4362 u124 124),Z7629,(R u79 Z556 79)⟩,⟨Z1404,(R Z5198 u100 100),Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6555,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3433,Z7108,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R Z4730 u124 124),(R Z7741 u40 40),(R u79 Z750 79)⟩,⟨Z1786,(R Z5375 u100 100),Z1786,Z1786⟩,⟨Z2661,(R Z6754 u82 82),Z2661,Z2661⟩,⟨Z3658,(R Z7199 u82 82),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7221 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4758 u100 100),(R Z7780 u40 40),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z5415 u120 120) u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2732 113),(R Z6802 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z4000,(R Z7363 u40 40),Z194⟩,⟨Z1076,(R Z4936 u76 76),Z1076,Z1076⟩,⟨Z2144,Z5849,Z2144,Z2144⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6905 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z394,Z4228,(R (R Z7551 u40 40) u88 88),Z394⟩,⟨(R u26 Z1291 26),(R Z5078 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2348,(R Z6227 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7036,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4492,Z7657,(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R Z5256 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6647 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R Z7130 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7244 u82 82) u94 94),(R u1 Z37 1)⟩,⟨Z966,(R Z4789 u100 100),Z7815,Z966⟩,⟨(R u38 Z1943 38),Z5499,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2788,(R Z6822 u40 40),Z2788,Z2788⟩⟩,⟨⟨(R u38 Z257 38),(R Z4058 u76 76),Z7422,(R u38 Z257 38)⟩,⟨Z1092,(R Z4961 u76 76),Z1092,Z1092⟩,⟨(R u108 Z2173 108),Z5995,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3063 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4268,(R (R Z7581 u40 40) u94 94),(R u65 Z446 65)⟩,⟨(R u26 Z1307 26),(R Z5125 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2367,(R Z6371 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7057 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,(R (R Z4584 u100 100) u124 124),(R (R Z7690 u40 40) u94 94),Z702⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5300 u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z6719,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R Z7154 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R (R Z7265 u40 40) u82 82),(R u1 Z89 1)⟩,⟨Z984,(R Z4836 u124 124),Z7850,Z984⟩,⟨Z2024,(R (R Z5650 u120 120) u124 124),Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6847,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4114 u76 76) u124 124),(R (R Z7501 u88 88) u94 94),(R Z297 u102 102)⟩,⟨Z1167,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1167,Z1167⟩,⟨(R u108 Z2219 108),Z6063,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),(R Z6975 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4310,Z7606,(R (R Z509 u76 76) u90 90)⟩,⟨Z1382,(R Z5180 u120 120),Z1382,Z1382⟩,⟨(R Z2400 u102 102),(R Z6495 u94 94),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3328,(R Z7094 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),(R Z4700 u120 120),(R Z7721 u94 94),(R u15 Z730 15)⟩,⟨Z1758,(R Z5342 u100 100),Z1758,Z1758⟩,⟨(R u113 Z2622 113),Z6739,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,(R (R Z7177 u82 82) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z156,Z3883,(R Z7290 u82 82),Z156⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4902 u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2108,(R Z5779 u100 100),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6878,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4168,(R Z7523 u88 88),(R u79 Z344 79)⟩,⟨Z1201,Z5057,Z1201,Z1201⟩,⟨Z2312,(R Z6143 u40 40),Z2312,Z2312⟩,⟨Z3203,Z7007,Z3203,Z3203⟩⟩,⟨⟨(R Z587 u44 44),Z4422,(R Z7634 u94 94),(R Z587 u44 44)⟩,⟨Z1414,Z5203,Z1414,Z1414⟩,⟨(R u108 Z2493 108),Z6571,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3439,Z7112,Z3439,Z3439⟩⟩,⟨⟨Z758,(R Z4735 u76 76),Z7747,Z758⟩,⟨Z1791,(R (R Z5380 u100 100) u124 124),Z1791,Z1791⟩,⟨Z2667,(R Z6758 u82 82),Z2667,Z2667⟩,⟨Z3670,(R (R Z7203 u82 82) u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7226 u82 82),(R u65 Z24 65)⟩,⟨Z887,Z4768,Z7792,Z887⟩,⟨(R Z1919 u102 102),Z5438,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6807 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,Z7376,(R u1 Z213 1)⟩,⟨Z1080,(R Z4944 u76 76),Z1080,Z1080⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6910 u40 40) u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4240,(R Z7562 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1295 26),(R Z5085 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2352,(R Z6267 u40 40),Z2352,Z2352⟩,⟨(R u63 Z3244 63),(R Z7041 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4504 u120 120),Z7666,Z671⟩,⟨Z1508,(R Z5273 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2533 113),Z6667,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,Z7135,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7248 u82 82),(R u1 Z41 1)⟩,⟨Z971,(R Z4796 u120 120),(R Z7821 u40 40),Z971⟩,⟨Z1989,(R (R Z5506 u120 120) u124 124),Z1989,Z1989⟩,⟨(R (R Z2802 u102 102) u120 120),Z6827,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4072 u76 76),(R Z7443 u94 94),(R u38 Z267 38)⟩,⟨Z1096,(R Z4965 u76 76),Z1096,Z1096⟩,⟨(R u108 Z2177 108),Z6015,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3094 u44 44),(R Z6955 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4294,(R Z7587 u94 94),(R u65 Z452 65)⟩,⟨Z1341,(R Z5135 u120 120),Z1341,Z1341⟩,⟨Z2377,(R Z6391 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3270 63),Z7081,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,(R Z4640 u120 120),(R Z7695 u94 94),Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5307 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z6727,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3574,Z7159,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7270 u82 82),(R u65 Z115 65)⟩,⟨Z988,(R Z4846 u120 120),Z988,Z988⟩,⟨Z2029,Z5698,Z2029,Z2029⟩,⟨Z2872,Z6854,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),Z4124,(R (R Z7505 u40 40) u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5034 u76 76) u124 124),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2241,(R Z6075 u40 40),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6984 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4322,(R Z7612 u40 40),(R u15 Z517 15)⟩,⟨(R Z1392 u95 95),(R Z5188 u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6519 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z7099,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),(R Z4712 u120 120),(R Z7729 u94 94),(R u15 Z739 15)⟩,⟨(R Z1762 u100 100),Z5348,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7185 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z161,Z3950,(R (R Z7309 u88 88) u94 94),Z161⟩,⟨Z1048,(R (R Z4911 u76 76) u100 100),Z1048,Z1048⟩,⟨Z2113,(R (R Z5784 u100 100) u124 124),Z2113,Z2113⟩,⟨(R u113 Z2955 113),Z6883,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,(R Z4178 u120 120),(R Z7528 u88 88),Z359⟩,⟨(R Z1208 u32 32),(R Z5063 u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2326,Z6163,Z2326,Z2326⟩,⟨Z3214,Z7014,Z3214,Z3214⟩⟩,⟨⟨(R Z591 u44 44),Z4444,(R Z7639 u94 94),(R Z591 u44 44)⟩,⟨Z1452,Z5207,Z1452,Z1452⟩,⟨Z2504,Z6591,Z2504,Z2504⟩,⟨Z3454,Z7117,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4741 u76 76) u100 100),(R Z7753 u40 40),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R Z5395 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),(R Z6763 u82 82),(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,⟨Z3684,(R (R Z7207 u82 82) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7235 u82 82),(R u65 Z28 65)⟩,⟨Z940,Z4778,(R Z7799 u40 40),Z940⟩,⟨(R u38 Z1929 38),Z5442,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),Z6814,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z227 65),Z4036,Z7396,(R u65 Z227 65)⟩,⟨Z1084,(R Z4948 u76 76),Z1084,Z1084⟩,⟨(R u108 Z2163 108),(R (R Z5872 u120 120) u124 124),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3024 63),(R Z6916 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4244 u120 120),(R Z7566 u88 88),(R u1 Z411 1)⟩,⟨(R u26 Z1299 26),(R Z5092 u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2359 38),Z6291,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R Z7045 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,Z4512,(R Z7672 u40 40),Z690⟩,⟨(R u26 Z1518 26),Z5285,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2537 113),Z6699,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,Z7142,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7253 u82 82),(R u1 Z45 1)⟩,⟨Z975,(R Z4803 u100 100),(R Z7830 u40 40),Z975⟩,⟨(R Z2002 u40 40),(R Z5595 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R (R Z6832 u40 40) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z281,(R Z4098 u76 76),(R Z7471 u40 40),Z281⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4989 u76 76) u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2181,Z6027,Z2181,Z2181⟩,⟨Z3124,(R Z6960 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z473 26),Z4299,Z7591,(R u26 Z473 26)⟩,⟨Z1366,(R (R Z5154 u100 100) u120 120),Z1366,Z1366⟩,⟨Z2384,(R Z6423 u40 40),Z2384,Z2384⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7085 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z719,Z4672,(R Z7704 u94 94),Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6731 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,Z7168,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R (R Z7275 u40 40) u82 82),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4865 u100 100) u120 120),Z1005,Z1005⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5705 u120 120) u124 124),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2881,Z6862,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R (R Z7513 u88 88) u94 94),(R u15 Z320 15)⟩,⟨Z1185,(R Z5047 u76 76),Z1185,Z1185⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6095,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3192,(R Z6991 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z531 15),Z4348,Z7620,(R u15 Z531 15)⟩,⟨(R u26 Z1397 26),(R Z5192 u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6535,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,Z7104,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4722 u120 120) u124 124),Z7733,(R u79 Z744 79)⟩,⟨Z1771,Z5359,Z1771,Z1771⟩,⟨Z2645,(R (R Z6750 u82 82) u88 88),Z2645,Z2645⟩,⟨Z3649,(R Z7190 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z173,Z3980,Z7322,Z173⟩,⟨Z1057,(R Z4921 u76 76),Z1057,Z1057⟩,⟨Z2131,(R (R Z5788 u100 100) u124 124),Z2131,Z2131⟩,⟨Z2965,(R Z6890 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z377 u40 40),Z4188,(R Z7538 u88 88),(R Z377 u40 40)⟩,⟨Z1274,Z5068,Z1274,Z1274⟩,⟨Z2339,(R (R Z6191 u82 82) u94 94),Z2339,Z2339⟩,⟨Z3224,(R Z7019 u40 40),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),Z4456,Z7643,(R u15 Z634 15)⟩,⟨Z1471,(R Z5219 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R Z7121 u40 40) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4747 u76 76),Z7764,(R u96 (R u79 Z787 79) 96)⟩,⟨Z1821,Z5404,Z1821,Z1821⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),Z6776,(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨Z3701,(R (R Z7213 u82 82) u88 88),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7218 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4752,Z7773,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5412 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2717 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3990,(R Z7351 u94 94),(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,(R Z4933 u76 76),Z1072,Z1072⟩,⟨Z2141,(R (R Z5835 u120 120) u124 124),Z2141,Z2141⟩,⟨Z2997,(R Z6901 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z386,Z4204,(R (R Z7548 u40 40) u88 88),Z386⟩,⟨Z1287,Z5073,Z1287,Z1287⟩,⟨Z2344,(R Z6211 u82 82),Z2344,Z2344⟩,⟨(R Z3229 u94 94),Z7032,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4468,Z7649,(R u79 Z648 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5248 u100 100),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2526 113),(R Z6631 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7127 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7240 u82 82) u94 94),(R u65 Z34 65)⟩,⟨Z960,Z4784,Z7812,Z960⟩,⟨(R u38 Z1934 38),(R (R Z5470 u100 100) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2770 38),Z6819,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R Z7410 u88 88),(R u65 Z239 65)⟩,⟨Z1089,(R Z4954 u76 76),Z1089,Z1089⟩,⟨Z2169,Z5983,Z2169,Z2169⟩,⟨(R u127 Z3057 127),(R Z6935 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4262,Z7576,(R u65 Z437 65)⟩,⟨(R u26 Z1304 26),(R Z5117 u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2364,(R (R Z6359 u88 88) u94 94),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7051 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4572 u100 100),Z7687,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5296 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6714 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,Z7149,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R Z7262 u82 82),(R u65 Z68 65)⟩,⟨Z981,(R Z4828 u100 100),Z7841,Z981⟩,⟨Z2010,Z5643,Z2010,Z2010⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z294,(R (R Z4110 u76 76) u120 120),(R Z7491 u88 88),Z294⟩,⟨Z1153,(R (R Z5000 u76 76) u124 124),Z1153,Z1153⟩,⟨(R Z2214 u44 44),(R Z6047 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6971 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4304 u120 120),Z7599,(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R Z5175 u120 120),Z1375,Z1375⟩,⟨(R Z2395 u102 102),(R Z6467 u40 40),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3323,(R Z7091 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R (R Z7715 u40 40) u94 94),(R u15 Z726 15)⟩,⟨(R u38 Z1723 38),(R Z5324 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2598 49),Z6736,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R Z7173 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3879,(R Z7287 u82 82),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4899 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2104,(R Z5770 u100 100),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6868 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4152 u100 100),(R (R Z7520 u88 88) u94 94),(R u79 Z340 79)⟩,⟨Z1194,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1194,Z1194⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3199,Z6999,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z4364 u124 124),Z7631,(R u79 Z557 79)⟩,⟨(R u26 Z1408 26),Z5200,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2478 u40 40),Z6559,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3434,Z7109,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R Z4732 u124 124),Z7744,(R u79 Z751 79)⟩,⟨Z1787,(R Z5377 u100 100),Z1787,Z1787⟩,⟨Z2664,(R Z6755 u82 82),Z2664,Z2664⟩,⟨Z3661,(R Z7200 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z7223 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4764,(R Z7781 u40 40),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5416 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z6803 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4002,Z7369,(R u1 Z200 1)⟩,⟨Z1077,(R Z4937 u76 76),Z1077,Z1077⟩,⟨Z2145,Z5853,Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6906 u82 82) u94 94),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z397,Z4232,(R Z7555 u88 88),Z397⟩,⟨(R u26 Z1292 26),Z5081,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2349,(R Z6231 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z7038 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,Z7659,(R u79 Z659 79)⟩,⟨(R u26 Z1505 26),(R Z5269 u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2530 113),(R Z6651 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7131,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R (R Z7245 u82 82) u94 94),(R u1 Z38 1)⟩,⟨Z967,Z4793,Z7816,Z967⟩,⟨(R u38 Z1944 38),(R Z5503 u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2797,Z6823,Z2797,Z2797⟩⟩,⟨⟨Z261,(R Z4060 u76 76),(R Z7423 u94 94),Z261⟩,⟨Z1093,(R Z4962 u76 76),Z1093,Z1093⟩,⟨(R u108 Z2174 108),Z5999,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,(R Z6949 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R Z7584 u94 94),(R u65 Z447 65)⟩,⟨(R u26 Z1308 26),Z5126,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2368 38),(R (R Z6375 u40 40) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,(R Z4588 u100 100),(R Z7691 u94 94),Z704⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5302,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2549 49),(R Z6720 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3550,(R Z7155 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R Z7266 u82 82),(R u1 Z91 1)⟩,⟨Z985,Z4837,Z7851,Z985⟩,⟨Z2025,(R Z5668 u100 100),Z2025,Z2025⟩,⟨(R Z2855 u120 120),Z6848,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4116 u76 76) u124 124),(R Z7502 u88 88),(R Z298 u102 102)⟩,⟨Z1168,(R (R (R Z5019 u76 76) u100 100) u124 124),Z1168,Z1168⟩,⟨(R u108 Z2223 108),Z6067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z6978,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4312,Z7608,(R Z510 u90 90)⟩,⟨(R Z1388 u95 95),Z5183,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6499 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z7096 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z4704 u124 124),(R Z7722 u94 94),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5344,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6740,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7178 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7291 u82 82),Z158⟩,⟨Z1023,(R Z4904 u76 76),Z1023,Z1023⟩,⟨Z2109,(R (R Z5780 u100 100) u120 120),Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z6879,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4172,(R (R Z7524 u40 40) u88 88),(R u79 Z346 79)⟩,⟨(R Z1203 u32 32),Z5058,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2313,Z6147,Z2313,Z2313⟩,⟨Z3208,(R Z7009 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u44 44),Z4424,(R Z7635 u94 94),(R Z588 u44 44)⟩,⟨(R u96 Z1425 96),Z5204,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2495,(R Z6575 u40 40),Z2495,Z2495⟩,⟨Z3445,Z7114,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z759 15),(R Z4736 u76 76),(R Z7750 u40 40),(R u15 Z759 15)⟩,⟨Z1808,(R Z5381 u100 100),Z1808,Z1808⟩,⟨Z2669,(R Z6760 u82 82),Z2669,Z2669⟩,⟨Z3672,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R (R Z7227 u82 82) u94 94),(R u65 Z25 65)⟩,⟨Z917,Z4769,Z7793,Z917⟩,⟨(R Z1920 u102 102),Z5439,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),Z6808,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4024,(R Z7380 u40 40),(R u65 Z221 65)⟩,⟨Z1081,(R Z4945 u76 76),Z1081,Z1081⟩,⟨Z2155,(R (R Z5869 u120 120) u124 124),Z2155,Z2155⟩,⟨Z3018,(R Z6911 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z404 u88 88),(R Z4241 u120 120),(R Z7563 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1296 26),(R Z5086 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2356 38),Z6279,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R Z4506 u124 124),(R Z7669 u40 40),Z676⟩,⟨Z1509,(R (R Z5274 u100 100) u120 120),Z1509,Z1509⟩,⟨(R u113 Z2534 113),Z6671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,Z7136,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7249 u82 82),(R u1 Z42 1)⟩,⟨Z972,(R Z4797 u124 124),(R Z7822 u40 40),Z972⟩,⟨Z1990,(R Z5507 u120 120),Z1990,Z1990⟩,⟨(R (R Z2803 u102 102) u120 120),Z6828,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z268,(R Z4076 u76 76),(R Z7446 u40 40),Z268⟩,⟨Z1112,(R (R Z4981 u76 76) u100 100),Z1112,Z1112⟩,⟨(R u108 Z2178 108),Z6019,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3095 u44 44),(R Z6956 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,Z4296,Z7588,Z459⟩,⟨Z1362,(R Z5136 u124 124),Z1362,Z1362⟩,⟨Z2378,(R Z6399 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z7082 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,Z4648,(R Z7696 u94 94),Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5308 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z6728,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,Z7161,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7271 u82 82),(R u65 Z116 65)⟩,⟨Z989,(R Z4861 u100 100),Z989,Z989⟩,⟨Z2065,(R Z5700 u124 124),Z2065,Z2065⟩,⟨Z2874,Z6855,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z309 15),Z4126,(R Z7509 u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5038 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2269 108),Z6079,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),(R (R Z6985 u40 40) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4332 u100 100),(R Z7614 u40 40),(R u15 Z518 15)⟩,⟨(R Z1393 u95 95),Z5189,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6523 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R Z7100 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R Z4716 u124 124),(R Z7730 u94 94),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z5349 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,(R Z7186 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z162,(R Z3966 u124 124),(R (R Z7313 u40 40) u88 88),Z162⟩,⟨Z1051,(R (R Z4918 u76 76) u120 120),Z1051,Z1051⟩,⟨Z2122,(R Z5785 u100 100),Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6884 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,(R Z4180 u120 120),(R Z7529 u88 88),Z365⟩,⟨Z1235,Z5065,Z1235,Z1235⟩,⟨Z2329,Z6167,Z2329,Z2329⟩,⟨Z3215,Z7015,Z3215,Z3215⟩⟩,⟨⟨Z618,Z4448,(R Z7640 u94 94),Z618⟩,⟨Z1468,Z5210,Z1468,Z1468⟩,⟨(R u49 Z2509 49),Z6595,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7118 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z765 15),(R Z4743 u76 76),Z7755,(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z5399,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2695 u120 120) u124 124),(R Z6765 u88 88),(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3686,(R (R (R Z7208 u40 40) u82 82) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7236 u82 82),(R u65 Z29 65)⟩,⟨Z941,Z4780,(R Z7800 u40 40),Z941⟩,⟨(R u38 Z1930 38),Z5450,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z6815,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4038 u120 120),Z7397,(R u65 Z232 65)⟩,⟨Z1085,(R (R Z4949 u76 76) u120 120),Z1085,Z1085⟩,⟨(R u108 Z2164 108),Z5955,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3025 63),(R Z6925 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4248 u124 124),(R Z7567 u94 94),(R u1 Z414 1)⟩,⟨(R u26 Z1300 26),Z5098,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2360,Z6311,Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R (R Z7046 u40 40) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R Z4560 u100 100),Z7677,Z691⟩,⟨(R u26 Z1519 26),(R Z5289 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2538 113),Z6703,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7254 u82 82),(R u65 Z62 65)⟩,⟨Z976,Z4809,(R Z7831 u40 40),Z976⟩,⟨Z2004,(R Z5613 u100 100),Z2004,Z2004⟩,⟨(R u63 Z2814 63),(R Z6836 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,(R Z4100 u76 76),(R Z7472 u40 40),Z284⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4990 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2182,Z6031,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R Z6964 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4300,Z7593,(R u26 Z475 26)⟩,⟨Z1367,(R (R Z5155 u100 100) u124 124),Z1367,Z1367⟩,⟨Z2386,Z6435,Z2386,Z2386⟩,⟨Z3317,(R Z7086 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),Z4676,(R Z7708 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6732,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,Z7169,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7276 u40 40) u82 82),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4866 u100 100) u124 124),Z1006,Z1006⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5761 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2883 u40 40),(R Z6863 u40 40),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z4138,(R (R Z7514 u88 88) u94 94),(R u79 Z328 79)⟩,⟨Z1186,(R (R Z5049 u76 76) u124 124),Z1186,Z1186⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6099,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3194,Z6993,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4354,Z7622,(R u79 Z550 79)⟩,⟨(R u26 Z1398 26),Z5193,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2454,Z6539,Z2454,Z2454⟩,⟨Z3397,Z7105,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4724 u120 120) u124 124),(R Z7734 u40 40),(R u79 Z746 79)⟩,⟨Z1772,(R Z5360 u120 120),Z1772,Z1772⟩,⟨Z2647,(R Z6751 u82 82),Z2647,Z2647⟩,⟨Z3651,(R (R Z7191 u82 82) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z179,Z3982,Z7330,Z179⟩,⟨Z1058,(R Z4922 u76 76),Z1058,Z1058⟩,⟨Z2133,Z5819,Z2133,Z2133⟩,⟨Z2977,(R Z6894 u40 40),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u40 40),Z4190,(R (R Z7539 u40 40) u88 88),(R Z378 u40 40)⟩,⟨(R Z1282 u90 90),Z5069,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2340,(R Z6195 u82 82),Z2340,Z2340⟩,⟨(R Z3225 u94 94),(R Z7020 u40 40),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z643,(R Z4458 u120 120),Z7644,Z643⟩,⟨Z1490,(R Z5220 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6615,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,(R Z7122 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4748 u76 76) u120 120),Z7765,(R u79 Z788 79)⟩,⟨Z1822,(R Z5405 u120 120),Z1822,Z1822⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z6786 u40 40),(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,⟨Z3703,(R (R Z7214 u82 82) u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34084 ok34084)
