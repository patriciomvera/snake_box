import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 1319057) (lf 100061195714604) (lf 1319057) (lf 1319057)) (node (lf 44535388921869) (lf 1004413780866187334) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727329169461) (lf 7748515307749944885286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1122439) (lf 864791194952532022) (lf 1122439) (lf 1122439)) (node (lf 12886327440) (lf 112162400469046) (lf 12886327440) (lf 12886327440)) (node (lf 51132995625029) (lf 8560117987306438590472) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056863) (lf 1098986069003436100) (lf 1056863) (lf 1056863))) (node (node (lf 9731956873) (lf 819734300642836496) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558569) (lf 16912449622) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 6107389979) (lf 102258474057768) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 81371108990996) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 127554758180906) (lf 7181262891) (lf 7181262891)) (lf 3260743))) (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 688172) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 990907373118521426) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986667575) (lf 9002956957358282653738) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 1135014320964337722) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 113262583201856) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 666609717912698892) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 1044956066809086032) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 1004384089891045384) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 9002812830075578630164) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 98961684070440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369609413) (lf 13288333382) (lf 15369609413) (lf 15369609413)) (node (lf 110016824881924623630434348) (lf 12348686392) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162451))) (node (node (node (lf 10000343173) (lf 100066497314856) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 918829987132964910) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644899552838074382) (lf 8559919828922833928200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615675) (lf 9002893914660080746552) (lf 8389615675) (lf 8389615675))) (node (node (lf 112709673787525) (lf 13826023502) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622771) (lf 13690912844) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 8560036924712169029644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 12147990677) (lf 9664380944) (lf 12147990677) (lf 12147990677)) (node (lf 12550840477) (lf 74774039224328) (lf 12550840477) (lf 12550840477)) (node (lf 15638241477) (lf 945837291111841812) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 14832345229) (lf 12482723880) (lf 14832345229) (lf 14832345229)) (node (lf 1630345) (lf 15570108511) (lf 1630345) (lf 1630345)) (node (lf 8855513644349823500462) (lf 120959567364166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381))) (node (node (node (lf 11208351879) (lf 1335340) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 113261777895476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271052884099088) (lf 108860778528776) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 14020102025499227619436) (lf 1098979471933669432) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892722831) (lf 1135026965952036954) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 119860592590926) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788972978204) (lf 909804095912099852) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3457291)) (node (node (lf 10805747849) (lf 98966515908636) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 12819005460) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 1269911) (lf 16107044904) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 1004411580903374904) (lf 120410416455883) (lf 120410416455883)) (node (lf 7718199347) (lf 127557442535506) (lf 7718199347) (lf 7718199347)) (lf 3260781)))) (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 417827) (lf 918836583665713196) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 1099000917913403462) (lf 59929625469003) (lf 59929625469003)) (node (lf 112434676543674628493180980) (lf 9002902911963730853926) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 100063611879478) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 9002893888271801679880) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 1044943972449714246) (lf 974959) (lf 974959))) (node (node (lf 720655664502898824) (lf 79172890591248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 115458653700116) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 14698127515) (lf 5637505064) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 14966636582) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 107764085456946) (lf 16846250155) (lf 16846250155)) (lf 3195211))) (node (node (node (lf 1597579) (lf 819744752043212816) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 119852807929900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 122609640243282) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528440393833) (lf 8560118010396182773810) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 24740957921293) (lf 112163272949836) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 119859653066816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104575551798932480008470554) (lf 97865930522636) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445859000902036996286) (lf 8560280157574954451026) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7748434236364146507923) (lf 112159850332176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 1004403881100640264) (lf 12550824091) (lf 12550824091)) (node (lf 1925283) (lf 8117396136133673811988) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 10478164982626875768844) (lf 1135006070465789992) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 14966931530) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 134152767569976) (lf 7584211023) (lf 7584211023)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 112161125400616) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 11677646894) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998051014) (lf 7231790284410349322248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599019) (lf 909828287046959160) (lf 16980599019) (lf 16980599019))) (node (node (lf 7526974222789667537028) (lf 1335380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 131955086458956) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 7453313345080875483148) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 5838921751) (lf 981863891657768976) (lf 5838921751) (lf 5838921751)) (node (lf 16980123829) (lf 12818939916) (lf 16980123829) (lf 16980123829)) (node (lf 7047274567) (lf 8117513229723985657876) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 270351) (lf 105561169854504) (lf 270351) (lf 270351)) (node (lf 15637979273) (lf 1826924) (lf 15637979273) (lf 15637979273)) (node (lf 62129722695761) (lf 13556645962) (lf 62129722695761) (lf 62129722695761)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 878300895061114926) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 1080962874132299828) (lf 16040452267) (lf 16040452267)) (node (lf 47834460741651) (lf 120955406614536) (lf 47834460741651) (lf 47834460741651)) (node (lf 14020102025498824900700) (lf 8117477227315245695044) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892706439) (lf 1597560) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 138552290541646) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733389981) (lf 990868890010124300) (lf 121510733389981) (lf 121510733389981)) (lf 3375377)) (node (node (lf 1220745) (lf 112160655638556) (lf 1220745) (lf 1220745)) (node (lf 1564855) (lf 1004400583371014164) (lf 1564855) (lf 1564855)) (node (lf 62129454243881) (lf 120957419880486) (lf 62129454243881) (lf 62129454243881)) (lf 3506497)) (node (node (lf 1237135) (lf 138546787581992) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 891820484734795844) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662515) (lf 14764834908) (lf 16443662515) (lf 16443662515)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 12885426220) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1044946171204460618) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513980596) (lf 1044926380263669798) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 80396297311661228071944203) (lf 918841538850160698) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 92487031319406406334308386) (lf 8043645209526441345082) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045589) (lf 9003001974662858768392) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105591) (lf 990902975944425546) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 9664036880) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364200) (lf 1826879) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106994141370981130044981282) (lf 134150351650836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 14698111115) (lf 8053424168) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 12819251250) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 115460666966066) (lf 68726792478765) (lf 68726792478765)) (lf 3359055))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 16107044908) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027404) (lf 120953527591004) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528306077753) (lf 9003001997752602951730) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 80999653353768227677749252) (lf 1080976073842098252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 927853679062138956) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 111060070252556) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 1098993765584830546) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981046450943836164) (lf 927820693713305616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16845856923) (lf 909801897895477256) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 7453367392674450538516) (lf 1876069) (lf 1876069)) (lf 3506479)) (node (node (lf 121506572230797) (lf 100061329932328) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504384708614) (lf 1826896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 115461874925636) (lf 16175194343) (lf 16175194343)) (lf 3490135))) (node (node (node (lf 1543577607) (lf 13086933032) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981793255562) (lf 102266661453876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 8559955857719852957704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315707) (lf 1098979471933440056) (lf 16846315707) (lf 16846315707))) (node (node (lf 918820095555379332) (lf 138551552344148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098979476296319124) (lf 1135019264605880396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605901) (lf 828739304498331660) (lf 68725718605901) (lf 68725718605901)) (lf 3326211)) (node (node (lf 12282159251) (lf 1134986279257047056) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525556) (lf 882782499154460684) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040927463) (lf 8560280123490093989908) (lf 16040927463) (lf 16040927463)) (lf 3277113)) (node (node (lf 778267) (lf 112158239719464) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 1004413778718703654) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323209296) (lf 13556875338) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178857))) (node (node (node (lf 22541129293829) (lf 878301994975412276) (lf 22541129293829) (lf 22541129293829)) (node (lf 96218744414351) (lf 12080578612) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 6789149491433807593480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224719069) (lf 107759387934788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9346855575561) (lf 702640709391581200) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 119854821228628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510666272924) (lf 9002956940865608237068) (lf 121510666272924) (lf 121510666272924)) (lf 3490065)) (node (node (lf 1515681) (lf 10469687324) (lf 1515681) (lf 1515681)) (node (lf 1441222253865320504) (lf 1004411578487455764) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13282196222757368004648) (lf 97867943788586) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195205)) (node (node (lf 1826959) (lf 819754091852234796) (lf 1826959) (lf 1826959)) (node (lf 8043708269824413548682) (lf 122608700489796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 16375513196) (lf 16846315699) (lf 16846315699)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 981896874993221676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 122609640030288) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554908639412) (lf 9002839863767970807850) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13624254603) (lf 13087752250) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 131953878499386) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 7231790286609372577804) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 1098989367538319434) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 7600869285471334072336) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 120959097626716) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 7748380189865518874644) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 15944730714125) (lf 819754091852234792) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 14966784056) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722466349) (lf 134152364916786) (lf 62129722466349) (lf 62129722466349)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 138546787581996) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 134155384815724) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872496543863466164280) (lf 7748515317645549535288) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720907) (lf 113255335444515) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 1080976068271833164) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 127552744914956) (lf 120410684874907) (lf 120410684874907)) (lf 17249050865)) (node (node (lf 10182981059645553156100) (lf 8855364976076177129488) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227823600260169882) (lf 1004418174752014344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 882786898073387028) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 14832378013) (lf 100063611633704) (lf 14832378013) (lf 14832378013)) (node (lf 1630405) (lf 14765514844) (lf 1630405) (lf 1630405)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791)) (lf 3440987))) (node (node (node (lf 4765048839) (lf 98966985670700) (lf 4765048839) (lf 4765048839)) (node (lf 164929764409356) (lf 918833285667848244) (lf 164929764409356) (lf 164929764409356)) (node (lf 62127843418129) (lf 93467615510536) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298289549712696230074) (lf 990893080339775544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 138551552344150) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1080977167783460942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995575837) (lf 7748515293456293724172) (lf 51132995575837) (lf 51132995575837)) (lf 3227913)) (node (node (lf 1237141) (lf 918820090991181852) (lf 1237141) (lf 1237141)) (node (lf 138551351476380) (lf 990868890211549196) (lf 138551351476380) (lf 138551351476380)) (node (lf 16040911047) (lf 93469628776486) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 1319063) (lf 8053751848) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 122607492530226) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 140753663541480) (lf 15570108496) (lf 140753663541480) (lf 140753663541480)) (lf 3342697))) (node (node (node (lf 1188972292462395396) (lf 12080930868) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953444497) (lf 864791189650931766) (lf 12953444497) (lf 12953444497)) (node (lf 119860928987282) (lf 7231952413996934955016) (lf 119860928987282) (lf 119860928987282)) (node (lf 1153060609606975708) (lf 9002956971651933814852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389073414974177288) (lf 85771570872336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 1135039055815114836) (lf 1515577) (lf 1515577)) (node (lf 138553297830044) (lf 91269397528596) (lf 138553297830044) (lf 138553297830044)) (lf 3277077)) (node (node (lf 1946378259) (lf 138548935098396) (lf 1946378259) (lf 1946378259)) (node (lf 1581217) (lf 1004418175557320724) (lf 1581217) (lf 1581217)) (node (lf 1925227) (lf 111062083518506) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 4362346513) (lf 12080021548) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 1044942872669577284) (lf 1679437) (lf 1679437)) (node (lf 66528306159701) (lf 828753596270444582) (lf 66528306159701) (lf 66528306159701)) (lf 3342709))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1581217) (lf 100061329932332) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 945864779774967878) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582389332) (lf 8117450189224807006246) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731907717) (lf 927841589735833654) (lf 9731907717) (lf 9731907717)) (node (lf 16107700398) (lf 918834387595395126) (lf 16107700398) (lf 16107700398)) (node (lf 64327672045651) (lf 828737105475076104) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007735) (lf 8117513257211776352326) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 918813493921382416) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 108861583835156) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 10537361555) (lf 105557411594280) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 122605479493652) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 11409391658) (lf 16040943819) (lf 16040943819)) (lf 3293511))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 131948912214060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 1004423677276291154) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880247) (lf 9003001993354556440618) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 12885590080) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 9002677717688710758412) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 120953527566416) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 864770301345923088) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 12818907144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 7231952420594004721684) (lf 1892515) (lf 1892515)) (lf 3309867)) (node (node (lf 10478164982626875818004) (lf 98961818288168) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13758931077) (lf 14966898758) (lf 13758931077) (lf 13758931077)) (node (lf 110016824868412175078228012) (lf 120958627840056) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3227987))) (node (node (node (lf 13221568645) (lf 107214597963816) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 112161863598126) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 81372987424776) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332443) (lf 8117459206319666413624) (lf 8255332443) (lf 8255332443))) (node (node (lf 112710479126669) (lf 1080977167783411747) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 1080976068271849548) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 7231925394598193938444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 12147925125) (lf 79172890968080) (lf 12147925125) (lf 12147925125)) (node (lf 16980074677) (lf 122604674187272) (lf 16980074677) (lf 16980074677)) (node (lf 16443547845) (lf 990873288056635412) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 8117288054694580748428) (lf 918839882200645672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637995657) (lf 15571083368) (lf 15637995657) (lf 15637995657)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 13355835527) (lf 1597484) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 98961818550324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052884082704) (lf 111059801817096) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 14020102025499227619420) (lf 9002902928456405270596) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 8855419053356566134862) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121517887267174711324) (lf 8117477196528920117260) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3244301)) (node (node (lf 12416458901) (lf 100066027552796) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 9932890132) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 111061815083046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 1269903) (lf 983080) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 1004413779926663224) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 14093746258) (lf 16577896691) (lf 16577896691)) (lf 3309933)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 102260219002924) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 122609103142986) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104664576181) (lf 1044926379995037734) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2885787659) (lf 13087719478) (lf 2885787659) (lf 2885787659)) (node (lf 16107700368) (lf 12214517814) (lf 16107700368) (lf 16107700368)) (node (lf 64327135158293) (lf 1098953083654373384) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 111057922818122) (lf 974943) (lf 974943))) (node (node (lf 1204243) (lf 810727101253910544) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 16912449656) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 120956211920916) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 12550627475) (lf 5771722792) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 12819185706) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 108863597101106) (lf 15772246187) (lf 15772246187)) (lf 3244363))) (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 704556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 1098993770618060882) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528440393785) (lf 882803390747803698) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 42333143965709) (lf 981896882039767116) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 131954281152576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357961242) (lf 101164465455116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 9003002015344788996178) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 8855355968876922372112) (lf 1220629) (lf 1220629)) (node (lf 16845856947) (lf 882780300131205128) (lf 16845856947) (lf 16845856947)) (node (lf 1990851) (lf 8560117993903508357140) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 86322065875085) (lf 864791188308672552) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 655423) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 108864805060676) (lf 7584210991) (lf 7584210991)) (lf 3424597))) (node (node (node (lf 882786900221427845) (lf 112163272884264) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129204361715851) (lf 7084369478396991160372) (lf 129204361715851) (lf 129204361715851)) (node (lf 999912930287337614) (lf 7453151213295266594824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599003) (lf 990893079265935416) (lf 16980599003) (lf 16980599003))) (node (node (lf 918813498284261508) (lf 1597524) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416622741) (lf 13691191372) (lf 12416622741) (lf 12416622741)) (node (lf 51133398294605) (lf 828739302619283468) (lf 51133398294605) (lf 51133398294605)) (lf 3285391)) (node (node (lf 1237139) (lf 131951059927056) (lf 1237139) (lf 1237139)) (node (lf 16980123805) (lf 9396019212) (lf 16980123805) (lf 16980123805)) (node (lf 7047274535) (lf 8560235087493820203028) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 778273) (lf 1135012667535654952) (lf 778273) (lf 778273)) (node (lf 1908873) (lf 16376127604) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242088) (lf 115462277578826) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 12080300084) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 127552476479496) (lf 63228026216531) (lf 63228026216531)) (node (lf 139105067245789) (lf 909834884116725828) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892968591) (lf 16912769148) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418967) (lf 119852807929940) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 76973062357004) (lf 139103053766813) (lf 139103053766813)) (lf 3408145)) (node (node (lf 1515669) (lf 113260167282716) (lf 1515669) (lf 1515669)) (node (lf 1564847) (lf 882786897200971796) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 1564823) (lf 918829986595848236) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1004411581708681284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 134155183489116) (lf 16577880275) (lf 16577880275)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 105561169854508) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 111057922941002) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554908754100) (lf 7231952432688632627242) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9597722763) (lf 927848738104918074) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 105565599039546) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1044909887589253128) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105583) (lf 9003002010946742485066) (lf 2105583) (lf 2105583))) (node (node (lf 3422740499) (lf 79172890624016) (lf 3422740499) (lf 3422740499)) (node (lf 11511308769138242388008) (lf 1564767) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1892581) (lf 6789149498030877360148) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 14698373275) (lf 138546786959400) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 11946156082) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129722662957) (lf 120958225186866) (lf 62129722662957) (lf 62129722662957)) (lf 3408207))) (node (node (node (lf 872488965) (lf 918841536836894748) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 983084) (lf 57728185999369) (lf 57728185999369)) (node (lf 990904631520952460) (lf 122610311331932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13872528070710259515496) (lf 1044932977333436466) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 81000833945388945089052676) (lf 112163273244748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 113263388508236) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 9395896332) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 9003056064037875679324) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981059645553156114) (lf 927820693847523344) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 102816351084699) (lf 1004413776705437704) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 7748515297854340235284) (lf 7315726437) (lf 7315726437)) (lf 3522863)) (node (node (lf 14832345243) (lf 981884780365135912) (lf 14832345243) (lf 14832345243)) (node (lf 15503843527) (lf 14094426194) (lf 15503843527) (lf 15503843527)) (node (lf 16175194319) (lf 120959433146436) (lf 16175194319) (lf 16175194319)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 1335336) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 7527136372163099492404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 666607518889443336) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250203) (lf 8117513249515194957880) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 119859854393430) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 113255469711438) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 9002839847275296391180) (lf 51133398229021) (lf 51133398229021)) (lf 3350935)) (node (node (lf 12282159239) (lf 918820090991149084) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671697354908) (lf 1004410478438940684) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16577798375) (lf 9003001981259928535060) (lf 16577798375) (lf 16577798375)) (lf 3309881)) (node (node (lf 188431) (lf 1135019264605519912) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 882803389875388466) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132188991568) (lf 134153975529546) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 837768497676632116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 138550545711156) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 747672312182259720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249050869) (lf 1098986069003206724) (lf 17249050869) (lf 17249050869))) (node (node (lf 18143082815497) (lf 6641530507245635469328) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 16107044948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 990868891083964428) (lf 138553297944732) (lf 138553297944732)) (lf 3522833)) (node (node (lf 1515657) (lf 119857237147676) (lf 1515657) (lf 1515657)) (node (lf 11806492703664705568800) (lf 909808494965243924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145191) (lf 101166478721066) (lf 16175145191) (lf 16175145191)) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 864790088797028396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 945863680263340100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 6789167522324991524902) (lf 16309182643) (lf 16309182643)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 13690830892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59929625468997) (lf 122610311200848) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 8560172049193664806954) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1080966176089964602) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 12483231802) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426780905495) (lf 7453151215494289850380) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056431) (lf 990907372917112912) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 810727103401459728) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 12818677855) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 9002758786880050085908) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 51129237069845) (lf 837768490630152232) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940561512599404548) (lf 13154902084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 107764488110136) (lf 68726792233005) (lf 68726792233005)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 1135014318951071772) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 810743596075876398) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 76974940848136) (lf 61028331806791) (lf 61028331806791)) (node (lf 13872528070710259417144) (lf 8117450199120411656248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112709673787531) (lf 113262784593998) (lf 112709673787531) (lf 112709673787531)) (node (lf 1387139475112869908) (lf 112158239785036) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 138003407855771) (lf 9396125708) (lf 138003407855771) (lf 138003407855771)) (lf 17249050817)) (node (node (lf 10537312403) (lf 9664364560) (lf 10537312403) (lf 10537312403)) (node (lf 12953542837) (lf 990866691188293640) (lf 12953542837) (lf 12953542837)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637)) (lf 3309875)) (node (node (lf 10537312397) (lf 1135007169977434152) (lf 10537312397) (lf 10537312397)) (node (lf 15637995717) (lf 14764728412) (lf 15637995717) (lf 15637995717)) (node (lf 16040911055) (lf 111063962566726) (lf 16040911055) (lf 16040911055)) (lf 3473755))) (node (node (node (lf 9597689991) (lf 112161125400620) (lf 9597689991) (lf 9597689991)) (node (lf 164933992292364) (lf 112162266251316) (lf 164933992292364) (lf 164933992292364)) (node (lf 1513271052884099148) (lf 97865662087176) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2072701) (lf 9003002001051137835064) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 14631067738) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 1135020364117213262) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 8117450174931155845132) (lf 68725718556701) (lf 68725718556701)) (lf 3260681)) (node (node (lf 12416376969) (lf 10469343260) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1044912086343999500) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 97867675353126) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 1319055) (lf 138546787287080) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 1004418177570586674) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 884816) (lf 1990771) (lf 1990771)) (lf 3178861))) (node (node (node (lf 1188972292932182022) (lf 13087703092) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16174817455) (lf 105565330604086) (lf 16174817455) (lf 16174817455)) (node (lf 133055068520594) (lf 828737103596027912) (lf 133055068520594) (lf 133055068520594)) (node (lf 1056891) (lf 8560280149878373056580) (lf 1056891) (lf 1056891))) (node (node (lf 10035389081661512728588) (lf 702640714760290320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558581) (lf 14630469718) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 93468420816916) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 1946378251) (lf 95660598984744) (lf 1946378251) (lf 1946378251)) (node (lf 2105537) (lf 990873288258060308) (lf 2105537) (lf 2105537)) (node (lf 7315742795) (lf 11409162282) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 1319069) (lf 1135006070465789996) (lf 1319069) (lf 1319069)) (node (lf 44535388921925) (lf 107759388057668) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867093) (lf 8117396146029278461990) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 319523) (lf 12214255660) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 1004418178912763974) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676557187077582389300) (lf 9002893904764476096550) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1122437) (lf 100066497577014) (lf 1122437) (lf 1122437)) (node (lf 16107552912) (lf 100061330178102) (lf 16107552912) (lf 16107552912)) (node (lf 51132995624981) (lf 9002839845076273135624) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007727) (lf 9002956972751445442630) (lf 1007727) (lf 1007727))) (node (node (lf 10805715085) (lf 79170474672144) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 138553095848026) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 111060607123476) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 10537361547) (lf 112155286667304) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1099000914557960212) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 134151828045866) (lf 16040943787) (lf 16040943787)) (lf 3342663))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 8053751852) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 1044950569250971730) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 1044928579286925354) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 105561170018368) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 91268860657676) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1098999263142838352) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 7600977371862391160848) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 9127583752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 828743700665794580) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 10478164982626875817996) (lf 981883680853491752) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543813) (lf 13557555274) (lf 15369543813) (lf 15369543813)) (node (lf 110016824881924623227781164) (lf 127555697705016) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 102265520603176) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 113261375242286) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813078204559) (lf 6567707497755597504520) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255135803) (lf 909828285167910968) (lf 8255135803) (lf 8255135803))) (node (node (lf 112710479093893) (lf 1080977173353726030) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170901) (lf 119860458373196) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029609626) (lf 7231952416195958210572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 99516339626117) (lf 119856431841296) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980074653) (lf 1099000913752653832) (lf 16980074653) (lf 16980074653)) (node (lf 134155989721284) (lf 81371108868116) (lf 134155989721284) (lf 134155989721284)) (lf 3473717)) (node (node (lf 270363) (lf 105558753935400) (lf 270363) (lf 270363)) (node (lf 1908933) (lf 1564780) (lf 1908933) (lf 1908933)) (node (lf 62129856946257) (lf 13288439878) (lf 62129856946257) (lf 62129856946257)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 131954482479148) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 981883680853753908) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9127460872) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227553884) (lf 909834882237677636) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892706443) (lf 16107724912) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669463) (lf 131955220676686) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492372788570325020) (lf 909804097791148044) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 3293453)) (node (node (lf 1319061) (lf 105563585773596) (lf 1319061) (lf 1319061)) (node (lf 1581247) (lf 14966489108) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 11140726822) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 1564827) (lf 16912449576) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 122607895183416) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 134154512400466) (lf 16846332147) (lf 16846332147)) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 12482723884) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 1004418179181199434) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 9002956955159259398182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033271307) (lf 100066497855542) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 12214796342) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 8117513223126915891208) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138689183988937637950) (lf 8117513259410799607882) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1543675923) (lf 864770297587662864) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 1135039055815180400) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 127553281785876) (lf 942183) (lf 942183)) (lf 3440927)) (node (node (lf 14698111123) (lf 119852807585832) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 11409285162) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 111062620389426) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293515))) (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 14630469676) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 1099000918718709842) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926621122665) (lf 9002893911361545863218) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 42334217707533) (lf 13691543628) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061900174174208146) (lf 12885884992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357895706) (lf 107761535320076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 1044950569519480914) (lf 8658067577) (lf 8658067577))) (node (node (lf 46732801187861) (lf 918813496874467344) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758555) (lf 1004410478170505224) (lf 12550758555) (lf 12550758555)) (node (lf 1990819) (lf 828743702544842772) (lf 1990819) (lf 1990819)) (lf 3408175)) (node (node (lf 10537361557) (lf 918834384642424872) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 1564752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 111063828348996) (lf 7449731119) (lf 7449731119)) (lf 3408215))) (node (node (node (lf 1105927) (lf 10939433000) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 819754093865517108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 7748299118475156291592) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 1044936275599687736) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095555379338) (lf 131954482479188) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443187381) (lf 138552156323916) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605909) (lf 8117396131735627300876) (lf 68725718605909) (lf 68725718605909)) (lf 3293443)) (node (node (lf 1237127) (lf 9664659472) (lf 1237127) (lf 1237127)) (node (lf 16980025501) (lf 14966423564) (lf 16980025501) (lf 16980025501)) (node (lf 7449927719) (lf 945837292856688660) (lf 7449927719) (lf 7449927719)) (lf 3522871)) (node (node (lf 221207) (lf 112155823800360) (lf 221207) (lf 221207)) (node (lf 127556637982856) (lf 16375513183) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577312605488510992464) (lf 120959835799626) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3309923))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 9127690248) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599029) (lf 9002920942854914785348) (lf 16980599029) (lf 16980599029))) (node (node (lf 7600842263877932630150) (lf 16913031292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968320663) (lf 704596) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053652125) (lf 1098955282677628940) (lf 139103053652125) (lf 139103053652125)) (lf 3440913)) (node (node (lf 12416458889) (lf 981870486714220572) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 1004410478975811604) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 11140956198) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567)) (node (node (lf 1826967) (lf 95663149137964) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 909834883244310596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 15570141288) (lf 16577880243) (lf 16577880243)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 112155823800364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625501773) (lf 122609103372362) (lf 59929625501773) (lf 59929625501773)) (node (lf 134706416615604) (lf 8117396148228301717546) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10403029131) (lf 981891933633462330) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 12482936890) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 81373255860236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105567) (lf 1044946171472969802) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 95667175669776) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 122608700391487) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 7231871355800711905300) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 95663149137960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412128261) (lf 14966734898) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930637) (lf 127555295051826) (lf 68727060930637) (lf 68727060930637)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 981891931620196380) (lf 1409359877) (lf 1409359877)) (node (lf 1333122668064743462) (lf 16912449580) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120960037978252) (lf 1098999263142838335) (lf 120960037978252) (lf 120960037978252)) (node (lf 113643749955258445950943288) (lf 7453367412465659838520) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000834017446539126980612) (lf 1135019264605519907) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 981896874993287244) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 115458116829196) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 1098999263142969436) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981059645083369476) (lf 8043708236831480463376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109995) (lf 122604673957896) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 8117450179329202356244) (lf 7852597349) (lf 7852597349)) (lf 3162419)) (node (node (lf 88521223348365) (lf 12214255656) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 14093639762) (lf 13893165191) (lf 13893165191)) (node (lf 16175194287) (lf 127556503011396) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 1597480) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 864790090139303988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 9002677715489687502856) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250171) (lf 9002956965054864048184) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 1335382) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 981897974504915022) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (lf 3178761)) (node (node (lf 10134659209) (lf 10469310492) (lf 10134659209) (lf 10134659209)) (node (lf 138551351525532) (lf 891789698409218060) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638257863) (lf 1044916484659019796) (lf 15638257863) (lf 15638257863)) (lf 3326265)) (node (node (lf 86441664369572614215221262) (lf 13825065000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 1004411580500721714) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194345) (lf 14093533264) (lf 16175194345) (lf 16175194345)) (lf 3228009))) (node (node (node (lf 1188959098322862084) (lf 864790095440904244) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 7084387493895012302902) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 6789167505832317108232) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249050845) (lf 8117513256112264724548) (lf 17249050845) (lf 17249050845))) (node (node (lf 44531361882121) (lf 702640712344371216) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 983124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 9003001976861882023948) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178773)) (node (node (lf 828750302433935496) (lf 131951865233436) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441222253865320480) (lf 1004413777510744084) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175145189) (lf 107763548586026) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 2214830097) (lf 918833285130780716) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 1004418178778546244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 6789203551122010554406) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 112158239719468) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 14966161488) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 9002893906963499352106) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 1080971125435793466) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 112163071557696) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672326) (lf 7748299120674179547148) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056415) (lf 115455969345616) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 6789167512429386874900) (lf 1925351) (lf 1925351)) (lf 3424553)) (node (node (lf 51129505521685) (lf 864790088797028392) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953940565910645915652) (lf 13154115652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630988) (lf 108863999754296) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 10939105320) (lf 4630683653) (lf 4630683653)) (node (lf 25841543503883) (lf 98967723868206) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 6124949611188743929864) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710125199416) (lf 8560172056890246201400) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 112710479093899) (lf 981897981551394894) (lf 112710479093899) (lf 112710479093899)) (node (lf 1387172460663054386) (lf 1135019264605585484) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 138003407790235) (lf 134149814779916) (lf 138003407790235) (lf 138003407790235)) (lf 17248952513)) (node (node (lf 12147925139) (lf 79172890951696) (lf 12147925139) (lf 12147925139)) (node (lf 12953542813) (lf 1004423672310235144) (lf 12953542813) (lf 12953542813)) (node (lf 7852564549) (lf 7748542319452104507412) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 121506572181645) (lf 918836583665713192) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277897) (lf 14967079004) (lf 13356277897) (lf 13356277897)) (node (lf 16040911023) (lf 13288210502) (lf 16040911023) (lf 16040911023)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 112163272884268) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9298077846437966217268) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525584) (lf 101164197019656) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727329366109) (lf 1044936275868319800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956871) (lf 14631329882) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 13825130574) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 882782500026875916) (lf 68725718491165) (lf 68725718491165)) (lf 3293449)) (node (node (lf 1237129) (lf 85769960390684) (lf 1237129) (lf 1237129)) (node (lf 532543) (lf 76973062479884) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 1564833) (lf 704552) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 1099000916571226162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 16375513168) (lf 7852679251) (lf 7852679251)) (lf 3195245))) (node (node (node (lf 1188972292932182020) (lf 1135014320561684532) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16174669969) (lf 864791192066850870) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970752647314) (lf 7748461248061741924360) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056887) (lf 990899677409542212) (lf 1056887) (lf 1056887))) (node (node (lf 10035389081661512712200) (lf 79167790317584) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813353) (lf 16107044950) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 97866467393556) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 3959660571) (lf 98959536521256) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 1004423673115541524) (lf 17248559289) (lf 17248559289)) (node (lf 7315742763) (lf 115460130095146) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 10805813393) (lf 864791188308672556) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 122608700719172) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727597867061) (lf 828753598149492774) (lf 68727597867061) (lf 68727597867061)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 352291) (lf 100063611633708) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 1044943972181205062) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434528969722038816768052) (lf 891803991053746214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187977) (lf 981884785264377910) (lf 1187977) (lf 1187977)) (node (lf 131954281660560) (lf 12214501430) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 7748515291257270468616) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007711) (lf 9003002008747719229510) (lf 1007711) (lf 1007711))) (node (node (lf 10805715081) (lf 9664004112) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 16107110512) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 9932767252) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 12550643867) (lf 113254932512808) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 12819152934) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 101167015591986) (lf 16846250187) (lf 16846250187)) (lf 3162443))) (node (node (node (lf 1335435) (lf 810737552788455440) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 138546787287084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 115455969452114) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805928259766) (lf 7231952437086679138354) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1155085) (lf 105564055994432) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 12885606464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 134148204101712) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 918813494458548240) (lf 14161436819) (lf 14161436819)) (node (lf 12550824107) (lf 14966390792) (lf 12550824107) (lf 12550824107)) (node (lf 1925315) (lf 7748461254658811691028) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 10478164980977407000588) (lf 12080021544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878448541828) (lf 13556768842) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 12348915768) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 13221601413) (lf 105564055535656) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1135002771931168814) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 6789068426640514777096) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599027) (lf 8117477220718175928376) (lf 16980599027) (lf 16980599027))) (node (node (lf 702640716170477700) (lf 1135020368882270286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 8855419052257054507084) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956382669815962) (lf 7305739392490930634764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 810733704834072708) (lf 8855419019271705673744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953493661) (lf 666609717040283660) (lf 12953493661) (lf 12953493661)) (node (lf 1892455) (lf 1098959680724140052) (lf 1892455) (lf 1892455)) (lf 3506485)) (node (node (lf 270359) (lf 12885426216) (lf 270359) (lf 270359)) (node (lf 1613961) (lf 884831) (lf 1613961) (lf 1613961)) (node (lf 62129856913489) (lf 134153707094086) (lf 62129856913489) (lf 62129856913489)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 138551552344108) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 12080283700) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 115457848393736) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020088513050675347548) (lf 7748542345840383574084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745222791) (lf 1335416) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 13825409102) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 9002920912068589207564) (lf 139103053766861) (lf 139103053766861)) (lf 3326221)) (node (node (lf 12416360585) (lf 918820091528314908) (lf 12416360585) (lf 12416360585)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 115459861659686) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 1826971) (lf 131949449314344) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 1004418177973239864) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 127558113624156) (lf 16443662547) (lf 16443662547)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 918839882200645676) (lf 1466531) (lf 1466531)) (node (lf 51132727140421) (lf 1004423676739420234) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554908754148) (lf 9003001991155533185062) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033517067) (lf 1135007172595253302) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 138550679928886) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 9002956938666584981512) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105595) (lf 9002956974950468698186) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 918813493921415184) (lf 3422724115) (lf 3422724115)) (node (lf 11511056563710617616424) (lf 122605479125012) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 942187) (lf 9932996628) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 12550627467) (lf 360488) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 14966669354) (lf 1728707) (lf 1728707)) (node (lf 62129722712109) (lf 11946033202) (lf 62129722712109) (lf 62129722712109)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 810737553593761820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 119854821228588) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713499443340) (lf 1044956066809110620) (lf 112713499443340) (lf 112713499443340)) (node (lf 70926621122617) (lf 9002956961756329164850) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 42334217805837) (lf 13691805772) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273685835922) (lf 138551351017536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 108861046964236) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 9003056058540317540434) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836931262867980292) (lf 9298077826646756917264) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845856939) (lf 891787499385962504) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 9002839851673342902292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 10537361549) (lf 100061195714600) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106338197510) (lf 778320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 13153992772) (lf 16175194347) (lf 16175194347)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 13086916648) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422562) (lf 100067638165556) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 8117233999950018412552) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315739) (lf 101162318168120) (lf 16846315739) (lf 16846315739))) (node (node (lf 918820095354028164) (lf 13087211604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443154581) (lf 1080976068808933452) (lf 16443154581) (lf 16443154581)) (node (lf 51133398294557) (lf 8560117989505461846028) (lf 51133398294557) (lf 51133398294557)) (lf 3318163)) (node (node (lf 1499287) (lf 138548129792016) (lf 1499287) (lf 1499287)) (node (lf 105565599989916) (lf 1004403881369075724) (lf 105565599989916) (lf 105565599989916)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3178809)) (node (node (lf 221199) (lf 13690830888) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 16376389748) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 127556905664586) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 819754099167117364) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452239) (lf 131953475846196) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 134149546344456) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599005) (lf 990899676335702084) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187857) (lf 138551552344184) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 14630469716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944780) (lf 8117513225325939146764) (lf 138553297944780) (lf 138553297944780)) (lf 3457297)) (node (node (lf 1319049) (lf 10469670940) (lf 1319049) (lf 1319049)) (node (lf 1441187619047669792) (lf 891794096455729172) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282160193960349040680) (lf 134151559610406) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178821)) (node (node (lf 1564815) (lf 11677319212) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 1004413780731969604) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 134155988795496) (lf 16846315731) (lf 16846315731)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 112155958018092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 1099000918181838922) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135041812513980596) (lf 8560118005998136262698) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 1135009369000935482) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12544308438262509764628) (lf 6789068428839538032652) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105535) (lf 9003056054142271029322) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 7527082309176361648144) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 107764958093380) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 7305658332095684329492) (lf 1990885) (lf 1990885)) (lf 3260711)) (node (node (lf 1286173) (lf 11677319208) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702338) (lf 12819300408) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68727060930605) (lf 11946262578) (lf 68727060930605) (lf 68727060930605)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (node (lf 1333122668064743432) (lf 131949449314348) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1695823) (lf 127550597431391) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 882806687403638840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 81000834017453136196747268) (lf 1135019269370642508) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 13690896460) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139035) (lf 120955675049996) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969217) (lf 1099005860212736104) (lf 8657969217) (lf 8657969217))) (node (node (lf 83418980840616371454885892) (lf 113259361976336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 945830694914506760) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 8560172037099036901396) (lf 7047258181) (lf 7047258181)) (lf 3227955)) (node (node (lf 10805813389) (lf 1080963973643681832) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177349128326) (lf 14966997074) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 13154222148) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 10939727912) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 105565196386356) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 91268592222216) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846119099) (lf 8560280143281303289912) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 1597526) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 13825114190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 882782498147827724) (lf 68725718556749) (lf 68725718556749)) (lf 3211529)) (node (node (lf 12416376981) (lf 819740897712635932) (lf 12416376981) (lf 12416376981)) (node (lf 138550948823196) (lf 1004413776973873164) (lf 138550948823196) (lf 138550948823196)) (node (lf 15638257831) (lf 9003056024455457079316) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 1319067) (lf 688168) (lf 1319067) (lf 1319067)) (node (lf 58829979607051) (lf 1004413779524010034) (lf 58829979607051) (lf 58829979607051)) (node (lf 17248952553) (lf 14764703824) (lf 17248952553) (lf 17248952553)) (lf 3309929))) (node (node (node (lf 9740061023700435124228) (lf 107214463991860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 7527136373262611120182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133055538421954) (lf 7231925392399170682888) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980549853) (lf 8560235113882099269700) (lf 16980549853) (lf 16980549853))) (node (node (lf 10035172900632860393480) (lf 8043483056850111528976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 16912449620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763637916) (lf 1098955282677858316) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3195157)) (node (node (lf 1269787) (lf 10469965852) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 122605479264276) (lf 1581241) (lf 1581241)) (node (lf 131957033582820) (lf 108863060230186) (lf 131957033582820) (lf 131957033582820)) (lf 3293509)) (node (node (lf 4362346525) (lf 98961684070444) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 990899676537126980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 7231952430489609371686) (lf 2007157) (lf 2007157)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 13825065004) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 134155384815696) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 1098971775352045610) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 1135009371618508858) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 918839885153534016) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672278) (lf 8117234002149041668108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056383) (lf 1098993765584617552) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 819734302656217104) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1004379691844468744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 7748434233061047418900) (lf 1990887) (lf 1990887)) (lf 3522857)) (node (node (lf 51129237020685) (lf 918833285130780712) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 14966882372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 111063023042616) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 107214463729704) (lf 9463472261) (lf 9463472261)) (node (lf 32438613270539) (lf 7527109347266800336942) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929465358) (lf 6789032397843495747592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615707) (lf 882806689282687032) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720901) (lf 13825761358) (lf 86321394720901) (lf 86321394720901)) (node (lf 1387172460663054356) (lf 981896874993303628) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 9224371956933029675210) (lf 6789149493632830849036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304157569216)) (node (node (lf 10537312389) (lf 1134986279256752144) (lf 10537312389) (lf 10537312389)) (node (lf 16980123835) (lf 1044909887320743944) (lf 16980123835) (lf 16980123835)) (node (lf 16443580645) (lf 909808495837659156) (lf 16443580645) (lf 16443580645)) (lf 3375413)) (node (node (lf 14832345237) (lf 102260219002920) (lf 14832345237) (lf 14832345237)) (node (lf 1908935) (lf 15570821224) (lf 1908935) (lf 1908935)) (node (lf 16040714415) (lf 115462009143366) (lf 16040714415) (lf 16040714415)) (lf 3539291))) (node (node (node (lf 11208302727) (lf 113262784528428) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 927840484922605620) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226540220432) (lf 107761266884616) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 114852675792889672658419804) (lf 9003056044246666379320) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1080977167783477326) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492372788973043788) (lf 9002893890470824935436) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3326217)) (node (node (lf 1515671) (lf 810733700471226396) (lf 1515671) (lf 1515671)) (node (lf 516155) (lf 122604942622732) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 1826977) (lf 14630469672) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 1004410481391730744) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 120960372670546) (lf 7852679219) (lf 7852679219)) (lf 3244397))) (node (node (node (lf 9731907719) (lf 837769597188259894) (lf 9731907719) (lf 9731907719)) (node (lf 16174817425) (lf 918834385179476022) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 8117396129536604045320) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056879) (lf 9003002007648207601732) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 810727101253877776) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 983126) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 101165002326036) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 6107144219) (lf 100059182366760) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1044916484390510612) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 120957688315946) (lf 7449960523) (lf 7449960523)) (lf 3227975)) (node (node (lf 12953329821) (lf 918834384642424876) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 1099000917779185732) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528305913909) (lf 9002839861568947552294) (lf 66528305913909) (lf 66528305913909)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p30411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11262828448889f141422742f186d20bc217ac36905e90bde1b482f688ef0e3c23b433986ce0ce2114c20b0451089610582248457082c1154253841a094a153c20f054d0aae10782aa88f30e3c23c42238416088a177c36905dd0bce1b482f2855f083c15742a9841e0aa2156c20f055909561068254876f0e2c1db43f3871a0fca1fac38d07e911f61c7847c939316cc4e444c78a06131a261c5030985130628184c0898b140c2624ec5871a3b127dbc38b1f6d3e361c78f8c9eef08347bb4f27841e3c9a7e7c0491da93f366cd84931b513f2e2e48da09f9306b40f94fc7807a0e727aecf5d07391bee3e286fb02693f1629f85771f87147c308471d90061c723d8c7c70f611d2e401874a9f83181c1ce8fbf8eee1fda68dc10f1c09345668a8d1a9f7b099c04d82509f773d8c3fb4fb980c238041134fb780d215841db4e0181ce038c017439d87020e7268cc5210046089a23dc38f08f5345668a8d190926380268ac48b090e34527dac48b1ce93ece249848b1ced3ec60c880db03e51c263b687089f5f0604322846709553eb60438fab840205d27c2cf851b6234042428db29bc337841e28db09f5316c42d7852e9f4f0da40a782ee9f4b060c0174801900620027d1c5570aed3e8613685d505053e7e202841f19cd3e7639a876e9f37354c73f84891d55383634886990cf138161c0803d026a3d741ce447b8be611ea68dcd1b1c1a1224702447b824e11ea7ccc6b91e523e2c29744a982fe119c2544f97871a162c2974f95808a3bca1d3c047074d3e4e0eb81e102e91c963af87249f23077c0f681749f1f047423e4f8d8a0611da7c5c55f0ab61aa2149c20905253e260fd81749f0f0e3c08e847a9f0b3e1468484811a153e1624784891bbd3ca635c8f289f070e3c23d4f818a9201542b88f7f80f21f5e3eb86dd8f8a1b727bec14f05e9398e7318e6d087239ca7bdc20b0aae08927bcc0d504c53dde2c580a304a53dd635685fd0cc53dce29b85709ee316f42dc852e87330e041cc424384ae090a7b6c94d015225da7b5cf6b1eda336c2028cf29edb3dac7b6840319b93dbe29b839c9edb10247b5cce519c6106c66a4f698d5e198a7b3c40b080e39f27b2c03b0e4314ec1cf4243883e14ec2be8381040e022c01d82430e420e7a3bbc7c50eed3d8e3e286fa9ec3175c2ea86a89ebf19dc3094f5d8ef21bf63af86fc991b32342488485191d3236646848b1921196628e851f0cb129f62b08a7c9eb704b40d14f598d620dca7abc381082214ec1cd4f1381163c4a7aac7350de93d4e1c58505076d3d4604782408e6b202c39a4f4f84023d3607081089e97366c1168d5e9e9336dc29c8db89ce33d24738853d1d4d3d2629c853b1ce511fe093847e85af0d8416b4f47806e0e6c03a8f458dae1dc27a1c03707353d0616d8a7c9e7f02641f84f3d831206141f84f3b8ec21cae40f872a9e6307740f781088e03204c3804e8b8c3e3cc2323c6490c8e14ba068c5830b810336066801501a1089e10582269ccb02641f94a7d841629f2675cceb1ce2335c7324ceb9d16101c2028cea9d173a2c20f8ce09e73161c1f983ef004e193c2974f378a7e15da0e7c1cf01f5335e206840519ad3cd62d585d0889b1414075844c9e6702641fa4e6f9cde39c420e8cea9cdf106c2108cd699d333a4751841f1cdd3cc61b082130b56098c0e982d89e5f011408b802e9e5b19140c083229e570d9c32a8f298b5e1aa2793c5f3024e0aaa792c5e30c293c8e15b8493021e04da790c54f00b20ec278fc20102111b5e40686d69e3b01140dd81469e37015403c4f198c9a1aa278bc6b90cf13c5632e84210b453c4e019841901ea02d2788c65d09221822787c57b0b3d3c3601f810301953c2e2be82570b3d3c2606381ab036a07ca783c32d03e53c161cd85a31e071dcc3efc7fb0fbd1c8678187208d971b2c3fa86088f0f1e1c781c80b0edd3c060b0815503e53bfe29e803d09260e7a77ec52b0a2e0e9e21483a69df717c432b82ac9df30e1c2ee811108e11be63f386f89def18ec3a4881f0ff93bd632584c29de7025c0634eef841a31622d2c3ff001116861c68eee8a13169428485a09de3055c0f94eef8b16028c1f94007800e001477741178232045c0f94edd8e6a202c3f9444d8b7e1132763c20f05923b1a004c00900063b72777c5df05253bb60a7831502e93bae282844c8e373b2c0f946d38da61c6a38cc7190f071f143c14ed99db21c82774c80b0f0d1dee1c483a68d871b0c3bd4ed587123b52773c57d0af635e2772c80b0e413b8e3be87888eab1b4c3aa4ee18e9e0c423d2c6cb0f493b7e00480010a920eba3e9c5710d8f1b1c3e947398d961ce23bec6c70ef93b762bd83dc9db71b3c3914ed990161f6a76bc53f0a8236e276ac543074d1e3608d81468d9f1b3c3c64ed38d6618da38ac80b0e293b462a585709d9f04740a346ef8fda1bba766c15302a200ba765c14d029600ba764c64b0312130a53ec0690451272628183e1089926e63ab881f101d0dd61ae83748c3302a407b46138c32145c30949ab93560c2417d8307137126ae4d58a7d05fa27224d5c2ff061626aa763c11b0bd20aaa762c18503120fd2761c48d09023952760c6970d2a3afe030806503e53ae60238eb89d7b01140a34ebb9d763af40198c949d7b310c75dc035007230ea75cc425074d) (ReplayFast.packedGroup 6 0x425604580b69d7b06f475e5093812e0932848c5d90505423e02f82228f930d7c32087c89ff71adc0fc8ffaa11b119c1e884cb1d19405e2f890168ccb1904332443f81b210fa845c09d012610ba844c053006e01e4843cf45073142160c986570985420e06d80dd005d42060c28183010601fc017507f8c3241f67ea8372a0f705f43208322a0f318840a482d8a0ef3b34017829b05e53cbe04b820d1e5d41d626a84cf15ed41ce30e8636a0e33dac4098e69083e3a42090c125024207ca837c5990b2a28e2836c31902e941ae4a6845515cd41a61b3818703e540ce12885b72065419e583894d08ae2b9a832c5bf01d6113a7dfc53d07363efc3014ff384763fca81bd0370735418e2f486149eb705fc2678f5a839f07d43788707039d407680e80faa0c300fc0635059a0b20634153505f80a6086282ccf2720b20aa282ec58904a5416e31f86649df70ab477d85f3098541662f884c2a0af1a6477d82f2a0ab0bbc31182aca0a70a3c796505182360a9a3a6c74d0d19413e1c7838d098141361f381910989412e1f09044a09318040968d52a08f1abc0fa859701523d0a822c68f0d261314821c1e31dd5410638481a49feb05f43208ff5034940fe02280c6a07b05fc255503b83c6131281cc6e70ef140de2b890358d8e1dc27d2c505089e07cc1da8fa4a067162c7755031839a0692817c5150a4a1852816c53f0c2940ae7bb842aa0530dd40d290278e0e1da2812c5ed0c4d403e0be900ea047060c0c2802ea043179c7c3501f83e60b9c13b501d8dde1c323c9c7b70f25406e2a186148fcb1b9c3f2501987a210fe2d6843ea02f17b435442618b5a098280ac03b016d404e06a85ab1e8540463508276a01f1904192500d86ea1994805c7e70ec53fc609f8ff09fb706247ed50098d8e1f72803c1e902e912b632283d10959401676682f48de71bcc07d50038cae131a800c621029212827ffc14f05e53ff602280c89ff70dd47ea80fa9ff31fc42e746ff8f6a1bfa7fbc3f7085d3fd633287098e12206a7f9c1810c8a0c92382c1a50e0a03ea7f8c13b005d3fbe2ab8fed80be089a7f5c3e10981073e0e781a49fd307141924fe78b6a17627f2c557044d3f8e38280f69fc306242624fdf83863f760f181089fb70f84262467f810e3d3a2e9c3e1089917362e9867f0b993f6635b83749faf199434285ce9fab1bc43b44fc186ea096c39487669f7305f40d24fb18132033a3f8c76b0fe13ebe0bf863f1f33119c2554f7d8b5a098a382c6ef0e093de63d287749edf18fc2554f678186070a392c7250e213d9621a842f07c213ca7accde7045e35a202ec05b00ba07ca7a8c6cd0e1d3d1e394825a9e8703ec2e786f38de61fc279cc5b3089d3ca629e8fc09e4716cc2ec4f15824e17cc1564f138026007c0a34f1184163e62784c0451e113c161c08f049d170da47be4e6f87023d1a674c3051d15335e1058fb8895313f425448258a723c42411c5391e2920867378ce88c3307d430c481f8a063ec240ec4fd1f5d204e2068f669023107c7b2480d806e3dba405c6491e51200e1b18f788ff70d747ac472187021c823fac3811e851fb62c08f508f8f095c78947c587fe335a3dec38d1e711db601e8f2284c30d8c1304245840e0912120c20704810eae1c183aa87630e0c1d842d986c20b6210cc2050431085e1028216842b081410a421b840a086a131c36304c50f761c283dc852f082414b429584120a52148c20905210dce1ae837286e30d741b8436f86ba0dba1cdc38107350e5e1c08396873f0e041cf43ad87060eb21d7c383075d11be1c3846e88e70e1c23944ad89fa12b221fc501087d1c2e3b6870a8ed71db43b5475d8eda1d723a6c76d0e991cce3b687328e3f1db438f46f38eda1bca0eac7c703a91c1e3e387068f2b1f1c3ca475f8f8e1ef2378c7c70de100463af80108dcf1d7c37346df8ebe1b7a39ec75f0e791b363e286cc8dcb1f1437247a78f8a1e9a048c7ed01211fae3f687ea8e5f1fb439747298fda1ca23d5c8030f551d0e40187428f5f200c3d747e7902620423dbc8130f6d1d6640987588e83204c3a0472790261c9a3e4c81f0f911b4640f86d08f6b207c3da4791903e1e423abc81f0ead1d2640f87488f9f1f9c3fa47c38fce1f0a3a8c7e70ea11f063fd87c08f371fec3cd478b8ff61e2a371c7fb0dc51e6640687988e27202c38946c190161b023d0c80b0f411a36412868c8f9b208434647cb90461a323e4c81d0d1914463e585108e271f2428847118f9e1442387c7cd0a21075638881d48e1b1c3c0ea470b8e260752370c70d03a91b4638581d481231b8404840118da20042366c6cd00211b2636480108d8b1b1400846c18d8200427e9c0490ef50c8e1af8322864b0d7c19244ab89fa12aa24ec4ff0939127e27f849e894313fc25044418a0211021edc38507b50f7e1c283de87b30e141ec4471870e11c27dec20d1f793bd62818ef4874f0e241d34f97841a3e5a7c7c38f1f1d3f462a08db69e8315847a04f3d871a3cf279fc38d1e7d11fe2f9847e9e670e347994eff87023bfa77dc20f1df53cb61af8f2c9ccb0e347324f2187063c8277ec0471df93b262758ec884ef0dac13b44518a0a1142126c20d049909461068250849f08341274eb9871a3ae225fc503097d0fde1c683f687e30e341f843ef871a0fba225c5050895)) (q (ReplayFast.packedGroup 6 0x2de425280a70d3a02a48968431176544b68738b7903e2077c281848116da25141e38108a25712942818a2ca25312941ad42c98bd2046c16482aca24f15ec8488bb6a24b425481c8720a247109c79f512180b2153c1d7511f8a0611e47c6801f0a3e3d4a49ac5030a0a24cc23389348dc31ebc3704003880a15ec3d187a50f161dd41ef80030e41447628184292237070427846cb8d961dd288cc0f5087224d2411c2571045445e292847ca22b140c28291138146162c1fb51118bd20ab2887c4232205443607a88f4a21700e408883870912153440851098cee13ca883c65b09e5441600e80c6a207140c28283f107de005428a877aa2030c9c1a850ff8a06437287ec327069d43ee20e839ea1f30b3433c426181b2098287bc6a50d2a176287ac07501661b8c36c50f38d6e0dc2805d00b0cc543be281811ca1cf179c7c6411d823a11e286ec38f08fd433e043828aa01b1ac431f900c9e331ae478c4f55821e177c15b81351eaa0a52854d0350add42960908f829fbb075c7ee509f80b2085a848c08d08164372831cc5b056e310a814c52504a53eee1938f769d9f1a842ec4bcb86ee0d425d9c46509922eca5dcc64b097d2ece25f84a508162ad25d6c4a515692e96128851d044d2e462c583f4971710642e4859e96c309941134b49811a103405a4b2382e2057c0f94b1389de062427c495789de13e43fcc189098d1cf6046857b0e791ea62a48055075d1d562a490908ea3152c82f473d881a0f72388c2db05551c3684f87a88e070b2483146fb804a033a36dc2cd0c2518be1668f5e8c5707dc814460590021c0a1adc1150bc211c2190c10f025d0c7e3b588088623109c854425f852a085639e871083ab1ad431b88090ed60dca09bc6b506e5044e5d28b9b02262e5c5a48b9106ce0d940ea82151766178408a831f05960b345b08bcb062200f41588197026e3eec12f431f974a2e445cd8113172e2d241b3836506a20d3c0dd81c116c21a7c34b835b0cf108565a4831f042a0c7c5a481d5021e0c843fb835b1796177c15b825e86b700f408781d506ce0d941a8834f06b6065c2a6c7790dfa04c2190c03d06ce0d947b1877706422f2c1a8835b8cee2ee45e2841b0e410c861b383650eda065c1a7431f969207541b3836505620b2c1668b611796043c01e85df04be1fdc7b18137032e0c46188835484bf14f401e836706ca182432d8355032e070409b8bb90df21dd412f839e86232f2c2ef853d007a043c158865b0c121bec3fb425f881e2eb20eac1d51766097c16582cd16c2124c5e541d5891205ac5b0411396921c34089836706ca07545b0848f21dd07561b3836503760d52089c65b03aa044c16790a482270ac40898b91170e0b5417c8bcb05a214f42ef86050ff21d540b48311061f08b459141d583aa2ecc12fc36706ca097c5dc81c1069d097e247821596c2011476741d5890e12045e586771771044e5c8836706ca044c15882b505662f2c5b081bb06a6439c33b8bb309022ee2089d0a5178a14ec5c88b8707022c4c8798bcb0bbe1234317862b177206f40b48b23219e014c116909b171615f403c8b8705aa081436a86db0e2a1cd43898751042a0a4c2a6830f02260a445c3825f06b60da418f832104761f2c4ab81f703a943ce8738bb309022ee4878c677219943b628a85250c1d439e02282cf1d9f06ec76750cd859e184a852cb610926123c5e58bb90cee0d9c1b290a48e1b439c3865099894a11c2386cb9116921c345b090cd06ce0d941589098a19b2d848668005001a2e1c0b48b23045a43141ce50cd96c22e1c16a8bad21da43345c382d50bbe0a4c39d8777073e10445e250ed82d2433a874cf9d072d43365e58369059e2932386cb91021e0acc702409181221c32369c6d30ef12e965a490ed174a0b1c5e550c38ef2427e37e8134974b2f1484f8bb30bba43a45a490ed05622e6c2438ba521862d841b38369055e005c0858025219a182432d8365104a43ba866c03d090e1fdc7b18777026e3bfc0cb83f9019d2e965e28ba5219a43c25d2cba521e30b145b04ba58a4a427c5d984870bba0ac45d287f70c12196c8784ba58bba2e92878c36706ca1974877d0a5177143b61b3836906ca0aa42f483510d3e0d9c34b8365069e070433c4ba58eee2e941fc8efe974b12243d3877708e23bfc25184051e662e92875c715042d43a65cd90e78a762f12872c017004a032a871c57d0b3d438600e80ca80e7014c03950df8b2a3d0a411c57d1045437625283dea123015476f4b878d4e1a5c5c39090a1b7152486cc5c90add435e03b8ee38fae15ba76fc439075d169621c85a51dc63b7a86ac5490add434e77183dca1a3179c7c150cf806e2c8a866c10f02222e4484f8bb2a1973d141ce50c9806e0e747a280768f071e0c38750c7846600dc862c7790dbe01e2856c24f215a0932861c36706d2046c15750c186022a2285fc4af08ed42f62498d1aa17718c453850b98a4a184285bc36706d6162c0518254a16b15f43894b87a15e2e1a859c58107b942c63d28780a15f0da41b58f7aa15b147400e822aa04f409c0d150ab8a920eaa854c4af1e65429e047858107bd42960e08354a147150c1d3509186d60d9484841dd83d607740ba50a18bce183a84fc36706d2049c2f982aea13b011c3bd509b86ce0dac849509983760d3a84bc5e90551) (ReplayFast.packedGroup 6 0x2d9224cc233116a2e7a098c057169902465c280910a6e15945a6805700722df4088839d0ef21bf409883d38a06065c8848b4d033e2ef2048c09117090ec65b290ef176d02465e4896d02d62d940538bd108fe129c01e853716fa0e743b786c300aa0ec424c87a90ef21b7c37e87a102222e241c184fb1c0a04c403a82b103ea035c5888bad172a08242f0835b0d821c4c37383d302fe02425e8c173164d2eb61bb8b7092db14dc35286950a0a15944b68b9904662c9c08181690bb22ec45b2906716fa04441858e0492db11fc29b8bad12da2d9401e839d0ee21b1c86d8bb092db0e441d4856512d92eb65be848116ca0ef61de8bbc95ab208c5d44ad38b8611b245cc32706ad11ae0cf910c87af01541c184a70a06141421c88b915a62b543d4846b0f0a1df400883d70a212e2e1bb831a9707114c4ea4b7d96fa2e0c5cf8493179d2e0e5c18b85a1ce2eda5c1cb7d09122e7a5becb7d0a2e150c7c68bcf09162eda5bec3c708fe07c40ef85050aca2df41d3910f21ee04245938b4d17522f2449c8bb096fb2df45de8485176d2df68738bbd09222f3a5bcc0351e3524e607a84390b9224e25bac02507ed11fe282847e96e30b6c18d4b6d837640fa303c48b0c0d1bde36b86f696d31dcc3ef859c96cf06f42784b2182563e42587c7150da9129e28284a695e3025c1284adf837615fa56cc48108062eb24b6c1690799251e16d82a89047140c282809907ed20462818505084a3cfa373c2070a6642d2314cc15094a30a205bc1150bc2097a02bcb65179202dc02b45a38bb22ec4121c5c915e502de5e19115171e18a45de80b7173e15f412b853317622e2c3f186e50f8e22d205bc4210afa095c0458533070200ec4118bcf21de2edc240881104861dbc3bc8773063a1e8437387df059202dc2d18b9509aa0d6a49ac4d515dd18a688a8b8f221e2e7c20f803b0a660e6c2be82570116107c01d862891ef40d47b94823870212344118f031021230e3a082be916b0f1c593462d88724482314c5030ef21dcc37387df016e168c0cb9106842f152c0298231042d0f6e29b839a80af015c5e443bd837e140c884405797522ec4206857b00ae0f6c87780a717861a9434a85c90bb218a41de842f15910ef65e185c90a66140c2828ba3037e3edc1de84f317122c9c32d854b04621674804856e8c5317242bd83850a66140c282854908721cf456f88c315c61b3c387846b176d180e0b58b988aff0ddc1658358894f152c2a4847f97123edc5d1440ba0720e6a1edcbc316ea0f6c2058b6d0a6e00ec203839b0ede3ba45bb84390e7a2e0a236c3770515102e1c28bc312da1a9434a85030a0a2ddc200843908162e0c2ec85330af6172439e88c315c62b7c3c48ee90d9e0e8436387db0e1e2b642b6859d0bb611ac2fc865b1f1a183c6a7440b8a0a2aca1edcb7517862dc41ed840b16da2e0c2828fb716ce0ef45908053046200cc88f8b79040a02341c2896d0a6615ec23687d121b22dda236c6c108da1c4a205cb8316ea2f0c2038391014e1a9434a85d916ee10bc2e48ac887b72dc41ed8b6d077a2c840538bc30d4a07c434a81df0a062ddc0848b830bb203d42e4894687b72f0c04685370076101c1cd876f1dd22bc41ef40579786141447b88b516fa2dd45c28535126a2db401d848d21f61de436f805716e23edc1e08b671642014c118807880af2e145be8b6d091a14d401d90fb0ede3ba4205808d00ae0f6c21c8b7680af25b42468535007643ec3ba87cf0ede1b0c1c28b0f09f6140c25284a716f20e3c23f8b690412177c30186290c5a1c4c2bf83d30f961ec45e8849d093e015c1d74bd18a0a2b724b6c5050a9615245b38fb716e1180e2ef86030cba2e0a49acbc3126a2de4252896c95e315ec5c1496d96ee029c0f881df0a0614141dc83c716e22c840849118926b0e2404683850a0611fc5b48f8d08f2082428f810b003e0f1c7a98b2116e22ddc019843900aa1b143be87a8916b23dc05381f103be14144b688b521de2f441dc83c7021224d460c8c05167210e407a8936926b23dc4b688b517a22bc42418c1f014e07c40ef83b9078e30240848b45087203d449a4af191ee25b45e884a515e225b447b88b517a243bc0538bc303e2077c281850502d605a41dc8109180230b45a28c1f1812129488c4c018a0614143188be717ca2f8424184a517df10e456a4bd19786305c5e8863102d62f8a5e8cc1721de30342418af4916b25b447b80a717861a7434a90ef17de0e0429b803b083a303c7c78c0d182e12042ee839f0ede2f4438986790866305432e88b497a314142a5854917a23edc6004f8f978614dc8778bb7083a00ec24090910f0e0e7a607d0ef181e30342bd8c28981f25b447b8c0f17dd308e7db83cc983708c48444c0f883a1204053842d156d2fbe5e18bef17fe303c318816b17bd303e5ff90ef17ea120c2528af097671c5410c4af18a062bc2563c5031f1d2b0e08d82ac92db303c4b690ef18462f0c35286950a0630cc2068c1b0bb217245638ac308ce2ae247bcbc311ee3f3c5de8ba921ce1a74205912b173e14dc01d8bb307361dcc8938c28976712045d9512b814e10b2893c78b224d3f3e7e7896d814e10c247bd0e7014e07c40ef81e70a062df45ba81c316f21294895912d12da12045b683c716422ddc08480f511ed44b65ba8b7d21ce))) (q (q (ReplayFast.packedGroup 6 0x172a906c0bb01823b328efc1d903d204228bac17523be050c067449d8c3a1272838d175055d3dae0f081e9014a3b2a16bc2d7039a0c8a409cf6b20e2204c210841d1cd5482e18f8638a413016410c51f98d6a47e28dec4cb23792b9622a8ae4a40f0c7c8394a918c7e2a42902c1411f11480e279842aa403187c181914ea3ff17f42ff893ea3fb0ed403551fb83ee453a8fcc6ad155d452635386a50d420bdc0f9914922eb1a9c352811f22e947de30a86789a7315641db4407880e34e23a6c4ff0e9947d66f891f39a1e0adc6cb51f18bd20aaa8f7c0e10895453e35a914ea3db037403551eb81ba054c03551e98c3a46f2442c6b506e61d94400912f0c76187444251e78c3e2a2a8f2c53b224d478e5518aaf14ae41244b251e18b060fca8efc6a70d4a477604a809303e5476e02380c69e0f1a9c35291c920323c1a8ecc013002a03b28ebc12306520a9a8eac58504a1474e1db83cca3a3027c0f951c39d96470c01751cf8356033a8e6c013003a033a8e5c38f210a23828e4c585049d471e1e3842aa38b05d409e81432105470e09e8174a3470c548d151c183ee1fec18f91aca37f147c29285c0a37b14042568645235d46de353869b0d4a1a847d48f11041a083c8db51bb85e60bc40a98226a3731a6c35082a3236f46dc17b41a389b6068a05bc209016d46de0f08338a36b082c10782f0a367161457851b18f92190440786629f5f13fc7d7863f235f1edc3e645518aa215da498c5bb126146b635685fb0c6d46ae0c98354a35317fc09680ab1945218e43088630a5d469e0d880cea34b0c0c89751a3853a3ffa33ec645030212aa31ec5e70c2918e631e867d0c7112660578498a34306240e1519f8c8246762fd8662a33703b40f9519989ce13128cbc5ff0bfa276a80cc09b04a129767c184c68f272b442ff8a5c8e1312b43c990188347198c38481a2a32b180453851938bfa17ec4d0474d8c821d328bbc6ad0bf645da8c8c4671d3d45f62758fe0948b45f431b4a4394861154522518f804a007c076518d8292127a8c5c0371a0146266ee8d07056e363a8c3c33b230b0abc1685183867e0d24156474d86c218843a69078a3031b5c362517f898a12fc0c68f82a2fb1f9c3ff517b89962aa23ebc0550fae43528bcc33303e5280e30f8a02a2ef135c3345175824607ca2d1c51b0a32168a8b9c8010c6545c60cb8358a13f153c84f4ef79dee41e28b7c123229145b60fb87faa0b71edc3b141c582fe410482d41a9864e0b420d3c1a7038a06a28b5c32706a945a60e08358a2cf01941145165856e33ea8b1c429019d45866e38d03056e362a8a2c0952289457e0e0842aa2bb44346db915b882632ea55ccab90b2e2af28acc4e70cf1455e0c98338a2ab44b46e88db7080637a28a9c069044d3d167a2807ca28301948a05151883e3292831d06318dd453e1b9914d863e18ea8a5c19303120d5a8a4c329055944160099104a28f377415a8d8ea27344e450382fb142545160d780c6a28710143fa514185c208a289fc095035e033a89ec03518bd071e3fe88090e921dac16c81c706e544ee1968252a2730bfc18489fca26f070406647d78fae01da89ac9f7144e17f45125133804a031a898c12108f944be30f863aa25b44b46d984091b5944b6202841b1b99449e01b80771e8a1fd288cc4271cc909ce13985c0a21b104420c8caca1f7025c0654a398c0217fc51c4e999d023a642038cf6a1ef00dc0298217161e01da86dc03f019542a6854839aa1b31b4c10b50b5821e11aa05bc387016d429629b8e04a133439c852507f83f241fa782c53b1e092cce0fc8b3280e708b403950918a664362824c4db20914226081906087a712141e9506d8a6e3f1a78cc3671e3140e629990daa06b080c836501981b24062256c18109593ebe2678fae8953133c254424184ae09023a8c2310ea13f6e2748fda901b0e0440647ed840e1fb27e7c0e11e713b262818ec89c0f15242a58e069f630d447c7c3591ee7061c19c4f5384163cee6b78cf90926357a619c5370fe930a602384251f610906045857d0481303e29e839c980b12bc1fa4c01822e051a5f7c5510aa61aa2161c5e9058618525b0c55716c10b5e30f82d697a306242614b57857231ba5a1c1e103b2070a59ec58307ed2ce6274847c966b018c0f94b3386de3cec4014b1f83fa03740f94b11a02e0ab2571c50501c207ca4b6c4ff15fd24c62db852e920b17a43074611812e094a301c6930d3619e22d2c1fd01863d322d1cecb02e912660fb8fb888d7177c14943d7856e2e521e9c1112131090e2f48610812302445cf86a50d2a159424c8b7d0b4612641218543078e0f4c8738c1d16fa04ac23f81f103be079c2d281090c0610e41eb910f03862d7c2358c3287af0f5c5ab46038a0a24c407a8b4c8b4b140c28283a7102230cc60a862917dd12665e4856500ae090c1e98bb10a6611fc86d87d10d861ea421c8b4d10222ea2121c543078e439c23f85030a0a159459c824300ae2c7c1d3881121ee2d0c59e8b33166a172421c84a515c5090e1e38b7d166a15945a190f704850f5e07a890487a702440f881df03ce1264301812b16fa0f5c5cf83c702122e641e98b4d17622c9c16680f51ebe070c47a43d781222e7c04884990c062df4873847f10220f1c5e48533176e2ea45d88b27022216941eb46038c06) (ReplayFast.packedGroup 6 0xdc27fdc4571ff549562b5830b06ee36920e2c1f501520712929c58707dd3fe634d868f0bb11e562b985750c8d1cc63ca8730812302445e141398d6e3fe41b8413382720014099525193be279426a895480e700d403942738b0a09ca8d1c623234545f6325917ca2a715848a9425f8412097a80fc36b203d38462df85b3050529de708925114ee2a7a928c301061a2a0a53bc30514ed39ae20c83ff199133ae67587c58f8a39aa668ccd124a2104420c8cc4a4a3332c20f8e3699a3393c71f841319a1493e2ce924b9e060e5a923c3ff1c69490e20e840f199548869108dda93db280410989eca38b114c45f50f9995a095c6ba4e6ba1f210042098e6aa1f333741fd8ce48007021c00150f780be345a7f9c4d315dd33662458cd89aaf3abc2448d569dfb3bf49218d109dfb121c2498d088437016410d4b8393c22e0c4e74499a48e369a001cefd0b6a16cc2d880030d4e1a6c35286a11ec2080408480dd1a2e474c1c4849921ee471224ccefd000616cc34d86a10d4e1a947b08201021203742da8d170b5e3ef41a1827f0b8603bc2d382f921f20c5424c834d2495126624c89c71c0a310450844998992196c0fb836f09321d841fc84e70eae3fcc9198e0508c631043cc87dd0a113fce4c789c1132e3fcc4ef449986de1da43b087070e5612644c78a1f13de281406c821304c5126624c924d9882381224cc9cf09322702925c9551c0a31044ad49af860626ba8f4c35f23d1487e90f8301061a2a328bad17518d149262ad82248e4b160439287ec84e7156c13952479ae6095c65552219966095c6bd4c4199aa48849174c3d988208bc61e523d93062644181897e9c2327444e18303135931ce7088c93045e31ca708c233045a3842625cc831bfa38fc6258e5ca463369c636822d1ad9488612b918499ab30ec12b8c588f8b1f1420c841119a93f663aa8dd09c0b381463645cf8b9e3f6290fcaad060a29ea3f8c9c7136a0c0c4f145cf8fe2173a859c08f216548566c28d75090e35f277ec34900063bf2908c22d1add3bf677e8282a31701647a85185997208c465251759bce08c46b451639bbe342c2458dea9dfb037c78f4c539d963eaa622cd85092633ea001c0030d4e1a6c35286a101fe04147b08c450712314c77e90a3247643e487bd07110a53bf602386a70d361a94349834d0cf20d0c214913f0df607cc0af814f22ea3bf48c24fd19b9e08c46b14e059ada08c46f64d2780a601546b04c53808e0e242da869b0d26082c68b923b003a0d348b18678988b1a6c35086a70d4a3d842d985b1079a0e2c6228c532475311634d86a10d4e1a947b083cd0b6216cc349834d0cf20d0c6224d1b9a4634bc2438d2693fb0c3418289fc991304442448e048007000c34d869319123f441c483c5085219e487c8349058e182c87b907110a6346a838cd6b18d6315c1178c5c9ad741c4119822d1ad543de350820b0ab63dc48dd82249fa3000c2a88c8901863f441a48283079a15641a185bf01be04146224fd180061a6c34986790692182c2a883cd1fa20a0a838cd5d04623692644c003213a32227e8c38b0b7e3dc40108d389cab14ec29b8dec9bc30fec2088dd09a373dc41414d178ab6089a644c0030aa20d348e68349079a15648e985bf0505314e01091d2800703fc08280030d4e1a9402383a1227e07cc1a1860d0a2e45d491e815f243d311662291d2989708c487b4c499892124c2448e54989339042458e38988b1a9c352801d003e019c8e681f309ce0652001d221020a48c428d8519077e000c02282cb22ea056405d91ed2385000e1a482830b7e041491880ff00051be602c8205011e3d42001c5170c1a0d0c91085150d261a6c33c91190c220d3428d85190a620ac407786a70d4a000c1fc80bb0182139c2d18ecb242a0b040f9819502161be462a8c5f1c0a310a37cc3bf0a62312437c8d03188a340237cc0351c0a04d46c48d5f1b5a35d437c820900a60e1404786c8989337848c59246988b015473740038a2a446428b8531056203bc34d86fb09e248f47c184a320e2131c89f80311a2e31540018c5b1a36317a001cc49189a314c6258003188931566448c49189a121c62a4c899912124c2448c8e991332242458c869a2f0efc29892471fa20e743bc86df00ea003402a80531c0a345a7e8cfd11b5a36ac6d783ff2421491e1df8d1500a601d436a86c31bc2340c68392458c5a34126f0cde10926490e2448de49bc3159476b848b1bc1000e001835aa3cb10448f246fb802e1bea304c5dd0c11490668a82311f6737bc7d98d0ca47f36c4680848b1b7148f68ba8315029e3eaa91dc60d24753c46353869b0d4a1a8468c8f10a477182c7d45239a46e3682705d239046608b470552399c9a08c46fc523798ca08b46b24c7b9c9a37e41188c7aa46b16dc79991eea46748b4632523184da0d24141517582d605640a09174a45f36041188d58a45b37641188d6481a3110c0684f458fea00dc7a2522b807a124c79452298a763812913c67705a148960879180a44714ec7a452218c1a151290fd07105a143e634d869321f14716100810923be471290ec17d0c5548060fb9200a43733442008e48a4171ad49058372a433048423c52178032009c06752158d4e1a948984d359a92121c69a52138d6e0dca8f3c61d23cd173e35b85cea42310e4558520f8fd6)) (q (ReplayFast.packedGroup 6 0x235446b866309ae2b041f08fdb08920ecc2394b2b8b6649b43078b258a7e176258dc51b0a5a183a58bc90708b22782575cb1708222c6a55fcc2717f612242098b81008a2d72514c4fb0d5212cc5dd47a58a7e183a3cec3110a861e7460983fb17f51e761ff841117d91e160c6802e8f030f943c0444583c6111426345bb83fa3d322a0c3b30b76113a188c4fd09fe0c4457d43ab889247bc2d9828486230eac1888bcd0ada1e142a0844908961a6c3cdc1e3098d1e162b683ab0f3a11241d5856d0f3a16cc3c284ff0f362bf23cec51106222f341df83b907822fe459f853d091a2bac617479b89fe47bc3b6894109ce116456047858a222f3427f8b010bf625b23c0c4e708551df632584c68edb1124225869b2075193e25f84c10d36410a2fcc193200515b628084ff15b9144627f8aec88e7193c329852e88bb16cc77543ad8b2a30c21d5c3ad075613fc560845d078a11be2378bf7082230c2237c40f16f51176188845d185e103c20b8bf91d722d6a1d6c50109fe0eb4270446181c2113a1d5c4fd09fe0eac57d850109fe0eb61f08adc87572f3422e831109c212bc23083cb078a150428084ff07562fcc59b8c03006e01541d686c30ede3d5c61343ab979a0c4427084af0a82117423083cb078a13f427f85dd0a220eac3c287810dbe1e942378473090e122c002800d16562dac03a80ef01ea2d045a8451197d2144459743ab8a0213fc1d583ad0a0e000402a8f79165511862a0850109fe301c6128461078e2fe429e84871ef211bc000856c88c330942a08c070a0213fc1e68b3f08c20154237856da1620eb22a0c3b907820efc59f8bf9184a144601b853d1ef1138627e84ff15f511867e983c5184a122c5bf445b84ca454a188c31107722f345e384e117390c465e68bc709c21724280831108c22fdc5f4841521562d5422d4461978e1724188845d0a020e9c22d87970d8642ac5d043a787f2105420c877b008e2d62188cba1178e17243ce8bcd09c214d422e85010706152485587810efe1b0c3be87a50f361f4422d84610ada0fe420c80ef06220e9c5f98bed16a202645c643118a6a0e9c5f68b51095e0c4486e8a290af22f4c2fc82090a210e9e1d38b4a89c3172429a8411164a1e743cb87990d861dc48558eff1eae1fd401d854109c20e5c24387f516de1db41e08b368edb1db427e84ff084e12bc55f4b6f96de2cba5aac79b0efd2cc620b8b5c963b1e9c3fb454196aa0f0458e44e1966205a45b9445d88ba2f342a08b93178e17243ce84e1174e070461444e189c22eea3cec50107fe4a2422d87898f321e22270c5c90a0213f420a865d08b61e5c3ce8ee90f864a24270819718522e9a5c9c501178e2d2c2e4841908b61e5c36190ab07722e822a0c45d0a822f025c6c1c108de03242458b8c88bb11745ce4b8d808a2daa5bdc41517f52d0604c804501952cee04c80ca964b140420885c908b51db61cb848d177511765e6876d16822cec59287710f321dbc77485150a62140401b8f79178e1044944845d01ea2d2c5da8311174d2d8e0de903e968314c459280370fea3de47ab929096771dd43e18b6316822cec208848d25152d8e28b8531006e3de45b1848d092630847c38b7a96c71dd43e18bc708224a2c5dd4aeb895e30441fd87f50ede3ba49448c368edb1db45e64a2989fa13fc575476d978e10443b6876f1dfe05a45b1476d8f421db4243846e8edb05a45e384111dd24a2428a8531174e2ed45b184931dfe4a3c3ba87c325162eec257831116963bfc3bc86fd145202a412b876d171a3eec5c94a2989fa13fc514528b89fa4a2a948c40f25213de62438f78a523104c1fd92909ef30e747bc846ea52314546188b5d18260c44613446f89fa13fc2ee846ea51f140422e926f072d4a3604c802ea517197426f4b6f892605a45b752898a0213f42bd83d8a50f01dc36f879ea157140427f90aaa50b00dc862d0c507354a0e2f08292a50300cc03b50c780a6431a21fc71520bd036606c843ea4ff115c5304725840e1c9293ec213225e08d438f88089723028c5c8527b8032009c0654ebf9d7e08aa82ec32f20b949e668082b71b1123be80b82a890fb49e446888ef0bfe21f293cd195119e17f443b51958bf6465293bc5ef0bd61aa293ac4831b6149ce2438ddea4e312342498d0a99cf2af452c85fd15752b666738cf519be2b64678500f8aae08a24dcc6ad0c82403c4dc8662a4df1e6c3b9526d8bca178c354520783f20dce35a920706e506960fa80a9034949ae32683388cbf18fc266865e9efb03647be52698e021d8c1b75265850e3ace07585bf1d6611328b2c6890ba13e9664a82b7195116968b28d7080fb03847e7838b0b663bac28286b903fa0ecc2ec83c3077604242d280b9017e01f493292690a4a14a43138ecd1f4949a67628f3303e63b242f59267829e189a932c6b910161aa43258f3280fb029c089407b80fa000403d5125883e4492930c55d0d5147de28a852523ed465e8cb9260a4c704fc09d836b1c0207cc0c28ff0a3ef19248fb526194e2276430089e8a023082c13b4eb39eee09da2e7c1f90b9d3abe80882f69d2f07e41ba47319d2e3acc2528eae887f16b421f873104c541f683e80faa4bf053c0ba525d83f2482a73bce7b090a39da18fc31f20e5496e1c68389085549662f38476a4af17fc839431f863e) (ReplayFast.packedGroup 6 0x217227ac27b105a02a40cb80290036031c0fa84c919ce0e341c784f5118a035c38280fb0dd61c040d28fb902fe22742fc88de8e0b0e241c68455085e22c227ac82d015207d42648ce709ea21dc4638705114121de05481f50d5e165c7fa8d13112513d61c7838d0bf2065c1c4838d085e13d2427c8a50d1609ec4168ce709920cfc0fa852b0a32149c29088631182226447280a90e0b035c22b817d0e0920ce1c6896c8d1720b4452868b10651cc647486b311c91a2e13d834b068e30dc1c4838f0e6206ec7c2868b109e21dc4669255119d1cc61c4838d071e10cc409868b0e6120ce014801b018e20ca68fcdeb1b260ad46d14d1b871a0e3c5dc4c2f88aa2302419c389071a0e3c2198813106621740548cb7196a32b42408c2e9a27035c22b85a9208d33de41c84d511b933b641c84db119533a61c4838b0d160f32673c5bf07160e34075845099bb3aa42448d50989310ac4574c378312413a618c4d709962382617c389071a10b41c4838d102622a2613c5b3089130968888f1502463bd2610c1fb20d1304e0fd91a09823136c4b44c07802e00540d98194980749bc22f4bfb9a2637fc7aa8df48cb3452c198865897f30c5c7d34bf79e02070a5f9c0a107ed27364e689d3133e41244a94beda4f236e25f4d1dd23352f4e1739178979b12bc2794bc788220ffc6d64bc1880a39125ddc5e708f92ed672a8db70a6636d25d3c36b01c602840f94ba1882600ec1cd4b9d876e14741fb4b9388aa2a825c6c45513a92e0601e839a9487038406d83f2922b290c48a42958bbe0a525bfc03b16f714dc2a590a896e716cc69c4b6f81c211725b5c55716b9292e1828a4a96bb053c8b342938bbe0ad41494b5b9eba04ca47bc8f718652d66101925e96a312d40ca44b38b0e12cc1fa4b4b8146162c1284b47a4ee11f25a0c4191b1d2cfe257847c966f0ac48cb4b318a2a42e2597c03d21852cae80b82ae96331abc86f4b0d825a1bac38081a095f702bc31541c984d6089a07ec117028e05647e440f981f2072407e4aeb8d661d943b388010fd6459431d4abf8d6205fc26a862a9493035c7fd43d796ca0f5c5e74a378a263f0a514c24d01364742258c4b108ed27266248d1a9353464c4d447f98ff233dc66f841119d91e4e67391950f2525b61c48cea9167105c20a8cdc9097045494147f98ff2104c20f8ea68ff33a0420c8e728f5b1a8487b82f48e631464295884b116622a445888b7115615ac2fd860f0e6115c620885708f3b14ec29b853d1d6d1e16209841f1bb51cfe2cc859b15f11c6e8378a370b362c3237fc51d0a2a15da345c5210a3215da343c5230a3615da340c20d2021193e14d82ee8bcb43e46db45e38a9615ba2b8c3911042104c2078cf28527152c16a822f0ae21f4438a87350432003414945cb840e022c36045bb840a462a288c457143d0b5e16b8d21090e347a16bc493091238ba0c6c18d02510a3e17f828f0c8217f416b873f05790b5e3a4875705ad138633086850b9511be266881c888f133c81e4445899e3d6c37f881c87db1edc3d641cb839615b21d3c1910f090c4601f928c83a3176435c860e839713840e581d10d261a3c188868b09fe0e9c82583e11fb619c430984491dd6111430781db03d203947c38aed12e22bfc5808f830782005c2d1903505f2470455343a7888e0c440e884e1039613fc1d386b90c1e184c2a1879d08de12bc27c814115da2c0459f8b370b3628aa1d3c31103a213840e584ff074e19c427c86130d7e2c6c30785190a861e7425783ed063205045768afd160211642ca8941157e021c62943a788de07442709045074e0c4227dc5430c1d072e27084fb03a21a3c34983110bce072c26181e3089e0ee423744fb83a21a3c34983110bce11141f0844789fe2b020e5c1d1062219c434786930bce11141f083ed0a5a14ac34381cb0d0213fc56084f909f6113c2238afd08b2184c4a086bf03fa19fc04383b5063202fc8e1444796022bb428b86930bee111a27dc0e103a20c44338868f0d26179c22283e10a2e17dc34381cb0d0213fc5768b01158213e44a0845915fa111e35e8b2f154d111622484451dd507460e88510875b20048d641ef860647020e8c31109fa13fc57d8b3103de07444b883ad0c1e150c2378ac107c210aa1d6c5e50bce2f420e8c4ff160213ec26d8b19165613fc58084fd15f61a1c0e881cb15fa111c1d68ac0888f2c042fb83e10c9e179c30784470a8644aa0f7c4ff16622c0446a88d709fa2bec18885f70d0e13ec0e881cb03de150c29f8f2315fa16ec56084f916261e7457584590b2a0fb42578941157e038438d45bb89920f84274842f12e2029c223d0411ed107be264896d06222cc430984ff160213f457d85f70d0e183c2f285e703de2b041f085d3098e29240f189c915fa3da440a880f23461d2c3958a8b19d227720f7c3111662183c2f385e5099213f427f8afb09f60fe427c8b130ff2111c75c877b008616ec4a0845915fa16cc2ec926d077607bc227444789fa13fc57d83110bce17943fc83ed0bc62cc458088d511ae13ec5758a290b66111c57e84590b2a250455f871b83fa1c6a59fc311170210642088b4721462daa598c4fd09fe2bec32583110cee2cfc1f08ac108de0e9e2a18eb9074e2cc46184b3fa2fe179c3274b2f965e206c3b58374966f309c2448bfa965f)))) (q (q (q (ReplayFast.packedGroup 6 0x10f41bf852b0a32183c24a843901920e341c78481092e224c2fc8392892f0e241c78f9b02d22174674449587160e3c24a848d090e3a0a24ac38b071e3a142408e86804709540118389071a31221c9c8bb08ce22f2011c8e909ea0e4c277843d06fe14ac28c860f04aa125424b803d02560e3c1c4838d0046323c0ae842f03f60e2c1c78e85087230ac616852703623ac40f98f570ede3ba47de90b31c41008e1c5838f1d0a10e401183891d623d5c3b786c31dd21ea489090b31aae34545b08e20892f10f41c5852b0a32183c1c784951d0a065c1bf82551a9e06f4678808d007605a464780f500aa43d224ac49707270954064838d071e0e4a21ec25501920e341c7843d092a0e4c47484d309eb17ec47644d38a5614643078389071e39e424bc8dd08ce235a24ac43d06fe14ac28c860f04aa0e241c78c37092e125473f8e79094a496c4554495868221f221ec37f0a56146430788e907120e3c2238495092e134c2fd883b2396133c21e8e7489a70e241c78e7f1cf2129441a84db2395125e29585190c1e03244748389114222542fd84cd1cfd125629585190c1e0324474838907160e341c785f90eda228444985fb1cc5111e064838d071e339c279437f8a56146430780c911d20e241c6838f06fe399c73685fb114217e4470843d88ce23621c9c4e90bf222421bfc52b0a32183c1c68dd306fe0e341c7887d090e124c0a08d3c86ff14ac28c860f06fe10f42468392887b0dfc29585190c1e0e341c78e8f09020e4e279843c86ff03241c6838f19cd0956465837f04aa14ac28c860f07260fe406488e907120e341c788990bf213bc476843d0bf60fec73f437f87f203241c6838f06fe22642fc834509e10dfe1bf885d1a36232c46e88c11a42235a21ec389071a0e3c7348e8d090e3a4a1c9c393071a37221c9c0c9071a0e3c673837f10ba0e4a1d6c61f060618da1c9c8dd07a223021bfc833109e040c674425587f2111c26b84971075068e0bf84d315f5032646584ff092a14ac28c80c90c1e0c74474802d004600a4293837f071214841c5838d071e17ec26b81a3055e0eb427a8255045610f41c943ad91a61ab48cf888b102a0c0c1d6443d89fe0fe4064843d09f10e5674c8f9f1cda103466f43939d263aac73f8e871c62388c70785e1022a0e4c1ca854f0b021be221ec389071a070467541a3887a1c2461b81a28e1310f427f849509ae23a42fd83f90d5a032401684f91b261df4452919f11ae20544009073061a215227fc4ff0347068c41c42d785ae38b227fc709186e13fa384c709115d1df60a78347062e415a384c4e909fd11be3e683ed08dd13fe465843d87160e3c27f88e9092a1ab4320852b0a320324307835f071a17ec46b88d311ba11bc233875f1d1e3a143e5843d1632230442e88e4892f132461b8c30892b032447641a3819223b40cb8ced119614ac28c80c90c1e190447486ad0bf6198c407875720f620544008197063a068c24a835306da13d424b8389071e27241468d191f4e345438482d50616210a24bc36d09ea0e241c782f902e618e48398c551a3215949208850892b1ab432085fb0cc6206c3b5849505f20c648b688a4892b17ec35686410cc6203c3ab907b051a0b420d1c52b0a320324307817d0c8223a435685fb1372198c407875720f6206438388150f5604ac0d18497092a069c0fa811502d200ec045820706fe0e2c6378dc700aa460403a4447888e137426c88d0888f22dc26d88a881930324223877d071e3b2442f80290036021c0678fdc8193111c1c78ec9019220e2398d18100f10326223885f115e232c223838f1d920c74474852b005a146401485270712148400d80c90d6a13d4452825510da0d24431823b0c2a051c156887b188a2fb2064c0c9114a111c68d84c90efa05dc416852b0a32149c29088b110c503264658029088e217c00d838f1d920324474852b005a14641a48615028e20b41a491a910f51c264348871042620fa256c61d235e2072223c8dd0e62111c457870911d21ad446584cb10ba23042568df50f7e16b43b5886d1d2e237a384c8af1196132c27a88a510da21744608709185e33da398c44711d20fe40c08389071a10ac21784c9119e029c39886b50c551cc61c68389085613b421780290036229413f80c6888f23943db88dd0e620d7c47484fd0c8a234c4658b190f961d7c46b8467088e0fe4467925a8f9b119c8c647b7915e2394398835f11d2237427e864511a6232c58c87cd09961edc40e88d69beb0d7c47488d3237a232a6c9c38d071e131c58984be9a430e341c7908c985f217461748d38c3a235a27fc4ff09fa234a4b6c0d701aa25b2689c5f9114133de13f882c86c70d741b184f510d9339e2fc8898963316a42d5896d9182339c43648df84fa20b2467c83909da22ba466d0271d2d231631f86b10cc522c6054862a913b079c354478788722e843c3873c909f006c1fc884e90ef14ec8a148678a76095c2cf8f030fe921962a7920890bf139c68d477d871a0e3c3be485d87160e34613470599ee23b227ac4f504f22292345c389071a030c276843289eb1a2c27a883903821c12427c02901951c161c4838d085e33ac45744f5914a1a2c427882d09ea065c014801b018e0e241c6885d01561c1242ecce710be035c43381f507120e3413d886508ae16a458c8705885e) (ReplayFast.packedGroup 6 0x20e4444885981ee082c10982fd1ab920e6107820b00563e9c07b820d10de084c41c887504fe1a1c83881031077329442c8d6c805721e41bb80f704ba0a041418237069e0e2c296802b107611f442e485f8a7639ba42ec20f078a05ac2dd8bed1dfa232241dc01b06ee03dc12e8281050608dc1a783590d7214b428d85d9236e0c6a399c0f70426082c1068d5d1ab20bf43994705841648c41068705107608b442dcca510b3095c6ac485590fe0d0c447425f821e177c12f4851841a35cc1168eee909f48bc62c4843800618aa41fc1f709aa2afc12b900c9077083424c483981ee082c10983011ab920de5c38bbf045e2e5a11bc087046d20d665c8d8104ae37b23b3c1e5113908de3b38861046e082c106924c8f9710543e547878a761e1a290c18b0a4112c62f784b09067192c8cc482d862e2d62327c1510c9d072e0e58bae9057006c12e80f71c01206e2da8f1088c348d423047cd8b0a3c1a3dbc30923f51eae2f390988f2313647f9476d81d247f2396c1f71eb51c7635a91a48937084c44642378ece159443081fd0e5a03dc107820b11d609fc451849b0eca1d8438e872b0f2222fc1308f7d0476084c44b88890eda0d0434c887905ee0c1c11b91de8f233f3c1e18f4c8ecf218439680a7018622b4475859b04b61ca43b3849b04fe228a24dc6b109351cb607b872d0f2208ec4304791868a225a3acc53b0b391cce07b887304762162396c34b01ee09741408345069a0d2c03e887901ee225c45188bf060e0984396872b0eb21d8424d836f0cf63fa2368ce2b1682330a31bc78b216514060a782f68937083c105837105f218dc42944418a021e443e486d109361102377c7330f7d1a2e11d8d588d03083c1058bf88c6f0c047d388888c3315ac2e84375862a083c1058fa68273343c1598d9681ef214c435820f0416083409c85b504ee09ec06981e901ee0dd443088a303f21864377876706de0be418082ef1111186610680fb014e48821bac86b027209f441540f790d604e413e80f7105508de036823681ef21ac09c827b11461eac43586370272082c13e85b5041a09ec13b81e9117e115445680f7114607e4430802700320dd4063883701521a2c2b288e7061a1862332d26b069d1866107820b110a453c30d82f686eb1d94400874310d618dc09c820b0b6a083413d827703d222fc22a88ad01ee228c46483751f120be447388d50d6a18748d6863b11d6159431543758256050443c83070f6e17fc47340f7827221ac105820d04f616d413b806d06ea03dc464437590d6082c106827b114607e443085b504ee034c41b86190dde1d9c340837481ef01b445181f901a6199405380f70dde1d9c3d5ce970d031ad447346678d623a5a332c06d114607e40ed81e301a6199c47586650d623a5c7ea80f68ccf13b431583c90869199645181f910c214b4015820d11d61ac474b87630fce199c33282571afe13a459c81bf11b635f467d848b1189199e47584c9099a070c46d814107160d42332c6b10cca403444b838b11b518ae35c85d8827318ac3408139041a49ec9108860827321ac31586810f56238c31b88bf0b5214a401383f304f2228c333886105f204e23e5c409084233823d5c62b11591a0645688e310d618dc8e24667841648e43408103079233ac33346819bb2082c6d0822f1ac918ae31588e30f961a041bb87aa8f9720ac435863708ae22fa3d5c861004e083400c9221018e06ec1a38879041e1df66c78da10566341a340c28b0c5718ac3d5886b01be1a04352827906d60e2c1aa80c303fa13a43be47b7857e21e23d5c62b09ce21ac06f868100060e2c352827906d60d3c06181fd0efb06245fb81088edb083c1068f728c5721ac13c876d014e030c315870991b61c2441b462b9146238c35b88db0c5620da3b6c86b01be3c7c4358279219d1c2626788c88c5705fc3154705841a008a37cc1f924251b861e2842e8d17082c334d1851875199e106922110b518de07585bf0d010fb61f6881c88df188423745bb8a5a146c30a438b83260e2a2ccc5b904ed14ae00d8201027e3fc484180b90211149e334867b0ccd148615083388a3316fc8f044ff8b122bc227ac0991ff9134e2858b68892f16d43d64447807a111a24ac03d0222111e2a6839c887b1ac480583708727153c2dd438f899e136c582438d83ee07d4490438b841e083432b83388713131c260864b09f10dfe6ce8d9f0872368209cc599027103269208c54805b18843e640298872373a011ccd518d9006e014801b07160e2404383cd0aca008c01680c90d1620e40fb88e911a621541b1c30d229d032619f88a4805b032444c401b8192226400d83450045006e011802910be23a4465836311a620b441c88dd12da235c0bf81f509fa006c44587cd02921b8200dc82d0192226401188e9067e229400d82f9062a21ec2ff92068037008c0648899067e22941a188e90a5600b428c838900360e3c30a814710f60c244e4402391da0e3c46588e90bf6008c29585190c1e03241c6889911ae17e48c888dc84ab119c24f81cd1edd00a612a88ae8047232c0148023088d00a6011843d06fe14ac28c860f04aa23a4014838907160e341c784950872125c1c985fb090e124c45b88c71a9210b48f7903e8727008c29585190c1e125c1c783931d55125e064838d071e1c146768d128727)) (q (ReplayFast.packedGroup 6 0x6043fb80911786079c20e83f90262306c59441318fee2f0c1618bdf0a6e0e040c090e717ce024410281e702620f040b48be116ca41b402c803d022212543b786c1033e02248448b4e911f08bc44748a381222f0c314888e90230c3486047f7914606043fb8811059e3e42408c2c310211fde0c0853f0fee0b3430a48a3899210741618131113f10d4215809921111fde161841d09921fda447c1e713ad208e4478ad68c5308c459342c383ce06041e383c501220844161816b20e2275a161c181078e077c1e281ed0a8605d4161818103be07b40ba82cd0122084435182f71715079e41183c50302208c31484850262079c5b282cf0092051c012809104221a8c0f685430e060bdc2818505078e05ac1dc90710c2a14941fb889f11460b545f18be508722f82451cbd717b210e45ea489f8a0626c423389b2904718a42408b9e9023060420e84c90a7e18543fbc525086a208c21547e19786024434ed0c7186518a65c281818302132434e86950cf10606098862903022bda314c503071e18a426689788c53140c1c7897283cf079c26785030a0a2b820f3c50512d50606098896f0a0624d2098c131114e2f245e7865d0fc104c631487f70992079c0ef81310386439c0c08485091e30344088bf4830306043f0c629083a13240f381df0262070c06180a7032e0fe4282893b15ae2bdc272834b0f862a8c3f08a4917522f2441188110af21d645cf41818992079c0ef8131038618a40c0865b16622b52314c8a9079e0604264869d0d2a140c5338aef094a228c44f8c2d0c5219e432e8af691531fdc2428b85114d228e1e790e71145227606b85a90b2e3d0a3fbc13116c906060988181058e439c166844116ca02440f686a305e62e545db8b99090a0b54543444183da077c1e58174830304c45b28441007a00d445a8181165911065e788a7056204c40cb88a908820f1c4558f630fee3e44160889d104a2f22455c2b1026522a6158853d16b511065e788a7069a2bdc32e8bfc83032c544538341068e0d3420e84c903ce077c09881c30186140c28283c117e22fac49d8aa3152a2b5c5778aed15ee1ac40fc8e9701ae10e421d818108821d82453c4c903ce077c09881c3083a140c5b28491090a123c6168bff21fe11dc88f8425078e2f742ed8c09078a305c60f8c39168a08241c18055178615ec21c8533094e1e0a452c081005d22762ed85dd0bbe3e345ed4131837604c40dd841d09920f1421a4131825604c220ec4c90d3a1a5420e86791139107628192590a0610745628a1b114a2d3445191151792095c5c748a58a06107456285051e7e228e5d484a5176d228621d9000913f140c87790ff24b20f5a44ec41d0a06226e5628acd099a2ada44cc05300aa11fa44bc5f504c1225600990e0912714d45e7441d883a224c20a84091815224e60a83fd1839107628185051e7e440c20e8bfd08422d4a20ec41b083a2d7a12ac8190ebe20543d78254912318848c6488f88ae2bca446c3650d7a49da445c1b71de51b2e29e848d08361974365872091130b041554887884e44da24dc0f70936215a442c64b22b1220e6b882571b2d21be12b8df089ab1354437484d81aa2132424c0d5109120f606a883c91030354429487989d2062443c442d89d202f41f3842c90ff019c59a41c589aa071243ec0ab039d21ee43481c290f307f47b3487580aa3d42439c0e9005d21c605c80bf071521be0bf8f6f20b645b2423c457120d04d62128e650a2a3ae2000c001001a04d23c1c783075d11c608884708e3b035442345558a46155c2aa806b005d071e35a871d0606187c0e3486d812a473a435d085223217e2295c13b0a55156605d810887db1564930431187da00b200dc01b062111ce00d8472874f006c1d348698036408a431c01b24c5218600d90048f2b006c3ca485d8036314a42cc01b2475215600d920c90a3006c7b5483f8036470a41cc01b126120c600d9080905f006c8414829803641da413c01b1fe11cce00d8f2e8e0b006c7b8468b8036335a33fc01b1f51191e00d86468a5f006c766438b80363b2a017c01b005d098600d852e846f3e9465e41a58ad62baa06ac861005703dc12e802b034a035417c837705960b3418a8283046e098405381030cfe084c1c5888d11021ad4340c3710ec61c9c12c467f804e006406780f704160834345820f0416356c67c8d6f18ae00d47aa84911ea610a46b4426181ee03541bb81a50056082c1068261042620ea130c31505f203dc1c5888d11021ad41b887610e56098433f888281ab03dc340821301aa03dc105870504760694015810324621ccc07b825d05060cec1a4889b0b2e227a399c20b01ee1a0410981a51aba0c04182827f114d1c1607b86810426082c1068d588d03083c1058fa7034a00ac106838b1ab2021c428438b81ee08ec43f885506820e2c19d8831110e20fc44041a5805603dc12e8027041a0064140833b068e1a0406381a5042620a443f8831047602a465341a5804e006401580f704ba0a041a380c701ab082c106883a805703dc12e820f004e082c00c802b1f4e20e414080d504261ccc19e80c710b2209c41780a91949035607b820d10de035443f823b1ae60c2c44640d581ee20a406a802700320e2c19e833f110e031c418888f0e0a07d4054817f09aa01b47f181a49073083c105802b1f4e) (ReplayFast.packedGroup 6 0x46c0174b15820a03fc0f94b11997614cc65c4afb83c607a40944aeb8c8e19e2514c47314512b5689c89f113e60c0c5384ac786b245ac1684abf8572377254aca951eed23b630f88ec952b42148894a498c520aaa514c58707ed26e61668b8a9367192c0ca49b18bba0f4a4cec3a707ce02924b6c69506b124e66eb819f196524d66578dc504ae35da498cd7f11ef32dc12b8de891df063c0c5802e91db084c1828ef691d720bc08448e983b6401a473c369029e07ca472c13d028620aa3cdc20101be07ca329c1931eed11461f586530f361142471c315240923867cb842e91bf136c1d848dd905609da46dc26516952366032806103e5235e0f18f3d1d8a16dc2274711824e17cc38848d58a6a3b42469c47b1f4d23462298a1e919f14f47e348cb856e42d2464c72d118f06ac0f948c5918a231c6a7848d1a65231e24084831a75231669a8d52918303ac79c48bf87e60fc42c384c2917b295c19f8a50911b26ac4cc8a7106062672000c001111921fe000887e87db00041f648bb800223ba45bc001174d22d60008be8916300045a348af80023082456c00117a503f600080fc913300045914893800228a2447c001165521de000921890c70004588480d8002218a405c00123b91fde00092768fc30004936473380023afa396c00118011aa60008b1e8d4b00045f746a380023d8234ac0011e3118a600090168c2f0004834450580021cca090c0010241140e000901e80bb000402e44a780023c2223fc001101511060008f8a883b000479543db80023bc208bc001022d0f5e00086a883e700040f943b18d5a4672098c1f724d21cb202cc00124ee44c202bc43900aa4a1c22f40018002015c0b48b648003015c1e580008017143c28683dd00160eba000c131007a2f0c1d883db0ee61f7c0009115083a04c429b8bb1171e2d345e485c91e1500065d4805700020f045d14001976204c401e8bc307620f6c3bc86fd0ede1b0c25380590c5a2df421c8001075d0ec65d8813108222f220f8d06b159507b60e0908883bf153c3894131973e0f1c02bcb2700ae2f0c1df8ba3070601540ef8b6507620f145cf8bb103da2f3c29f8703172a082408a86a3006e04c45de8629169a185c1fc8bc910be0e6c077876f0d8202245b141ed806e01640988bbd0a06121c29e8c0f0c521dd45a687cf037a441c30441df83e20be4590405783e20be40f681df02ea2c9c0f88233094e15940988bbd0256015c5a6911d0c2e2e7c1fc88f70fc218c45e741f182622ef435281f10d2a077c28283d7164e2d342208b9f078a0ee48878bc317462ea45e48bb10212176449c444187ae2d345938b9902d611fc5e183bf1746015422086a38a762f2223fc16b16ca0e4423f4441888218a607a84131cdd0f5e1eb8bb08c2f04c45de850316cd11fe02c8b9f0a6e32245db90e721fe2f3c1de8b9488832ddc02c8c891832439c87f8c1f077a2f621ebc3d7175210760988bbd0a06141489143d782622ef488e841d1786129c5938b9f006e0f5c1fd853707361dbc3b886c30d8e110422b84390ade18a423f4441964e129c3d4847f0c5242445e4441d82622ef488e8b9f164e2e6420e83bf17462f2421c83fb10ee1dbc3618ee90c5a42cc5c48b8f04ca0ddc140441d81de04c45de911d088210745cf444182622ef488e8b9f077e2f240778b2717460ffc02a885e883b2f0c59383d78a6e129c1fd8c3311321dbc89386c30c523b7c23f43d58a2e15da1dec53d115d0b0e2ee86e68123147c30a4059812205ac220888f16ca04445e7848b05860ef41c383d70a0614141ea83cb078e185c5e18b9f17622e242538893007a41b410280590ede1b0438986c3011215e431683f717510f565938b650882223c5e7848b05860ef41eb809105620ddc5b88b89083a081401a805502220e1c0988bbd0a06141436a86df0d861e843608779224211c404483d517520fc45e483f908461c845cf441d877a153c1028b65164e00d402a8441111e2f3c24582c3070e01e43148bc3078a2e7c29e841c877b11044478387179e0b0c5d1847f16ca0efc1e0848b17862c9c44983bd0ede20341dc8b9e877b129c10283bc8c2f02441588bac88830244098862f177902460488b98883b0e743b783bd8e261fdc5e440918c2e10741de8bc3045e02421dec2f908820ef420ec8b5115a046c30b830b056204c45de81bf02622ef428184f309e2051c32d83f9006201248778bb7179e2e7c20e84871f7d185e1588131177a140c30b86a3116a43bc456811b176e2f3c23f81bf02d213c40a38b2707f200c40248055173e01e42439086915b22b45ca46a38c2e0be404883bd0881185e17c86a303da084417a88b102622ef445a867721ce0ac428184f316ca065c0e082b3169a2edc5ca80390bd2185c154854317920c9c5cf8b8f0912095c89248b5979e0ae45b248b182622ef417c86a303da084417a83bd115a0ac42818b950236414475e8327037e2d345c784f317920cfc12b9138877b04c41de48af856e42f2149c631052522b615a8bce91570d2c14548a9a22e0fda453c2d30555228e01e8b5a911f140c1eb90dd176d0b0e2ee85df05862eda3fbc57b0afa2ea488a8b8e883b176c2ee8ac7176d0b0e87f8b9483cf14dc01e839e83032cbc77f4131830204c40b987f7114504c60c087f701222f0c44782c317be))) (q (q (ReplayFast.packedGroup 6 0x4142eb85d504fe040c04c85c314521a8c7428e811cd339a41754e87818200ba742c099017e030c0d78e65162a1494741c52f1b253a062a7853b070208141aa834f0cb616743ed87e30e261ddc2ed8f570062364c8f58315107d1b8e05986d91dce040c1df86e29ceb040c62b4e73937213ca734c1e10316064c8f6802f01823cfa175cb1506720bac5cc4bc78182384a36cc2e504fa2d2c5e382e50db239a41df827d1696170c0778e6d1b56357c7338dac9cdb349c077885e9cd309f45a585c301de315c6318e67077e31823ccc7710f32118a733c62d08722d12722c8e71b250b9605980ef020631946d7853b1c8a0fe4202841b1b92375c04c81c1019e011468383bf014e044c04c84b30d4635940298daf020603bc7e78e6507e2149425784b51baa2c5424490c91b260b9491c4e459aca014c42f4e3190ca0b4c6c94e1381760e2a371cc6118ca316462b86e318c52ece2c086e2966b2ecc36a49b986b20d541608c448f0f14ec246865d249d1b8e047843921a618b2198c211170e346c89f8331085619bc1aa46d9820602ca24dce3f198a095c70940b38f0e175c2ea827d01de48840438f310166080408480dd1fca0efc49a849b078a179224dc02300aa0b4c01b849b00ea0c5436f87791eae38bc73786d90a7a1f846f846d9966a39ba24dc023006e015442d807723ca1b5438a88651ad902ce3c380870046488413f827d0aca03bc7bd83bf126a01541e285e5006e01d436f87791eae02cc8ad8e6f0a7a26e46f840b3a442008c01b805501de01d436f87791eae1b6437186d50e2a080408480dd01b6477c24c8fab246222346c18cbb1ada335c04587850166126c43292010e3938be20984111975216e24c8023045a216c9184ba786d209845d7862923751e1e13e8b4b16de175c2e180ef174e0da404391df0402042444980dd1f7a10745b0851d0a4a0edc37083c519d6273c3c39231062a05ac16f902d23ea296a3c3c7871a4e217c6d78dad001236aa3cfc3830725002621c845f0f2e1e7c77486df001201d2716c5df1bb91e1e62f8c6318ca30ec3c38c609c5738ac6ed8cbb08023742715ce2b07fe1064658473d88721cf43c4845e9c57376c659840d1b912e9e0438f310aea15cc10685d70baa09f41008ba702122f847de85251b253886735921a9c37027c0174a4b846620d24f4ccb904ae36024e5c88d14e20c3452549bb9376272c18189e8974f093c28e858907ae2e9c1274e01a40a30da6fad1b92291364e2a986269b0f080466b8faa9ab708740174d5987f23d126abcee300f5354e4058b6c9a9f2ebc1794d49975e3ffa69fc3cb11d134f65b68159101534ee04f913a9a6b0c9c15485250c21339e7c9925f19cd060624981809a6716341304c9b86b2326c1aa4d2983fa0d52690c09f04a5346e0fe81af017e1aa45ac4d198d4a3cda689cfe5005e305c2904cf78d6618ea676c6ad161133a606080bb10b9195629e92231be1194619c86510ca90e3e83a838f15dd339e2ab873299c3012c4174cd7828620fa436c04510d9330e14c835499470b04165812897c30d9c1eb841d17c1328676e882498a71a646294b8f971e224a603c331096e301a64dc2c1067132663188e1a991f1484417432f8b120cba629c58d175d312608f8a48988b195c8ab4c39885e10d41f284f2986f202c0674c31831607cc08f8338853f02ec061802f06aa062c14f42dd85ba0aaa45ac1af101622d400980ca985f21fc1db432f865e093a616c7f71f0530ae0b8816b0385308619c835493cf295c2fe8aac936f26dc17f89e6983f00940764c1d8fc218542898626983723641114c1983fa070a60bc69906560bda60ac4410e65204e45f8812979b187c0f7466f8cde2f32606cbaf07ad302e34c832b05e530261a882a31f1d3006030822897ff0d54001834e97fb36a46c382b719fd2fe628f8f829713097407b81af017e2e225fbc3151ffd2fd6220822897e307d44834bef85c60f5a5f5c4931a192fa65f48db3092236e25f4c48f092637aa5f3c48f11892f9646284931f352f8e094802e853f0a7c19c4be18ca209825efc4cd15512c3e58780788cab19541304bdd84061cb25edc51d174d2f6621784e922252f5e257911297ab12242498cf097a71fdc090c1211f052f3e64c8ca3090e32725e6c67507ad101e2038d3e97933264650840519352f0e19681af06a92efe27c8bcd085d2ef65de848f092239025dece3b0926396a5dbc48d1a512ec66948e5b0916394a5d7c6250c4609825d6c25d01ee0dac123832d071607ca5d4c473098b0e9c26245878b0e0f5a5d3c5250c4d2e8e6f48df1173f12446874b9987ae0ce43148626923747fc48d4b95865a0d3a5c7c32d03e52e261b5838b0f352e160ed81e911ca05d25bec09b01d92dde01d8b3096cf05640b281f296cb16846754b63812a031a5adc09907e6033c28e8f3d16b52d7e04a91a696b708445c381f30a5e1cca5acc22910d214bc0f94b558a76104460187f48a0f00dc029850696a714342b74abf957e341a5a7c0970b163ddc43583f68a0f01dc89386d50a0e43aa5a6c439168f1ea45a2cb5508bd2d0653e83cc967314f46f84b358a7a40b46f84b318a6e42a2597c16d02b6202a596c16d1657056c0f94b2980a6152c86b4b2782ba05bc0f94b238c520982590c80b01952c7e43481f29633) (ReplayFast.packedGroup 6 0x1b6638e802b10ae46d418188408c5f053c0f08c1b00ee02641c543af835e0ca41aa4393812e083408280ff079a011c1c58b8e80ef318c63283ff00ed0856446883f071647b202bc6b90d2e1a3c7e7800f04fe09f42e180ef010e477c7ee8057042a0e4c6f689352442008c2a48cbb1b0600cc3de8dd1193607f4354810901b60ebc12187d71c0a0b6c36c8226848714c429a8df1059a090c7d843af8d1e3f7435c800f04fe326c6f68b35185618bc29a8df0872737145a580ef1bda32ec6ed8c6d1ba2152402a840108722d141d7421580ae021c7ee91df001e09f413f8fcf0d1e1a5c35c85c301de0e4c49a92210046326c1c181fd0d52042443c8b11194e32e4103857d0a922cd4169878918820b6c19c8ca906a20ac416582cd192a32f485a85df04292cd60118fdd0d2e003c13e85c301de1b5c9268d5690f303bc06d8c9b04ae1cdc20c8c410e7a1b5c1138d7905b61b6628e83f70672290c1a882cb10f10e4e7ee869701de0e4c6578dc318c214cc0198b290db23582594c23116511b6636c86d78402306a1c9cfdd23be1a5c36b8392947f0ffc5a646d78d2e1a4436b48ad908a11a401986e288d337642348dce908b318c2348c648daf1b5c17b86d98402239c760809b17490e4e5a58fdd01de0c6c1008c1b072638ac91985070e7a399c65245079fa2318a1c9c0ef07262c446528c3b1972153c6ab439385622d2c8ef80ef0dae0b2c1668ebb0726106439e8c631ac6373c2998b2880af021c8ef800f04fa1a4435c85c301de141c6d380571bda24d40118a4b0db20bcc65d80330fae14c429a89051be11ef620083308f330124417405781de369c5a58ddb1b8a37446f68cbb18da1004019823300ad141e043823d001e09f413f86910d2e1ae42e180ef0a0e24d4011849914961cdc5888cb90f1315246ab473784ae00cc6c086e38a661f5a36cc00f0932008c5258fdd23be1ae4347827f111a3eb490282c51841141e7ee91df01de08345a585070dae0bcc1008fad0212306c024809b01ba41c441f888c8daf0c9c69488928a0f36847358cab0a0e3672362c07f1062142e477835487270e0c6ec8dc91a0e363c6ee85330a9215ec04680390bbe043c12f8393063a359444982e12159141e39e8d9e88d3106439e445f8822217a11ec00f047908fe289851f0c1d08f604383cc82330fdc25a843481ab34ec0f940b381420e9c1fb407781de31946308c631cce39d2039c41118063d5a007c3bf00e615d42b980b30b8603bc7e7810301fe09f42ea85d7020a376c5e28c6d1b8a015403b820b1ef63f941698013003a007c46c800f1ba212cc5ad8a2901aa36dc1fc80c30d4637a401b82e9175e365c1f2819500b20c746f18481022a178436c8398801f002c1fc83fd16be37a2005c43905a62f1422f87970d861cd477483af001642cc2858d8307ba424c456800f063a0a5c6cb407780e602cc5e28ddb020a03fc7e785750ae601dc1fc81191ba202643de8e6507e21a8c29285290dc6011c6db840f1bd20354722411987f215d41fd909d1b6d01de1e280b300e609f407785c31bb637146b68e671ba22d2c6c18099020631b45e285d70baa36dc01b823f0182109c03b802b1c262c548f6802f024a04647c28799073101de01b820500aa0e0c5e280770a0e449c36a86df0dae08f429e86c30ef21b146f88f210732042c23487e11f06378a11fc0730166040c6368db7006e09f407785c31bb637146b68e671ba22d2c6c18099040a01541c18bc50bae17547e785750ae61ef473283f10d4614942948e690dc60114687873724621e2425a84b91f0a378c1cc81110ede1b0411f823d147d1e2607f88988e6f141c11d89bc8dc7033c741818916290cc621c845f0f1242ca039c073066209f48a94331878a0cc2259c20b084a2d6a198c07304fa3f94030806500263f3c1088b87041602cc0828b1506620fe45ad8b5f22590cc60598073096609f47f2806504222e1c58a81051fde018400f801d009a004c7bd82d30ae63f3c10585750b8603bc1988b5b1452109c06186a305c60ba45d786230af20f9423e8195063a1b8c42f8db31b1236c408a85e1052e1cdc3ef8ce901fa0b3c9118db90cba1672371c84518b6319c634853b090204542f083970db33e7414b4331816609f47f2806504222e1c58a85d70baa018400e80130ae609fc7bd820b0aea314c1988766896701cc0598211170e09f40828b6121260cb446c43d988be1e241ec4073878a01ca172c3ff1ccd01ce05980a705ca1b6408986e300da01cc1fc841508220ffc6d98dad077e02640e080cf008a485c25986a3020a175c2ea827f0ae63f3c7328e690a4a0d3c7768d9280e70efc0394005800a0a5a06ac099084e12d41f8407381660b9436c8fcf1cda35d46af8dab176636b404c80d5016639b417286d91aea357c6d58bb31b5a02642a786e300da349c7e780ef0b86175c2ea827f014e044c2ba857314521a8c7348e851d020d3c32d8e311e920b1c16782cd1b1234047a58d9b05aa2cd40394e319abe153c1c1857d040e16743ed87150e26176c6c98e31062a3d2a736ce6d0dc53a0674283549cd3026473446e385ca02cc42284110dc521160818c5e8dc702cc36c82e50dc60efc0818c590afa026473a80a7022615d42b98fcf18c23a0406ac529041e03dc06a83f7047631144224e819f9e)) (q (ReplayFast.packedGroup 6 0x4d4081821504fa00148a9827f0b86019c5b985d90d720ee40a7815f020a03bc14a86d90f790a565da8c5d1aba366c14a8da485231a5c35385d8848b003c09a810501fe09f4002915304fe18ac4218bff1bea0c6a05bd07118ba39d4635854b1376164462d80b718cd08f60078135020a03fc081827d047a0012121c067076d08f6578851d012e40cc84d8b8f00ce0ee48e94135847a080409a800f042a09f4002915304fe170c0778ded010e477c7988fdd1c0a008c7a7810910fe01ec06d86df0fb209141db8b730a8e17642b7868f0d72090a122c2011d1612647d586d919ae223211ec201000a09f45a58b6f010e01da10ac6911d9d01de7ee8f3100ee042209ac135010e3f742d986a7000a080443f8d38826b003c13e800522a6170c07785d90d2e021c7ee8135188233544f485331e9e08046ab887f0a8e0eda09ac087001e176434b827d000a2d2c5b783b916963f748a9842f19d6002c100889900ef21fc7de80578a3a0eda005d071139d002614c8338800b00146e2800f0016040c00280090bb209f48d981050b5e1a9c7e785c301de08f402381351b0631b46f685491bb6374421c833107fa1ea41fc8de90d862d7c85187d11be214d42b78e0511b2345a002c00f0012176413e800b2366041407f81030b621a9c7e7827f0b8603bc02b8c611b8601dc10582112492345c16981530026013400e88d902ee36f46bb82071a3644fc5ff831d0652064c6c58b3d1b760e140478215048a0b8439a800505210b861fc845e85230ca46c5831d020a03fc39a86c10522043c15888c91a0509162ed85df0cfe150c6e342159b76023c1c283f90afa081c6de85331b5610ac01b8b55186613243b787731dca3ba436087df048a429c08a859d1efa1bbc7b74077801e002c02b8dc30a66040c63085c301de35842a582e080af003c00581030012176413e91b3020a03fc2d885af0d4e1a6c3508fcf04fe170c07780570416492468b81530026007400f88d900ee085411e81351a3644fc5ff83f90652064c8dd82e5147e35e46c6839308bf1e5c23143938a920e0c37385db0bc211f46e542e58a920e0c6bd8d8f05ca3b9c29987db0b3a196c38e42e58dce176c2f0847d1ba9085610586a701de319468d8bff03262cf443c40778b86003c13e827f1f9e00242ec85af0016040c02b86a7020a345c46c801d2492054c8d980ff0b6231ac6ec820b0d4e03bc10a8d1b167a064c5ff405781de015c2998549079a04d403b82e11aca28fc6b142e18462355a02bd1b301de31ac6ec8057026a085642b8dce826b1094732405798d601546ec80ef08be36d2005c0571b8a003c04380571fba477c00485d90d4e1a6c13f827d0b8603bc00592491a2e007435491d5004637b465d803317fe0ce416d82990546369c1ac881b149614c43eb400b870638146f6800b0046015465d8d6d1b0600cc9408b290daa14d438a85cb1be21d4408590d105a6378c08a81111b2e3b1c687400b9696376c65d8dd10802002a02bc087001e00242ec827d0b8603bc09a893523aa007468b8dc3195e14cc63080571ac104d6007827d001217640438fdd0d4e04d468b820111b104d61c185c3001e09f404380ef026a2d2c011922113d231042a486e320721cdc6528ebb0fa2329c38a86e70ea2176c1698f87196a17742f08cbd1d8e32a209ac135194a32cc1728cb0826b22b42348845246628fc283405780662ca2005cd6d1cce3742004cfcf001e09fc13e85c30d1e1a5c35c8057020600246e280ef001631b41e681351bda376c0778d83042a011c29487891ba200ac19884b307f20a7e89f8b14826b37b42a48ddb1b4e360c11982150ade1f4409a86c31fb1085602385311d721dec6e883f90661002e08280ff01de083404b8b4b15e2424c28e8c6d00aa0f34023838b162a185c0c580cf005e0fe48f682251bb6002c6e84009801e015c08186b90d2e1a3c3488fcf04fe09f42e1800904290a5601b8b28842b0e4c0778c61079a011c6bb8dc3040e14cc10a8adf0a52340c6dd8035070a023c5948d6104160b8458a81af075e44fc1ac83551b160a7c15882cd063a043c0268dc70d921ce414a42159b8614cc023810501de367436c82331082202c58a83af05e6085411285471aad00262e1800f04fa09fc7e786910d1e1a5c35c805702060e4c0778383001218bc56f852916223b9c38e88571b9e34142998549006a1f5c01584b3162a06bc1d7835906aa363415882cd063a097c6e9471d81de2b7c6ec8d070a6600d43eb802b09662c540d783af06b20d5415882cd063a1c72588cc6510f3316436b8c628a53011c212913f1cca2c5429484b28e3b0e0c6ec85330a923b9c6838ddd04be363a36bc3ff066118be007805702060f32259c1e110e2326a170c1e105c21b5a004c39301de18bc1e680470e3a12cc58a8857035e44fc1d78c2906aa10a46228dcd0e12002242bc3ff066210e45a38d808013011c02a80ef035e44fc1d78c2906b20d541fc82f3188a3b9c158829f063a062c8f68225001211e42a38dcf1b1a372c29980b6896703bc07f81050e3a011c4208da50a661e2483884b306fe367c1ff8b469083041436c814f0f7b078460d907102b233a44dd859b14ed1c766ec8da10a6615241198d568c5f041407783cd008e316462e8c650db218bc58a81af227e30a41fc833118c5) (q (ReplayFast.packedGroup 6 0xefc08083430f2a07bc8f681751b0e0a5406d9239246207cc5cd8411143507be2eb85d503d605640a586a3111e364c083c7e105a104061df820104fa3dec002883d04fe04048f6920502ea361c1aa829501b60d9c5b341018ae615d42eb85d5000a20f413f81eb02b2477c438839306aa0b4418f8b2281073d2c63c407f80fe07bc03f8843000a20f413f81070202020c12141ef908609fc10a814f11c618ba03fc4691086016403f843d000a09fc37381ee88d3016403f843d04fa001410082e1131d1106289877a887b001441e827f0202010c21e42e1a0e220dc1118c1b00260b8203fc07f00b209f400283cd22a6044a21ec8430d8a10f203fc29102ba020c03f8101020e001441e827f03e61e24362883117fe18aa21ec291164d104e434850a822741c44c7407d82ea21c48ef405980b2001413f8113063601f41a7864d06ce05ac0af86b905f209f42208565078a1a8c30d862305be40b433c843d13f2286c2788bed2312064c62283fb0822104c58a8b4b19c9110602c800504fe044c18d807d069e057c0b982010d720be413e85d91e4616bc2d887cd088212cc23489f88967421423d8c4488830d3c32687cd0a4219dc4fc8441110a11a2220c7cd06ce13c41d78193103e46e41f986568427084c0e343a58422089411ecb870881044e02c8343062a0b340af8173040201f435c8005107a09fc08983c50aea15cc3ca823d074a19e221ec4e713f210f450891fb12b511a6508895b145a04c4510443d942625745128131145d1076084879908690e9626480a71422256c51984b31419044e421805880fb0164002883d04fe0d341a2831b06d2053c089816b053e07f47ef84ed00fa07f435c827f000a3f7c08484c909d6036c50d83f119d60f142ec85a7142228cc5068a1f145a28ac35a91e8863f1474292862708390a7e0d78b14822708040808831165501de2ec8f2316790166002883d04fe09f402c8087078a057c0b5821505223fe403b83a3022618bc0f7ca35142228cc5158a051442256c30e81ee822708040618fdd02121aa406d882f02260c541a88521054210f2089c2f90636044c508407780b2021c1e28291042a057c100827f04fa001403b862f063e011c14f431f89f23f7460d8a21143628d44c784d722e901de02c83b91f9e0f147fc8291042a057c1008005107a09fc13e8077062a0d440c386170d52036c1d2831f064e10f65d282f6863f3fe417c883d181219fc2ec8a35142228cc5158a210d5617ec18f43a58a2a0e947de8c8e80ef0be418d834113de287c2d6807682271b641a084c9146a28cc5108a0d0bf6190421e4077946a28444f7898f1456281450686b104261d32033c4cd14590166002883d04fe09f402c835906a207f41b381870636021c0a788e7162a2b8c35480db0a56019c1e685d50bae15d42b9804b17c2344c3118b4b11c21ea2033c005107a0efc03b8ff90a42338202cc00504fe09f4165808700ce17542eb85750ae608040af8315047a029c07f811311322e3c0d789b900b213cc7c28a20847b175c2ea82cb000a20f40258fdd1e6204244178ca30fee11dc6c984730d45019e16680870596001413f827d05223fe41e691530402057c03380dd08d204245c780c30d2d019e0af8201079a454c16682cb107a08f407f8b1500ce06bc34bc9b910ee13cc2c880c9144108f60af82010596012c7ee86971e9a042403b882f0a3e036c11e8ca3185642fc23b84e90f5333ac50d47979bee08c463c478991de2c9a39bc3a7098102960f080a50a5d1c76874884a8d2f080434b46ef852a2d9a32bc65714b91b9e06191df24091b8e67491df1f551b660618fdd18311b260d7887116291b061558fb08d4f12445d846979fba3cc47a68c2e8c5f0d641aa829985322fda2c8cf8513ad08f61aa8339041e08f41ac4529958a2adc26789688a0f271c4f189c112aa12ce35a921c88d3004c170887e88c70f341f691d288bf21548ef43af844e004c17088d880130d641aa8c0b00110e4e3f0860e85cb13744aa42e1a27e3f7214ac86d1fb90a4e1178d5e84bf490c7258413199909162da90f684871b14473423d9936361a09ac36703e502de4d589ca801f01143964005801e04d407f8291047a0014015c1af11310016007827f000a04d408180ff005609f48a98e05020a0a4403380b7047a2b7c1ac89b9059a13cc5d189d6847b003c13e8005026a454c081802b1c0a085413f8e8b0fe2369a05bc00f04fa001409a80ff020a0a440339153020600ac702821504fe1ae479185d90b62000c1218b15035e0914745888d1b4d019e04b8af1171e40cc28e8242805700ac1dc8004805704d4007829100ce2c540d78105101608f407f810304fa00148a9827f0b8603bc5da82e1075e0d641aa8c4505620c740c580b715be0b3427988771f0a275c12f802b246645d4149841501822ada149d13f005e0fe4026885f1a0200d46af8b291b69097e73a8c6b18be31642a583810afa316c621825f18dd02de09a800f0522019c58a81af04fe0b841aa831d06b20ac411e83af188a085413e800522a60bdc5da810501fe040c2e180ef20e23eac14a886d059e0fe443b80b71e8a357c6dc8d89052636d2170c135001e0a440338b15035e08f4081821504fa00148a9827f0b8603bc35c82450bb23a2c838829500062232033c00f0522) (ReplayFast.packedGroup 6 0x48c420c8c5d1b3e367407a873c96c313cc21580cc8f2f1e5c71e4599849216621f6c3d707da189a5afc01d032a23625adcbaf05e12d56140828b01be09da437ccbd10de36125a6c22d1ad12d1e01b8074968b14dc29d8e5c967f34ac71e8e5f077a38a259ece411a463d547134b399a5a347412b8c96966b385c63a82311be52cae6678c3f046232fa591c1ff051507162cb86af03892c4613d915295cb0d2c3094ae384d24752525ca4b00452b7e46c8fe4916706b446c428386ca0a0a20bc11f0559097e20b825f1c6d0dae22c891c85070dac140c283050120867bb844c8ae320842b888b2959311645724ac58926377255fcb93124122ce4598e7d0832336a54fcefd247d1666415859894ef2c244a7845715d1294e57a8af3147f15ac4eb47918f2225ba517c45315ad10062008e90881b37242068dda945b38b46c74a2ba42a3bf46d78dab176636b2509cdd5090e3772506c2811fce0a2a141c005050527f64f58276937b45744de49eb9c2234e24f4ce1b03e501de03b842e837306e40d981f293b30e9c26349d3836e06bc0f948c58d42314a362c02f023f047c36246958856113c5f9452b8a56231424886948b4b16946c244079792101c206841f1a6127466828dd3056e36324e5c58707dd27166028525167d04d68f885e90247048c08f81350551270e2c383f4937b36bc3c28cb284271aec10949bba37e1f822c3c5830b0d26be2578478935b29bc93f891c87ff10641ff8ce2930f0da4606497ba0ca20c24b6c3430d7d238628e85150a4a23824aec6251fd9238e66182d0919b24a45598457159122b62178bd7086922365ed83d687ab147c1ea484793c2211c4ea48399072113a43cc69b089d21b65d786e690cf0bc4311860e90c31fb476d90a684ab133412a449589121252420c41f108120360fd880c83d707ac624485f81722e221d6c6b507590ebe2f883ae8b6f1acc67644518b6e114242bc14f11c5215625784230a2a0fd4012851708f908f6108823c908b07d44664843860a49f2420c57d10cd1c961c28724905346d4414483f89ae25e241ec66512dd20de84580ec90630fe45b246c99e063c2a1fdc3fb08222f021fdce4907f6393a21ec4110879103e20786c8905f35b49148cf88b5b22042d64811902229e41828aa4903f0c54745481b957e36823ebce371a4a124c7284119823210ba3e6cceb14ed1ef654e84d715451ede17991b50a5d1ea66a7820b05dd1e6e3cd87a9061209f44e847a993860c2c54f479b933e09f45294695890a2f9c73c440f8d2a103c20a8e3e8f3314743c4c01d044d1d367c384c68dcf46d443046959c9e38dc20d8e4a882f097c34a841719891b8e4ec89af13891b662028e468d93396471d84111c951b1609181f28d2f267c4e989ad137a0a3c4e8469584be38ea332c4d909ba2bda32bc9b513ca269c4f1828f1381162629285891b260f5a2d6c67f1a65156630e863a8a573e6c5f28fb51189142e5ae820111b21e6c11344698b6a492220ec2d106860aba1f8c30b04fa284a1d7c32b05510c3e05083f0860f236411342eb8aea0982170c0b9017e00ba14ac7e1205909fe8a983cc84fb0c1c1868a708427192c1eb41fd83fa030c08441018c3a1ad48a6837080cb1ad41b84059828604f40174007808e10a45af400580b209fc002800700ca260c4be89910d6a0c241b887650ec22004395810104261594897863b12fe186c745421380b20194002899104fe260c003897d06121ad41b887610e560404109897f042a3a2a109c00504fe260c18486b506e21d9440083ad0bfe2622080c00504fa04044bd4065800e0164002883d04fe09f42e18065010e0c3c100821307f21b8c20e83590cb60b8408480dd1fca48c42848a330fc61ddc14a830b061a27ca170c20101fe03043964295878a0b82109c20100b2001c0328087061e1594002883d04fe09f4109814f24be0a541e286ef162a036c06e88271fca48e49188e8b0c3644344fa8a0f143a1edc4ac421380b2001c0328087061e175c2ea8565000a20f413f827d1ef62b54918821301fe1b241ac834f0d2a19342a986ef1f260bac18f8af0842748e4655841913d6283c50e821313fd0b8665592312472020c01d8f568547239c8b78fa680cb001c02c8005107a09fc13e8201010e20dc83882e100ca1b8c0a783af0c561a8468b841d1ffe23645ff82a322dd0ebe1ac83510a56037445742e1a0e220dc1008005107a09fc13e82e1075e053c92f85130a3a147c2d88625044214ac6a7896d1585019613f827d04464924032862b06b20d440c386a888bf19941ac441d8402030c0df813b08390c3e5c3830f172d0c0668b85d883df0b1492f4007800e00144c741018422454c7be8fcf130d01fe4fe8a130602281a003c07f078a01fc2b985750bae17541588059000a20f413e85c301de021c08082d3174e15e429281ef07f2117c37182cf058a3e1c1778fe5009a11a4911859f0fb61f8c39a86dd0eee001c42f839718ce121c63740078a1601d46dc80071b11142e643884b18ed11a66db8c6d167239ba21ec53b2496167a121c7e30eee1fd462e41ef82020da4043807f0ae6016413e8201029e497c1d782c505dd0406043807f00b2001441e827d1ef6040410086e3077e05640a1813d23da20bc2ac883e820309f403f8f7b010e0164002883d0402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d442d80371e361b7c3bc8bc9073510b62c49019171d0c7e2cf85d70baa0d9400082950406020c13d8175029630b418f833f1726247c3f1431f8baa0d942eb820302ea052c61680051102167c000804b07160efc474844f1f260a54041831f085a30bc4c6898e885b0d94002883101462234493879309f20e2429588f515b10c7e2ea83650bae080c0ba814b185a22042cf800100960e2c14a85750ae6020c18f833d111a10b42fc86d908dd17e642d89a7166e21ba2cfc20306ca001469e85d70baa0d940008295077e080c2ba8573010609ec2b28005110205d40a58c2d0b3e0d2c3ca833f019a3c5c5c983f9084e17e23f1c98f0db325fc5cd45f98bf2275c5158d148bf348c44bf9223105e0c2c17e8a888b3f0d941018175029630b413d80050b3e44dc29589d7187a210a2cfc881063e07be06280bd07150006101800103de3e9a000c5d70baa0d941a4833b068e020c13d80051726000427c80cd0ae230cc4934001840609ec2eb85d506760d945c983490f4a0d1c04180050b860fe42fc80010c521f8c48f898f246248e46159223106e48542be90e30db2167a41bc9ed106e329407a8c56923f216c4c089d6906f24f4182891e8fc70b4439ec1590703202c81f4083840615d41c080831f4e3a2c92f86230e06046c1628f1d23061f8a041c38104f60d942eb85d5000a170c041865b06960cfc0668b930e1f126439e4083870215d41b285d70baa00141c980830fc644dc207870e8fc73344387c7931b51020e1b285d70baa0e0413d8005068e0cec0668b9301050e0610183650bae17543878349067e0e047d3925f0236218a1c0c5c30e1e196c1a4834b0e7a175c1b282030baa0a544428b8d000a22043ca8f170d460cfc1df827b1726364c24c9105084e112441b8381001e27221c0c5250bb6170c1c089d68e1f15d42b9820304f6175c2ea88810e1e3e9c745925f174e17b408d82c51e3a2b0c19e8c388e1f0d942eb85750baa0e4c10185731102170c387831f067a22343f184350376031405e838b02e91f8e1fc81c109d2318c24c824308dd17e62ba85730bae22044f986e116c210aa18fc27b06ca00144408357063e2f841308699000218a42fc84f3086a10ac5de8099173240fc7c945f9988a2d2c2fc470f86ca175c2ba85d50726080c2b9827b000a22041a3833b17261c3c13080010c521f8c21a842b220a026466b82d08fc70d1c00289ff09e61f8c041c5c30932263c0418cab246235cc4208c5c8fc7109c16884c7012a40fa387c5d71102149461c89f30e1d1dde523823b152d167e65d92230b3e1f8c3bb8cad0fea30ea4c6c85b12fe30f450a498b9db23c2a4bfc97f139126062f2886f090e2e8a4bfcc55045a3452237c97f132626044c4898d08de262a421cabb157a290453f86ad108530360028a0c92a73ccc20149039e463032478c8f112a602a44814bbd95e22d2c219472198921c825dbcbbd1a462edc6974c3f987e333a5d0c88522252cd604e83f48d93170c6368c7718322cac3cb8b350a761b245d04b7f800a170c6368b7f120531de00285c318e331b45bf8906814b07a40524b7f98f630fc07a8c7916fe31c261fcc3f198a00dc63b8cbe98f7320407a8cce98ef152c6678b3119892dce71d8e5718fe2dcc6fd42e58b360b9467949cb87f208542b88ceb1e46272c25a84d298eb397c6ff8231190931b663d8e4d1c6e37e45bf8cca981b17642d7842f181a028408c4c0d8522134a5eccbd908691b667818ba08807100c606841b0db121fe43f802e880738fc72c84031c912dce01b8b7a89a717641e6887f16e50cd61248987175e0cd4178443d8736134c59842438486465421e4c639cc238647208c851082334a21ed231087a15f46b94c61a4623c146154c499e061d6261ed231247210446154c3390b626f44e74c2f90b648844b3c967139d20be4178c4318be32246334c2b9e96317a5b4d231010648e42088b69006e31725b0c005226e109c0e0870e8e7b30ac4c7470f800a22042d6847316c10e0691880830e7a48e4911838115e210441cb8d730eee081c2be870f1b3a153c6ae4c2ba462020c91c841104852da69188083247214ec5b48f569843078c0354c1d9efe15ba60ccc831bfa08c472e4c0d9c76102471a4b8d8fee11da3d2c7e10f49285e55f8a9c89eb0fe427a8cd1037a103a27ac3fb09ea3342504c9e3138e0c244d349ff8ae615d4440879508e613ca4b3cb8d120d0fee1fd8e3f248e38da121d2310106142429d824292b3007c5af407f80fe48f2222c90f142e256450c8a1513ea28240fa8444924f28744c2830513fd23d649380af015a23d2493c9670152249a605c23d060d30264da89e305fe269a602c7e107d9300e3368bff983a0f5a5f9c6bd1e45223613d86bd067a0cbc12791c911192f5e2a190a0979314f44374bc5a442263a5e0c21d05012ec64c8897f05fe25f25d2c37b065e0f5a4f9c2611b26161a1f8c27d07e227ca5d1cd7d196a095c6f14b9b94020bf44fb424b849609da503c30b05fa281a5cbc59715ed1cf642d8b4b0e792e4e2c4824e971312944304b6f889e03a47f2443da46248e421e808296cb06ec06648f1815e02b447845bf8b7e03ac13b4b2b965630f4119822d19811e6613282810676093c3cc824c9497292c24c482f845a3d2c6b38cf9022220ba39eccab2472) (ReplayFast.packedGroup 6 0xcac1eb488d81ca113a43fc367054d21ce2ae902490cb2564113485b89660d4a421c93b129e13344a2483d95ea25dc26d8b0a906f3c4c3968c1f028d20c601b803d18851c664dd86148a531c6429440e9889611240748d1688a7114c466482f8422088c5c388b31e25114e564893708a6252a408cb17139d039607288728fc7047c44745018a020c6a3e6c9a114c628ec53487cd149917d643b85f48ea331547d987511a291f3635988ec8f27329c07a8c58866f07cc19b84168f2326644cf899b13462694265831089eb1e4427a87928f2f1fdc7c34793a4ea36e23c8cdeb24e636ca327c64f14b514a63c885288e4345ec54e45cd8ad6173238cc529099613644b9470f97be2aba371c979099a25ca364c83d156d193e2658a6c8a0f31bc6f782311add13d624684811bc9134e38c8864886f32c48538ca687e300ec6594399951e2244580436b92ea23e422b896a8247048c1554309a0ca29f42df430394b60dac53742ff987608cc65c424b87e2092a17dc8271f110a46112823d0c9a0a42172c5130a3a147c5618d48852308445c382250446306c11e801d003e26ca12fc2331bcd06ae4b780a91275035623984c680172cdc4d48a7080030004172800b06960e62039c2ff06060c2417d8a888017097c005807300020b940fd813b027e06ac002829102b22c8406a829103f61af40d684d284bf0b940058141027e04ec03981fb000200140d5843704be2cec20144378c261e4c63a8e611c82397c6ff8c850a66076e01b8053218906ae4408291079a10d40d580bd10fd002e00582e503f63e4c0ee925f086e0b940fd800109a6076c237c6bd050110de172834703f6497c387400b91020b947c481fb00e63e4c0e181ef0002103c005424984922f3a17fc30314f20bfc552424997aa336466f407388de1b8c03980d585ca00040028215141a0a047458693049202dc06a83411eed01ce03986e3000241c432740738dc611bc17284e90502170c00083f909ea0b940fd819718ee1b242178c6d0f2e30645ec82671eee00ec21b861700e6052c0ac850708f231f48858c468e1f000483887f08dc70704172446f86ca0b940fd81b30d7a0004269431f90221b8a172c00105ca0e64000831f05ca41c4237820306ca1ae44e589ce8db3014c2a58c1c8c9f33445bf459f89b625522ccc90912020bfc47f450781ea382a27acb2b187d10b648880ab12b50fae49480a912d10b961f5842d063e000427c82e509ea263c5958c730842107c73d822f1c0513d6838898485cb001483888f1139e0b944f243eb80020c7c1f584f5042a3a2c3f8842c89eb080c35e8902894f3044566442d863e000400285c307d6129c27c825f0859129e18f8001000a170c1fc8c7088df000410186bd063e240a216c98511e230fa1f5c00120e10c7e002831f008a40fc5b18093066b0a0c5b3431f80020cd418f83998d72303218fc33511d2001488280cd00d60c7c00085c3042a10ac50682811d161a4c13b907107f20e642e987f124a22dca1cccb4f17f2474a19ac00103ba1af400291051ff23c8c231431f863e00041488045000a2d8c81f809316cd0c7e00081dd11d23e4c002806b019a44142138ff908ba118c8e986b90a3e2974279430394e229541818a4c8547026c5b3424b93062644184897c849310bc3e64247975e3a2a121c355058a31120edc27b016d041e1c58f8881ab2e1413b4083a442286a035c0172265000600085d70baa22042e18575077e0a0414180831f4e3a2c0a78623175e15e4035925f02360a8c56183350b3200c409f804506b2196c3878a0910b630f4630406b81063e9c00082810baa076c0fd827721fa020c4698e8b000a22042ba8baf0baa000414081db04ee092412583bf029e01ac0fd81650af23e9c2e1864f005e00c41aa82c70cb6383402584c9226e029c1fc8507185625fc390923081070a0c0008281077e175c2ea80051102170c0418247020e056415180b7052a13d406a846f18c6090c4c740d58b12099c06a42a391ca04f40a1806b13d209da083c24701060efc0008281050615d42b985d70baa22040ba88e9029609dc616897b0b1209843f08107016e012c4e4838b01461b8455b4107850617542eb85750ae62204000828111d209dc2c482610c52041a123c083077e000414082830aea15cc2eb85d51102075c0ec81db02ca07ec03582770b12098431487f702520a8c025802f048e0d3a151c5d50bae0a0c2ba85731102000414081db04ee162413086290fc2059416840838506000414080051102020c15181590702202c40680e7094d0a8e04183bf00020a0483282830aea15cc2eb85d5110205d4474814b04ee30b42c48097169e0984308838b0fc218a418e81a9006202dc4e48bfb167a0fec1cc876f0d86299c8b0837f2241020e1df80010502419414185750ae6175c2ea88810b86076c0b281fb04ee162413086110fc218a43fb81a9169e0d6405b865b1392275c5338b69246215ec4e84001840609ec1b285d70baa001444085c30ae615d4000829501063e9c745925f029e2e9c31182a31586046c6a9833f067a0c9c0a38c3918a6476427c83eb0ae214a43c98eb519ea39fc64888411c45020e2eb85d506ca000414a83bf0406020c13d859f063e056421685f924421794717846e8bf32ec45038a71060a27c2237c0230bca)) (q (ReplayFast.packedGroup 6 0x804140825d01ee071c2a1877b19d22f1c16788c8838f0a0412e80f70506037c07f83f3008e0ee461480110402091c0ac88c9027a1bbc5b382c510161c2401783f9074210a452e81c704861fc40d141c7840203bc1a18b5f09461fc40e38329935236946d3837f1dce367c2e483d8848f011c6148201000a497c0ba8f9319d2052c3bd85130a2e142c090845f083a41c41c484f924a22e0c6eb41c798ba01ec36a8ee91ae6429c6cf41a3871e368a03ac20b008e08043998ce9088100460af816b05f2037c07f8201000a0ddc00883691dda239c4058a5503160d641a783290026005c06080470c9a064c757824709e20ccc43b8dd70ce614ac26081a280230ddc06f80ff04020a0c52a831b04ba0c2416682c101ee00441e685451f6e09dc00186a10d361c144dc85f48023295412e80f701be03fc141889906ee0c6c16082cd02be05ac17c8201000a03bc61483b9008e001c52383f90e1208440088413074e0d0c43b858107ba0c440e383310dae01d402a8dc28daf3234628433186621ade6f88491090635320e3caf315461adc879876510022bd42b581c70c76187454243dd87ba37a22c0cdd71bb20c4446687a886230c444eb401186360b0416680ef009a1d3400883dd066201d66e78d0d1b0231ac6ca8385011e00d4103922500e90cc600280ef0b922bcc2c0849119f6340c1988d048b0336146e986d71b8d0f760778de70b9235fc6e083311b9900460268de9002237c45cf8750802338947448e331d2a324c6aa82070706043c2c0808f087200d4008878f07b91d460028a528e9b0b343a88dd7000a37746ec874d0f532bcc2b58af48ea3275c6eb8ddd0e9b12446834709800647b420944c19bce37a42e48ac915e50fce61489e8848f1c24743852881bf080408480df000a1d3412386ff2031091e1008f4d021203743a683bf15b2477c7d583c501be036c7988fdd000a0f5437f8adf0d0e3e1c3d48cd7205a130445f824707e60e22123c0ef07f2139c3a88a7f02360aac123853111aa263c4fc8a35146617ec1858da891ab23544d14a7f988a0d5a45fcff709e1130621a88bf09822e0c468852914fd268e01185e50caa3d123a8c0ef0ea228823d4d2212472263a3a6cad923be3eac100810901be037406d8f4d1fba1ea41069019049a2d2c28e85150a4a474c3a68fd3086213cc19f8a40862327744aa89b513be270426783108f53080408480df15b23d3400280ef0f522ed413f898f2442008c2f28d5917051ea656c82010212037c06e80db23be3eac7988fdd0092268c577850b0a261ea2577c2010212036c8ef80dd1f5641c4577885319ad1ea61008c1b0a1614743d44aef8402042406d91df1f56037402489a320e20bbc4c78c090931158e263869b0ac51cce1088b8724be3e4c399425f84be368a552c4bd07e929fe24c8b4d004523569188499004617946938a7f1cdd000e002834900062d523ecc121237e30b2064c0c905ad1d4601185e5126a015455240918a260242328c2c70ca1117e92f8f930246117a16bcd15139231547d9807b0daa1b7c38a87d90ea2235416a82d68317097407b818a95b30ddc1008a40866709b45f7409f813e0ccc8148416959325d4555813116052aee02a8a96954b00dc8438b46952f2d1c01b90ca95132fb47a2906291c7238c1ac4a7f9e9608b48a84a79857242ea534c25d01ed298e2b88435143512e625a830e8317062c18d418f8a4a0fb2092c1250971062e1a7832d0316063c1948d5b1d5d12e605084b9115129764628bf694ab0ddc1404a4d949237b429c8dee949314d42998df0948f0a0c61b4a418212037c14048d19436234451849d9898e30844ec4a3b8f2a3fe2512c26717591b4615b86d0941714dc1cb492597d23402401cf7d1006249243fc87f1491134657b84d115dd280645f84c0851f28045128a2713ee0a3c5054a2b812603b2504c14109f1281e53b85fb104527fe26d91b093e71edc34c89d88b3f167c4f249f1859a3f124f6c5b51a2d08ae11e822a93d30ee42254221844220a24e5c86917c5035611f90a101a925164a2892909a2253a371c93b08aa2b5a2b1c3d70ac611ca138c27116f90e3e1c786e2936708bc6ec49a99b4231941198dd884bf097c63449a584ee2bec46e4839813a20e24cdc3cd22a600024c9c4cb09ae2c124c8cfef13352276357889c91ab08bc46a43ff882a0ffa2c2c99309922642109c365042509d62c282749347083c58c499f84162d623a6c4730e991bbe0b486ee90270fe4409478387061e0a2c4c5850b11266e0ee8ce691930114464489d88ae22723f8d21f0fe11e1e20d878693330d945ee499387222f924c8c39117cd1c863908aa28dc71b8c4b7498d96ba05d2411c8231275260e7238e431c2a2ecc6fd43b5876a2232288ca310a2224424bfcc9f19ea122c6774973a0e2211a4afc0a912c124f657183d6926f3b0c7204927814a0bca48fc0ab130924064808a1a921302a44fa41a392be27dc5348a5914aa299435b81a291e702b4479427584ea4062481c26f050d193e3278a669203244422c8a3091ab18c446a48ff8a3e188c8dd48a5810a229213fc27f20e123d608f82a6919b233424884831a810ebe1d791d7182903a6226915301d123b68b781c291a7233474d848b1a8523366a38e9f090a3a923cec79d1b7214d46da48b385be) (ReplayFast.packedGroup 6 0x3be0d683da81930f548164019810e006203ec15f053d00ae1408317044900660018019028204fc09d8f1d0402220447540198056000c10080ef11d201f40fe81090032082c28d820f10be1dec0648347050100ae56c80ff0056000a03ec003040201f206fc395080e124c36840d18d0618d2067c2ef12ba3ffa060c377148102ee278857080eb0284552876680e712e46754003810e000a008c499106a08bc41d400f90420c22003d195147227ea001c00702b2037c001909b01fe0804282800f0f3247b45b386ef022e0ee40088279012e0cb469d8bc30f020652008d09305022d2c0c983492405001e05d80df0006025c1068005000e2174023801104f22bc437f83cc8023037c001809720ba0834003885d008e080492f80bb15c6426c00283cd00220f5437f8d930c2225b41eb40118402001c00180df012e083442e804701760f3482e8ce91f26497c571909b01fe00141ac81c707aa1bfc0908d930cde01ca003c0df0006426c07f8899000e0c5c13c80d117b62bc2003c00301be025c571820101fe426c44c800721362e5469d8eed0a3a1494090862700e9001e06f8003012e03fc84d889902be02ec6148047078a001c06783a105f2025c84d8239041a03fc0538201171e0cb45ca8d3b20ba0b345e182651dda1474292867923da2ea409086ab062203048ba85070922004468440c195461a045104075a136025c5e180750df6030205dc3b901be000c04b909b01fe08040c78175029a02ec1df825d04f20994838820102ea052c92f8ae3000a41740ee81eb03522b1c1298525083907ae0f586bf180907ae339860b07d90776100925f000a03bc1ac80b721fa275c4f081c7167e1f5c2e48c4a838f19cc5ff418f81be000c04b8ae32136071c18b827906fa2bc427f818e838f037c001809715c603fc84d8899077208041df909b012e0cb45ca8d3b17863ddc776851d0a4a3bac8e981210c4e007c06040d1812e2b8c13c837d09fe1d9a060c32d0cde3ddc5dc81948177025c578903300ad01d6196866f2055004624584831a15000e03a816b02b2037c0228011078a03fc100800501760d9413c89990dde045c40583d50d0e000c1588555077e3e1c66b804d23da3dec169833b10ca128c162818b07f203bc0608e6f18de319c62d84870e3903061fc8db11aea3624425873b0f4e1b3c1ad90a709ea109c6d640bb8022000c03a815901be01141008a470402037c07f801100ea05ac06083bf02b202ec068837519ae2f048f640d1802201d410080df01fe0f140b580c1017600143438cd7009a0fe40c580ef0fe231747378d9a81830a0c007407581be00441e280ff00ea0304100925f02ea09e40a58565000a0f5400183bf0316461c10081dd0242497c09180d0831719547a440d18402497c54f800501de03443e68a7081a32fb48318abb22c1030603a80df00220f14001820102ea052c0ee925f01fe00141ea86870242117c20e8ce909f214ac18f840f156d01ce77a852b08c20fbc0398403156d01d606f801101fe057c1e283bf050601d444c4003800a0f5429f902d0c1e3e8c0014075840203fc141800507aa0484343837700ea0ac418a82c1059a364c0608fa31f42403c02691cd01a219bc73940d187f214c400286ff01de14ac34a84a31372196c068818b072e1dd43e184de831714c476b8db11b12182458e835a81ef1c3477c40d19b662a5c63440c1859a29548328377000a000c38489b91ce603042948dd70a562adc5178af280eb29541bb800507aa03fc0778b8b205a062c1a7916f0182064c75784f10a523e8c2958db318d237042988aba8023004406f80ff040201d41e6828301ee09e413f915301a201140ac8999022e2d9c405834904f20b1419d89d71f4e06540e38853074d071e002876d0ada0cc2068c0f701be004403a828301a20d24100827904fe03fc0e387ab163633a427c8590838f0b4423d8a9f13ad0346008820102ea497c06f8075079a03dc13c915304fe0a0c07f800501de0dec0e3861306ae08ec107812303d633a428f80d109f245544e6423b988a21dc279925105ae347c4d041c781ee0dec008820102ea05340a58f9324be037c03a83cd04f2454c13f828301fe0014077833f11ea032467481c7076608ec3d58f5f0cda130c29483290efa091c6d143298f222682123cde91bce17244db423b976a03bc2a286470cf213c412384af05ae26844ca89bf131208ec2d2424781de269c5f68a891bc21df20e3c4630fb2192c92981c6819314b442685bb0242032207bc0df002201d414183cd01fe080400280f7008a056440588c9022e091c5aa800305021a8434d85b90b7a27ac01082cf058a090c2a28877112d091e1058069005d03de1e6820124be05d40a6828114fa27f203ac0f704f20a0c06f80ff07e600141bd80750a8626ec30a83490c1d01d607b837b04f20a0c06f80ff07e615b402383b918520044100800501de01d41a4833b048e056409e86ef16ce0b1440587d907f210a40ca84a3097e1a643db836904be20f41bf830506510dfe5478a8709b6258a1b4c00513ae0cc64cb89b51382278c4f289e112aa16ac30f85b70bf627fa123d25f02ea0b440a587e3237e0aba03ac04718520804002899902ea3e4c03a814b20e21f640e3885319d1071e1c48b8309e214a46eb40f78506037c023801101fe))) (q (q (ReplayFast.packedGroup 6 0x11f41dc81fb00062204446845301b603f44158284808703840fd80031102010c1e4808110f63b5412986030c560a12070c3c7078a212c241813b027e3f4c28a80e1003a0422241c84b09de07ec00181c303c6061c69081e505f643b406d848309fe03d44a2826522ea241a425c4ef03f6212c42681c30772235a426c84b1fa6145459a8ec50669212e27781fb1102212c0e1813b027e21440f980e5000605ac42692211496259a426c4ef00ce101c6eb484b835a078c2778f9305f61b6c27e48398c3a0d8e0fc8362906f07e483e441f883e0a4a410c3bf078a191c1e58000901b1874576480b847209623fbc6d70df51f9606482958d720a523f1c327031d1f8664a825719f50c8e0be832289ff323468884ff189d07de4ad81f703ea24323ecc7cd1b411f5e3d48caa85270a4c6da47cd936635923d2cf0d012b024c04a8704883f1e943d4841f0f5737b41178d6c8f5332e41178ca48f4b369c20f8caa85070a0c596440f8506103a3cbc283165d1e4614188b484030a0c100432985060ca217dc28305f50bbe14182ee84330a0c10c433185060cc20f5c28303d50ebe14183ae831f0a0c0c74109850604222b1c2830ac51c661418718813f0a0c04f433385060cca3c7c28311e91e3614188b2860f0a0c183478385061e5a3b6c283106d1d9e1418b8c8ea30a0c3d2474d85062c8239fc28318151cf61418c2c882f0a0c20b473b85062562396c2831385047e141811e83730a0c0dc471d8506274a2c3c2830b0d1c3614189ba8b130a0c2c4470985062e3a1c9c2830725118e1418462853f0a0c14f466f850619ba382c283164d1bee1418bf48ddf0a0c60d46d78506236236ac283133d1b4e1418b148da30a0c45d46cf850622c207ec28301f91b1614188988d7f0a0c44946a98506223a352c28310ed1a8e14188628d3f0a0c405469b85061fda34ac2830fc11a1e141872c8d070a0c352468185061a8a314c2830c510176141805c88ff0a0c23f41178506045a1ebc28307ad07ce14181f28cf309b487b466185062f4a090c28302411236247848c8cab09b414042218abe0882077c28306ee0b2c2058163171603bc5ca88e68c1b0a0c68c866d13e1182e305860d04c1194614181fb163d193632883548c9741941404403a0ca2d2c20146478b6641945b74645884a2cea14ac283052912362468d108c330a0c132832f05020de41bd81e51815011602480450869034606886608c13406c1e646078c6234422b7c4230add17d629b90368be742bc56f45f19582250422a8adc8b7b039422544f7894613da2ddc23116f503de08880f68b7317ec92e41df8706077a2dbc4390af61e0a2d2cd07006a31922cfd1c906c908de2d2886f046e095c8f942638b56098a2c8c6b30c31034633d80d08b03147c8d182288adf21543bd8015002e2712203c8d1000a101a2b6c8db106915561639110824f049c16d85f31111151600180cc8a17000c89b4027804e142a1dac283119107960f181e486fb0a0c1be439785060e5a0bfc4cf02fd0d9e1b38c30804300841da43378d3e0cda0e4c061039109c603082708a5b000c87d41b5808a031c0da8283118d10f6299843c8a5346d4493424384860d621b2c3651749142e00e899c876b004c1da43378be20cda1c0c28307010b9629182e489a7134c890450584c20f942d6450191e2256c48f88fc87eb0fd441c83ee890725fc2418d11090a33c2241c4830922327227fc483189913f68b184fd1a2212146f244fd890612446844279868e09e226fc1fb10f5129e25386c8899b208c53b84cd10862b8422b8b02898329c41828a4e8973427c36987f4895b1f94785446d800611b2230c01b0001117e665819f1a4911060f482f318010bc67db82f0883b107449b8e5a883b107472984871c75107676184831c71104e46187fe84ef0a2c14085b504ed019e0338a34881f07ec44080850102056c0dc887a8817099c52a44079436244422a8a1e8807112413a844a87e7457c21742938526366a0f2c1e103ca2e3a1f6cfcb1b490f7610790b701461b121edc2b111710ece1af83b2853b0a7447f43d98bba181a1d9c64509fa12b21cbc1bd06f90e560f88a17061a259a052c0a5118a0bd21c4c493119d060615c818086fb05941be437f800604ec035437d80061cf21bac0030509030607a80c086d314cc2b790091e150d5e34886bd0a010cc646c900e86533c941eb4311a40e277217dc1fb10ed0bbe338866b0d4a15da16bc881002e007c872887a85a723b487282ac8587147428a902f15d50a8e3088d3b038509fe7ac8da284f30cec0ca4145828a012a129c1551019091e793908520b108ee1c382c282ff05fc7cc4219882e0ab4012805a841b000c14542019806184a0fec2a70552009481441eba0ba24f20eec03b081640520e3c34b050106a62cf89d6831f0f5c16f88ba829b0b143c640e1841a0e2c0704109827e04ec106802f10d20a8a070c25304a220ac457405b80b603b2014c0291b85037634191ac81b7233446940c38e7e2ae2060c5c91651021e38d8ad10b2e2b3a03ec4a50812218202bc0dd01c2015c52140198a960862001c28300320014343807d010e000c06080b9018602fc100887105f6217470080dd119101f6001807d01830064001808723be3f743548003010e080408480db23be001434380c105f5) (ReplayFast.packedGroup 6 0x175420f43f187e236ba270c5490be9135e2da85b10b661e248f043ff800626b2180cfe50601028684580a103e502e61ff80b919e513563718ab688d716d42d9918e88bf1ab45228662800f001c89a40198e6a1c5416a822f08d6003400c42fb80661cc2028c63105f5013e02780510c19111664c8e1c882f020404288ee882b0ddc7d84401815602b44ad43fd92d223cc4ad43d1871a2592170c00306c10306019853301810b762398766855f130c1c7429f807a44f20a9cb431f1102fe3f08d0e81730ffc200402980521514023815f053d00a62a28047037606dc14f81e9213a0f1c76a85150a2e146c014834105a2184408f82af02a60b840f4834705a20b9c13b408f87ae0cac35140298a8a06ec2a280b9213a1454799851b0a2e14c422f83c5008e0ee40db829f03d204844f482dd07a200a46f4852d011d00a60db829f03d2048479983fd09fa105414f81e91e6614b455a8ab10052129421c8dbe805306dc4e880291ba6105c19585c90cba0d1419e80bf08890ff635b8de31ba212941fe8ab487a3427428a84fd1e6629645328a5f0c9e0f446e642dd853e000c87282dd0c9e375a22fc0b9223511560018452888b24fc57c8abd08aa309c56d441b8c121efa082c967184e204205cc50b017103fe4f284d713ad02e620d83c5008e0ee484e85170a3602e41b080cb112a1cdc7f080931ff22c8c09040b9831203fc08280b902422f4443c8a008837011c90b80cd239a30a407f8105098a1cdc2f78120811f31a40478d0a85bb462416e881a811f00d46ef8deb1bce37346bf8ee71b820e1c08885dd0a92023c1038874853f0a7c0db874c82470ba4091406780ce28821b0c0470c890d7e0358ef311b90d761b0835d06be29d2208c42f19d625a21dbc68107a905461938611012e34d4292824d055a45bc20b801702a21b4c44543678eaa10e431b877e844b0894377865907490d3e2ef82b7245501a662e8b571885015e2128047013201a42b08c290196041402b86d485e30edc2ae82f0837f07040df824886530f1400040d18d5e0ca440080d10c6a205c344920e86531abc3f4881509c10c5e1178d6e85db050419e82e48437153c10d42c99a160ae46f540bf86ce02e405f83410c2e14bc36042ab91f6254426a8948852b106c2088dd6836b0bb40f9406182b2059434f888106fa06d40308826848f0a54309423d84d21a8c012824d023d04c6001845f0cee08f42b88435031e04c416385e9048e0b241568c25069e005c01282ab05f2080c08f824d1a7e024422281c924421b9c008821510210aae33b82c7031e091c1a785e9055a117c11e8131004a15c421a8203062e047c1268328848f117c11e8677086a15c4193824705560214025816b0653126450d42ab867e117c33b823d058e10d42b8879a848f0cfc22f823d0cee10d42b882c70f36117c33b823d031e04c42f482c722de19cc2fb833f064e10d42b88083048e12640fb8a0f143a101c480920b0aca3c8a123c2a10d8a20ac52a4131800619542f482c722de08f433b82ab004a3c9c22f870b1026425c19f8327048e19cc336818f0e420ca459281308e430b1c84b833f0e4216d414047218bd20b1c8b7823d0cee0aac0128f2708be1c2c4099097067e0c9c123818f026304c4229922082632b544ad8a0f143227d40988a148e1717a416382ab004a425c19f8677048e19cc336870b050e113483288730e591c2e2d98b250651195622f823d0cee10d2230c5e9058e185222fc5e9058e406a161c45f1c9508f611e833f0516083e0c7823d00d6441419f86730cda28342f482c705560c9c107853f0baa1a043c682e9118a30a4230423d8bd20b1c0c7806b055907ae11e8226831f17a4107834b0cda0d343398677068a309416482ad0552009400f815103d61c8438e870b0b9e063c174865524ca0b0a32acd3f04290b0e16183f683d717a41a68345055a0aa400f80250ce619b41a58655128e0b7c0c781eb04ee1c2e137870b120519562f4834d068a0aa4156815106961e442e7865505e91e461a285e9069a0ab401282a902a21c8438e824d21ca19dc10788c50a8610aa126c26704991c861a282c90bd20d3433b82ad002e007c10784de8e1716cc076468d85d2157c114801f0d5119fe440867e8ceb3b5400b90d084d309a48e441cb83961f22306c1cb203918260e5870a8c07072c34645cf8ce619b41eb453d8dae08a2286c14f0ca113fe7258e590b92395a241c68f0d723ec2225c003122110b638e8354883f14fc34a8260866f10b450d42fd83760df217dc53d181e3ca43b8850d0fa50bce34c833705e509fe3208a9082130f2c084424f864e3e9a084c3c705f204243d58293083e106c0e0827e82130be4140833d068e0424786824d002227d41858a1c82130dd414086bd00063c8c04483c705f20d1c1498bb5067a07ec0cb81dd02121ea43c8814f14b60bf41858a8283bb093c2cf86bf0a3a14949334109814e00440ee40e193e219cc3064043878a010c07086750696036e606820c80870f1402180e103f6000c08480490386078c0c3834b069a0ee417d88d70896036c81786090ce6348434a85a709fe48840418911090628c46eb87210f96173a27fc00308a6120e7f381c681b7036c229847d9ff23c5a084c10904a707ec001813b05ad04260708ed50ef6180c315834d0a2e)) (q (ReplayFast.packedGroup 6 0x35427742ed8a7e0bbc14642a7854e11ac3c742d9a2a6191a15ec79720c10586067908e82ab152c2a48e08808304ec0b081550082000c34f80c68547310c2498c6e851b08fc79b4287823604ec0a3427f89ba21f2129c23304620b62126c3fd0c2e18d211bd1471b4108861bc828683972ff432c86548387172425340c38186070a043c71b010d070e51180c3144e165450a41bf8e7607aa07fc1bf01fe0d2c4eb81bf01fe132426589df00060fe48be8ec90276304c04c81c70a320a2c12986b90e7906fe4aa84d913ad06b6096834912f9058e023860916c60ce20abc00303ae07841c08f928283000c0b181570701010e4e38aad008607ec440814105f20c2c3f88a57029e215c34f803f079606b402f8221039219420d6c003103e1a445064141827607ec0018141035a36941e58f9324be0cc4194828a835b05040218565035a04ec0fd888100da35ac7c4925f14fa07bc09f41ad80860504551813b035a31741e381c1176d06b6556856b15560a042da80430aca0504553861d1546029c00189210c562abc8fc8613235a201c3fe86f101f231741e08341118236745498aa10876072a0a0caa3155a000c0b981410aca15ac5558a0d0d722abc2fd81ad0db631ba0d6caa3155a2a9c30e81410ad62aac2b28003141a1ae455791ad0ffa1d242fd82811ff205cc118907914f6215c309850704ca0b6c20a41418086000c4408141078a0efc14582810baa175c2ba8573118206b451d81bb0fca145418a85870b1216320ddc1c115d506b65568aa30276000c55787510bf634446ee8be9153e285c27487668283000c5568aa30516283435c8aaf0bf61b6c6f740df800622041c5808100b61942056c3151051010e0a087bf0eba06b452b80df027607ec02181c31826078c0c381851f262aa45498f2d20a60a3453d8fa7019e093410e80850da9010e55681410f6a203c0d68a571546000c49084c91ebe010c5578f750c7e02b45544043954606b452b85ff008505060d68a57154605045578aad0bfe06ec33b804389da13ac54e80430ff106ee5568141155e28441a281ad14ae037c09d81fb0006271c145830b09321ae48fb82a2828306ec551800312422ab40df80ad89d22a7450880ad0b3605048bb41bf955a06ec26481ad14ae2a8c554863f1eea2a9c30e825483772a8c32d813b03f6070c609818715521c3c0dd8a92835b2a8c09d81fb06820d345498aaf035a070c609817715521c3c0df875f037506fe3208a110eb623dc19241ad89920d345578341152619045518aad0762206440b875f0e5206b42748aa90377207455341ad869a2abc508800312422a74056859b04b5037e55182f901be0d041a6831515262abc53d8aad0c8217ec30f81ad0992117a0d6c5fb0276304c387845e81bf2a8c09d81fb01be2abc0d681c31826061c554870f04fe2a4c36d8aad076220643af867d08ca13f20d6c1bb09d22a7406f8aaf000606b449041bb8636037c5578aa90c7e13245518a570c020be455683b1102a1d0c0dd828d057906ee06f81fb0366239c0a7835114aa09ac1338c171f61037e52b8aa30006248409d8a11037619dc27684eb153a010c05681bf21ba037c5c8823683770d1409d81fb0006070c0f181bb0ce619b48fb82a3038e0c6c1998276837707ec09d81c30306304c0018aa3038e0a2c35c85b50d9e13f20d6ca11015a166c1fc89e70f7a149c0a0cf47102d04fe01483cc827704ec09f8159028222bc415833d0501050618381410c2605640fd813b027e06b40f9882b0d7e17b40a081bb060e0d44327816b05da16ec828851b0982195a28dc51b10de0ad444145ed828205ac18385ed0c26001c6d445ed828204ec0ac816b027e07ec0d681f310560c1c1a882ed0bf216ee82a8e8a860f056409d813f03f60d2c140882b035a07ca176c1ad028207ec41782ed060d161e2928d930b0d03066ff8c851cc2397c0608e508a1f1e1c28786ca8a5b18c46ee4019856a0062091c5ed0245018600180608a471a443464037806e16ea0efc20503bd01d62c38074804f0054013424d8a4614b204dc09b049907962a1863c813f075c0f2402183c6027a00fc01f004111ae002846a8cc71c3413045059102141205dc3f90175035658d80d4819f053c067409f83ae027a195c35906560d5218bc317045e124c149432b86560b42047c87f05d2023a32cc2b5057233f218bcda9062e37ba117ccff1a1a08bc67c46559a2236641598bfc890319546a88d370902352a32ace77091e33722c0c6130b02183a1f6c3ed1b4d193e1bb84988a3732ac28d8cbc844b0a4411246459102105c0428a25067118de054892b0b2e24ba31ac909122d185e30b83fc8c47100448980af11f5185e20080af1215021e0438a1c81ef122c07b42d395860b4a25fc4bf139e0f1c26bc3c5135112fe00283c5078e08547fc86170b4e1a4c2d885b30b6a259c0f8891520e208440f5846909ae004c00f91bb0ef6145c401872b0ec211ec25f9183072a019450b44bf92ae12fc44d825e8c2f0f142ec86bd0772192c1e285d90d7a0f1c014800512ce0e54838828104ca1264203461181461172306c3771371182604b91da8beb0f2c19445ef8572343a2eece8b1f4e188c56145c98cca20fc364455d8cda19cc37d833303d514b6289851d043e2d6a28dc2b519510bae2b982ea8a2b) (q (ReplayFast.packedGroup 6 0x11dc25885eb076d049e0b9810d0462014c0c58a9f040a36d46dc89251b6e0efc6d58daf0a9e06641ea8126833336ac2a78daf1b6e08142ea85d70d36049e23d90bf1b1236b42ef85b6822b3f3467f410d8546317a079ccb31bb610846eb40b59bba37646d08dbd0c621382058c63113c5022e1588612803305ac00c40258c3235ea00cc13b06fa01346d780190772009409e815902ca000c024808b11b62f12045c20b0b7a263c910826504e21c22012c049050e04ec0b2814701fa009404587b7011b157c0e4408b8276059402480fd1e2609ac111407d8a66376a00ccdaf009a00646b2816b078a0f1c1dc8da11bba37646328543059e4084381854b1baa363c2f0811505aa417c38b8739052e0c746de838300a608140378cb305f6022c0468d7b1eee3722037c37f1e3900660b58daf009205346d780191b1e36841e28dd9056a42ea00ccdaf009a0f141588da11bb235946c7863100320b54770405783921a1a026c04d1b5e05ac1e28169135101366d783c71b5e135c1c08daf078a31942d2825d246637641328d7b01e601340378dd500ae000c1fd406f85621c440f2918880af376c02b8f41027e0fe421484251bae2e246e44057a312428c6eb805700fa3722026cd7b040e376c6838cb3244202d4120808b0e461e9c372810d1baa0e1c08886cd009a01bc02a80b11b7a065c09689391e82363c8c4855d09ee0d6a086c2b10e2219d48c440f3a46609946bd820718ca376c68385a504ba000c1fd83fd1966090404587231ec603cc6ea8199021a043c0938d8e821b1b947b1810d0d9906669198383070a36f46e48f410ade363c49c8320821b32cc037812f169224e42b78dc881e731941c381110d9a0154078c3b91b7902d665982411dca1f6c39186e50116081c2998bab07f23c2c05a90950ad203cc03780f10332067c49c84231b920e1443087250d9a190c0868111083612aa1fecd7b1bb63764299802907f210946e487ed1dca1f6c5698f0e87f709ac1329221008e45143624057884a015c09f43b18c520b0419383b10fc50fd630c8a550fb10eae4d480831bb90e066d7830714aa135a183c3c71b5d0bfe35e838085df01943b2880107590bb60b98c6485d7029c91080f50045025604a906081bb037446f41398272369a14fc2ff19550a369088da885170efc2014285935a091e1df9064837b0fec04c8cd0836307e4488418f89122e8a064c5a909dd025e14f8d008107000c041853f078a063c1df81b12142100c4568097085613b4273806b1775025e1e2818f0106000c440853f036242841df8403115a025c2f3858b1f2e0bac2a980c883630efc1e2818f010606c4176842b086a100c5a741b18ae622040d8852507f906c62b983c5031e0f2c0018881010614fc1758f9711c210ac816860f08fe13b43cc8f9503620ca20c7c3bf0006020c29f81bd05da3cdc1468553085610d404c818e837b0f2c0018881010617dc2b285730baa175c1fe82470ea21a5423f86490f0216341f481bd000207241a486270ece215c1a18195050a3e1457a8aa312760c1c92e42858baa175c33b875084270c1c5514195866a04f40ca41bd8baa175c3a888810ae60ff423f8695048e0f2c0b581b182e23bb4313418f910203243ca86808193154437f82850516419410983f681070efc44083f50106063c0d884f909e219ac33884af08a21a0c20f860b0b6603220d8c3f5036243b411f888107fa0bb20d8c3bf010641940e3418f877e020c83283aa81070fd422482ed07ea14fc177808300060f1467580cd0cd619c4341888103620d140c781bd0baa0ff43f2858d244e026c36244498892114c0018083078a03344de445387ea0bb42b9888109d61452224c083078a3cfc4de43f587ea0a342b9852707eb000c2298881078a020c2b88573019a0d3481783fc85132414433408381060efc22483f5000614ec1ca906510420a2229dc53b08920f2c1e2853f08a6000413d846106923dec47f861487eb000c29d844901060f2c1e283f50696114c4108001080e033428cc6190931114e29f8f370aa2154c2e743f59102112429d8083077e14fc2fb85191e6e154437f83d508a6154c1fa45198aca208428c81f08a770a342b985279102145687683fc8893145414685151e6e154c1ea86ff0a7e15444248083077e000c224451581060efc2fb800505f2159428a81f106ee1466494925d142d14568328a548893114c1fad0650512112410983f489df1acc2e8443f98ca36f45bc8d0681c30f146d740839bb6038417c83cb077e0f1429f843f0aae3e8c30c800516ba129c0668082887f11846d7853b246e31946de8d651b1e1fd42a782d5087e1dba070cddb1b42212407083c50b8617542eb8573083e15e46d7853b02d60f2c2d2839b0ee61f7c3ac865b0ea113660008b6b094d132e00188aa894f04ec7c4445f8cf61a142e8414d82760532104c2091b1d050609d8140887717147d743fd8bae14521d8c6a3128e009482e8276829709ac473853c8253052c094438195c6176200dc01b238d0c9637e8133007a0c8419284891b2200f437e8321026604bc0858325092643446cc433391020baa192c47b06661bf40998489064a377c1638f5e86671bf40998489092611ec6f24325891e04ca153c2a70da1073e0e78768860f2bd418689d680e701cc2b842ef9626) (ReplayFast.packedGroup 6 0x175404183770bae220403082c117160b7c3c686810f2a0d42030c03700c205041518ddc80c30a2401bc0251bb217d401b8005056a03640418557039237745ae8da10e3a01848828d071fca09ec1e28daf0926084a01bc03701b2020c440807d146a03640418dd71bb619746ee4037899200da06cc0251bb101f63ca8f16806f00dc03e86b9000a0a0450680ef0106029c35c8005110228444c78911036215cc2ba8a3303760c3409b81cf12b500de13d8377131e036401b89a880fb01f41bb807d01e203666d0898f009a0e4413d89ef0baa020c35e8005079648dc6ed821105b23f941038a1f13f203641a383cf080a44142178a1a81e31af401285d906ee39344c787cd0cf226a203ec28100fa28444c7830d146501f6508807d01de029c0028911146a1ac441b80d7048e287a03ec0ef014e00940028ea11fce1aac5198a11131e2444186883701ae287c443844c806f0a0435e85d90cf20ddc3ec4033910213147f09104805711bc7914025804a0064683804d1b5e00ac659820518ca00cc077807d0b8600dc079840d030215bc3e88dd5070e04445a58d7b0b96015402980f0806f0094026802b19660814632803301de376c03e85c303021f543ef8f0b1af618640e84025805608146328cb31bb6170c3c28037108200946b241d18db235920c0d0d50bc603c66de91531ac900ae0158d07000a2db400c8b6501320e441cb842a8057376c2b2807d0b8603c40c081d11b5e0af41fc8427170237243b9857b0fbe1d6432d82cd18ca0a5411b802b1bba17641de86bd1b1e0b048b442cd8f2e07b215ec005226e03c214ac56518ca03c40e88daf007a01f42e18d6524661b620c0c181007e03c400281ed228a024c3824181852a06046d7429581e207462148028830315944d48da101e200140c083f9226d060663285c30256169403e8ddb000a2e0421e92850ef2196c00681811bba184c1588c89064a0b546ea40f18256376c03e85c31bae0b742fb80f11b5e00f414a848f073a1de43b886df0d8e07446ea8111057a368417682cd0756429421e843f092a0ac432d8b1122e10b362e1856500fa375c0788daf091e00f41ce87710d8e0af46d082ed1ff20b3402f827b0d7a07aa176c56505d90b362b280f11b5e0af40e88dd500fa08540028a0d0d72368464484951356065c31742bd83a237546eb80f11b5e01f46ed829505ba001411b8c65057a065c24a42378aca3fe42e180371aca00ac2ec862b0d7a0a0413282cd16e23ec2015c5b10b6a00aa0e8cdd701e236bc247803d00fa0e743b886c70ef21b7c16e85f7025607442da8a550b66159403e85c31b4208dc33c82ed9aca1f342f1423780020eac7db843e83a315946eb80f11b5e123c10a85d90d7a07446d0847b1ffe0c7a0e8c5651bae08dc16e40f18aca375c16e854301e2179c33f81d081e315946eb8ddb000a0d846e484090af60e4402682dd00fa170c6ea848505da167432d82fb0fa203c217dc4a51dd21e8485383df225235ec0448d8f05fe0b1c88042ed8fb61f743d086c716a60f4a16ecddb00fa00142e18ddd05da36bc1b082dd1b910bb66ee812b007a1e1c287857d056246240a88d7a85bb19742bd84090f0e16746d7804d0fba1b1c078d0d501e10b56868819700d50ad630c9220840b0f2c102828981de2952102ccb3040a1e14183420581de170c65982891bb22d2c1fa86191aca08142a58b771b5e12fc6ed8dc90a660e142bd85e30fa21c4c2ed821505020d941d0867e851303bc2e18cb3051200ec15a428985120ad60268d7b1bb2376c1b485470a963fb46b242899caa0e6c3b987df1af63c2c6ed428784d61432120c98b048103be14383c5137a09ec143808305120efc83282b50d7215cc00288810aea2bac2da866f0c3636bc2b28ab705aa48846ee8265092617d40778d0685ab26144878a0f06c6287215ac6b90cb639c41f88daf0b860fe414b839b24421dcc3ef85091bb50a5e5d0842e85130a5c14380831ce20fc46d7825d19660ad416a839d0ede3b9414442d599660a1c04182d50bae16d42e18493090e319416e8d450f063a7216ec8411af50b562e18ea71916210470f42b5850e0efc83282b5052e020c132897b0652298c50d842f115a28848898a9f09d215fa15ac297050e175c04185b504f600149108ddd04ca099c19480ef076236bc151cd07077a363a14bc3cb050d0a266ed82411af5001e1588006850f0a1c0b98288850f368414485b50c56085413d8881050e092c03f8081010a053c05680e30ca218ba143c2892442376414382650b860f041e3897b1c0e36bc1f88b3085130a5c4d4898f24420994000827b0b6a18ac14b89a91b42263c4f18dd90c62377491082650a860a243f842978b6a18ac15182652466278c4f2829713ad0a8e2da862b244228cc51a8a21052f17ec36d8ddc850f488430c87d9245a0bb211bc62b0db5088e0a7837704f61af43d683d6804303ac2df802111cd054e09d81528417315407a8248840f0ac440d82370236023a0f2ccc7087233220ccd0710352260a093c0a107ed04562eb86810aea0b72086c211153e04540b9810d0462049c0f28199158a341a0f2cbeb0a0d06660b9883103ca3d5c3b786c3077e06620f2cd0f092637c20ccc19903ca124c9228d0283cb371c3168dd2833312340f281991bd507969388199895e))))) (q (q (q (ReplayFast.packedGroup 6 0x25e4188096875b11b40128a55003615140d7813b05f21b1413580eb00520b3436d831f021a3cea1d5c5db114d03ce44088a48007000c07941638006058a08ac881022900ce0018032874f000c4b9428580060a121cdc88113950e5e44086628443000c11043958006188a1c6c0030c6d0e2e0018608870f000c1e843839102105a126c00304990416001810486bf000c1af42ab80060aaa0fbc00303ed06ae00181aa866f000c19b4381910219321bfc0030a010dce4408650820f2204083436b80060e521b4c0030be10d8644088ee86b7000c26643459102137a13bc00304ed0ca600191da85af000c16b405991020162052c88101490b4e00182d280b7000c02d43259102158a190c003140d0c7e00184d4863b22044ec4307910227ca181c00312010bfe00186e284e3000c13842fb8006210a072c88101c90bbe001830285db000c3b6406b800601aa172c0030b310b7600183ea83df22040f740b3910202ca16cc0031ed90b56001891483e3000c0f842cd8006259a15ec00322090ad60018abe854f000c53b42a39102261a14ac00306d50a460018822851b220443642898006285a143c881145109860018bf0849f000c48d42478006211a11bc00316c508b6001838c844b000c2884223910211ca10fc881074d08664408868841f000c872420791022142102c00323fd07ae001914483bb000c83341d5910214ba063c003018d03b600180ec83a3000c48e402f910200ba0e7c88104c1071e0018932837f000c4a641bd800625020ddc003128506de001894a8363000c49441ad800624b20c8c0031231061e00189068303000c49d4161800623e20a8c003124105060018922826f000c4a7413180062522089c38b14d20a02088c5df1942232a084c38f09e624c2081cc43045a33e2078d07101060a3463740ef8cd2106470240cf93261342066c01b085901de4408a3a800b09ec03b837702620014067827b00ee04c41bb800511fe0d2419f866d06f20d2c35c901b000206fc39f81eb0322004c30a8f130b45001603b8083042a0ddc1a586b904f60de414880770cda0cfc1a486770106006c00283d70b3e16cc01280cd12b617e42038a21086a0e8c3b68cff01c206b40ae907081c30f1c0ba40cd89320044604407780ee09ec19f86b906ee080c1a4834b019a08940708990819b0ddc2fa807786ee080c13d833f0036077403b864f106a033400889e30c6221ba066c34906ee080c13d833f03ba006c03b88350c9e0d2c35c822501c202fc53c886e80ef0ddc10180cd0d720ddc1a58349040609ec112833f00ee20b4070cf1305ca089a066c11300ef1ae4791801b02ba0f1c012847d080e139c21780a100ed006e070800500360334214910501de03c40818fe514aa0002081c0ef01c2001400d888114761ae406684e7010600141cb85b507ae186c03586cf019a09ec2b28429153e03ce4eb8af515460d8c49d40f1879603be07080050036220451d80cd0852441435c8f231fce118c515803f16c61c12070c1c10037006c00280cd000a006c07786b9068a071c0db81af069a43942da8b8b0d46239c0a7826b05ee038470640ef80360014077802b019903be00d86b9000a03340e38029000209ac38e8b6b1fcd006e35c888114763c5c00d80831fcd006e4408a3b1e2e020c35c8005110228ec0e38f1701c2083c10a862b0b622164037910500d646ec0f5801b20e2269c4eb8955025a302467f40e18d72020c7f38a5481bf1ad417780650eca20048398a8a81b3053c30c824f0d7d032e0a7802b094d03062fd8372816f0e3c2799174812b0304669407f82060252015c02b01260fe41e380e0805701fc01581870196036419e80b681b307ec09d814f092e3a2c47386911a7e1762065c02b03f6061c03f80cb04f602dc10f814a819705848478fef05d20a047fc8222805707ec03f8005019603640b08fed1fde147c015821881b3032c02f807f110209ec05b8085050d032e06c81c70195036603f827b016e3a2c34883cb1fcd032e04983f903f601fc00281090cae053c7d38e8b0b761a4408f918f07963c8a049c07f1102024c040808510d2032c06c80b704f60d2c19e816101de0f1c1e5870517e6422c06f40ef82121a5a06cc1fb016e1af419e82a681970214040813b1102143469f8ff9042a088c745826b0501024e049808111020214434813b19fe01fc0cb83c707961c14845802f021611ac31586130f3a032c0e5847b1392111c6cd40cb879604ec0cb80ee8127001444080d9007e2254065809301e1036650d80d9110203cc24c40f190d21c1206cc1fb14361264140833d03b902b65088a33144228d409b8765100217ec1d68a0480ff03c41a3800511020204042886901b20f1c1e587052116085460680ad0d7201fc51a8a11146628840d889110bf6481c50181d481b3009407880d9068e101c1a083cb042a0a04745800e81e303641a382b1032e04ec1e580f107f2085474587f101dd03ce042808110d2099c38240ef99fe0f1c0778d9a81e30f2c04280051102020443481fb02760d1c158819702ba0f1c1e087050e9a0a0401288c104ce0e5424d8b3901c203be5a283250ef22e02070c005037a436c66840d99102017c1a3828104d60574042865080fb1ae4442403784060772012c025006e3762030c61902a20d5a01bc0e1006e) (ReplayFast.packedGroup 6 0x402b8032827f000409f803282c70f14019413f80ae1512030c377000100ce000803306ee006c0048ff900c204fc160835502c60af403591d3079a147428f85611f0621ac05b413f800200cc1bb804280c3000401983770086006c4f2800106ee00cc4f189d7062a26d44aa8bcd138d00ce000815f06ee006c01983ad17961c7406280608067006c000837706b1000601980cb006604ec0fd84a71f2607bc014800114fa0cc409f40dd92b628d45088a3322da1d943b188010fce0374510403380360df415e80330332092c128832b04a6068c000900f0799068e2a2832903ee41340d14253877229f40004251803606641aa83590012020c1638ff902c605da125c35506b2238c041821505310666019854507f20af400d86bd04f60094180800107160b840fb83c507720662019c54507f20af400d80330d7a09ec012830100020e2c17081f7078a0ee483881a91bce31a46e08d7f06ce3732019c2bd06fa006c01980090002308c04188e3201d00ce14085b500d60af42a2837d0036011c17081f706be0f147fc80330742084c2c0847909f908ee4f181a91bd617ec4f2422d819a031a04ec09d01d908ae19686c4844f1a5427d41b584e21b5c0da822a83ef10a42a241e9883212b43e341e3828a0c7a0ecca49093221bc01189350c623e020d9c2f114f906b60d683c7035a150c024813b010605940b583a7059e1c0c34380911e4a11020d6c08302d605a41e68fb7074d065628c87d683270f1c62e41898d4e33fa00ec6bd04f600942ec8f2322a60c0433c85af080e04fc00e825106ee292a0c2c4bf0001060e04e828282ef308c000414988020b7419b414582ee1792088c2b70221033e067889a826700941ba4115804a0832083c6a10a45039e1c0835881c70f6c0e540df82ce103a057c0af0719036e35e8482819b04ec083409b82760d12021c20d0012057c09d831500ae0be4160834d068229542da80730086009418f8aa315ea019406f87650f5e03340e0871d018a026c13589a51c0a45d4232865d07310336004802514420c7c17c834d068201cc0af8057019a3814620809b1eee06e421840cd82760c5457a82f91546037c35a8a21063e29541a6815f0562015c0cb8a7d04ca09ac49a80bf106a1b140dc85490266060c0c48185086224c437a88a905f62e8c0fc82eb0f2608ec7e0404385f20c54106834d068201cc02b80090276036c01286ab00862abc1b887650f5e1d2c5858aaf01be0ec48f38a8f16020e640a4848b04a6310a021c0cd06ba010c5738aff151a2a6c1b886210c821d943b586030f5e2282066c5fb01be010a039c9e313ae061c4f285fb0622010a02bc20d078a01cc1a085d70baa002409d82b1010607ec0c580570cc2033429581b30d8903360128197063e0fcc7bb8277022a2dac0664057810601cc1a0834d05820a0401285d70baa15d40048573027605cc2b282f903d2039c04d80e300ae065418f814507e6064c1cd4195832a17940e083ad0856064c295419582ee07041d6842b0b0a064e14387670d3614120bbc0bf092621ba08aca210bca228c05f407383f604ec10685730aea17542eb828100e6045433087670e7a1a6c34c82670a0a16b485f82d680e704ec0fd831b029e083403983c501062a7a039c281004a15d40048573078a0c7c1f988b700e5018618d8ff9181a0a04030852110550516062814482c308b40b08386829709b40474143872a25a450e80a9035904f66dc82b91a0104ae6b58186823b0f048324119a0ca091a02cc02508d900860cb8328801f003c6ec401f8c0e33fa007c52d1b41002600485b3000a18ac14083bf1181002602c85b3003e046408e8bf3001e23a479c845d0a820ee400088db131a07640fd8f93001208a2007c11d17e60a0407586c500420c54007832d0611008608e8bf3050223040b88ff90b66176418d802108b60b6c7d8402180420d5a08ec82106ee0efc325411980b205cc08c83c31a7e3ce208ccbf305020f0446040e58bae18a202cc1190d7a1ae434785b3003e04ec1ac8355027a01640a182c506c203943088338823316cc00a85d88203006c21780a100960a0400d842f0d7222142da88c10cde1d9c14b83f70b0e0b7c17189a4817706e40f991ab09e501ce2b282870007000c30d868080af28d45108a11146617ec92e844a802b05ac41080bb0029005e21780a10231005617e8169078a05ac00085570276020c789822704f604ac00a8193023a005c039879b156e13c420e401782763c4c0b483c502d600042ab822901060bf40b2822704f604ac00a8193023a05640f182f30aca10bc88986810c36005c24c81f71466453c5084017842626041254015878a05a40b580010aae0bf409d816500ae3c4c113812b002e0054080842f16a210d2095c165029504060b5816502d20f14000855702763c4c113814b02d20f140b580010aae04ec789822704f60bf42b2802500e61e6c0f8828902020da205dc16b10420bf40b483c50002155c0b2813b0106009409e81430d160cd40bb80bb032a01cc55b812b09ea1a9409084bb0bd61a02095c13b12d207c409584c914120d2414481b10d6a21120cac33502ca056409d842f086a028425a81948177064c1a1811d09e602ec21a84f5156d015e2ab8056876f35c412bc25719510ec65578b0b02022c020b0c1f902c1)) (q (ReplayFast.packedGroup 6 0xa0447280ba803b006c0018037002a13cc21183a31ff200040a6801d05822b1c10380e103ae11ec263401d806e0d6200ac0150036000421883a10012428454a801b002a184c11f83a1006e1b6c16780e706aa0e0c7c94015802a006c0008431006e0a041ac88e5003a162c69d8334803b005401b800300360d541d1814d003a3fe4000824306720e3c1c1893104be08ec510401d82d600561e38015042600dc11d801505f23e4c0018ff9006e097c1c7883d09860c34185847b05a2295a00ac003042a00541e3801d0086012c5fb8015078e007402180370056186442d402b800200dc012838f1bd632dc63480f503020744102802a8097000c7fc803708f60b6c7c982af04bd010e0a78003042a00dc40f82f7016e0d4c23d9084802b0f1c0018037004a000400a8b8b032633fc00e829f04be36a407a883d0922093a00ac003006e000400e801519fe0b4412f829f1b52067c23d818912dd007601b823b13ad005600d82b100023aec2188003001200746859175002a049402184a31bd603dc6ef40438036000421880370012444c49880dc803b006c0008431000600dc01280430cd2141c702865d12f2067c00e80651eed010e01b838f0036000421880150ca600dc4dc838e802b05c4362826b0ddd000e1e583c5002a015c021833300060ddc00d8037000210bc21a83e909e6012c08980030106006c000843506ee0efc0b8810080af010c199801b00020f9437040438006006c00480010a4a010c0b383c90102056c042816d085e02cc0508283019e0fdc23a846b01ca04a2021c083008601f401b800306ee058400d808305f215940128001002a0f140d18435177e315412480f502a204dc0de80c1037d010e29280030036002400083c502be05c4093842e80070f142b2801b000210bc21a8043079600540418073000612bc02b400380860f2c00d8015010601cc2ea85d7000210d42b2803709e61d9c03b89c9000501ce2ea85d70036000421785730aea009410987f100e6024c3b3820a8127061c0df830d02a101ce11183e50545015e4e481a28087006c0008435085e00dc002827b040613cc25a85f30be900de05283c500360fe40218093014a0e8c00084a702a6108c103805705020cf401b40578036010c05283f9012600041d184a702a6108c103861920e213b4065827b0fe201ca021c3770036015c05283a3181a0a0405c817302be010c4578b8b081620ac15080da8173015c60686b902e6010c1a840a58172029402bc37700ad02e600d80a5000210bc004843509d2444c05c80d9079a0ddc0fd815f01422e74031827681b305cc05240b980360294000842f001202e402f81fb01be056c050826b01d902e60048c22814b006c1fc8093014a0f340658252814b006c1fc809309b101f603e801a80cb102c11540618bde37c2019c16500920bb2015c1bb028204c423382aa803b00042e186691c0a213c52681e91885006e00d8001014a33ac0128033077200740b98377014a00ac00d8ff9184e0b3417f82b500c208445b8861900ca18ac20a4065803a0be40f880650ec21cac3b288010d6a169c2da82d516663df40e39257032100ce1dc801d02e60ddc052802b00360c540218025006611a40308104806700ac315801b09f2070c01940a583622b2c560801d06ee02e456686b9014902e600e8377153a0be490385fb156d0296606802b878a00aa019c001017100ae00d800119d6009400e856500120b340f88377051206c441c8368803b006c000802500561f141e38001004a006c01587c501de0f1400482cd003a41c2015c009004a03bc166827b0d7a006c25f802b03e20c14540820301b2101c0528033133502960a78001010a02043d683010bb215d4052402b821a0024012801b000200ac09f83c3036205240f28ab2827f0004015802500120b3420382dd032903be09f802b0002006c07784bf08222a74004802506d607c435a806d03622acc06b907f080d04fe0778009004a0dac086c185097e0024012801b1f6e0c7c1e685750ae6020c00a89c9176e175c2ea84b10d3618642d640ef8012009400d800106d6388200dc0090035018600080ee8037006c03040cf830603ca030c4070049006e0308009021a006c0128001019e292c16640cf821a000441a801b004600941bb8a55181a1ae41668231107609ac067860d1e7a1b12067c10d0002295400d8023106a00941668231107609ac1bb8c0d0d723fe41f7830f0a3a326c8a081b9019e24c2086c03300c300242d040338012000400a8083004a0f140f1401b879600242d08173001200940008499059a004412285d90d7a0daa000c001003600ac03f401b82e60006030803300120004041856505f2006c0538163027e06640b08015077e05c40d1824b0992109c128810d03ee0ec417c816104e225945568aa123f218742fd85591cc6344440384890e0e1ec4818849e84e30be406087fb12ee1d943b4874b0e0e41e40d38a8d025a0c54538425193ba271c4f180c113c9092e2b281a302c2020c215852b08ca049412889dd138e092c4f2425181060be42b281a30a56119408682f90aca068c0fb83b102c2020c1258965155a478c26d85fb062a0cc4707424b85f203043fd89770eca41243d78a7111220c5454641f7954e06f457f85b91601068e57a89d71546060440683628333) (ReplayFast.packedGroup 6 0x299c2338021232a29cc35d834b067e258452884cf0766169c2d585c50b8e1d9c51e80d51d5900865338a5714d6187453686b300420d2c53982550cbe165c4fc402194ce29ac30e8a6d0d662584267802114e622f440e83b30f72171c8b94021899e1874359865b04aa184c279865f186a10ea008c26d006d003e10b8053161d002e68682b91bdd000e0078003007e057400583f902e60f1c1e5802905262ed40b4822f17021de437e803d0fb20f040049065000a05bc34f806501e6031c18b810b032e0d2c30982b1025d000e00783cb02e600a43ec83c7001605a41e0800920ca10bc21a808502ba02040b78021116e00bc02e80110006162c7de83dd031900a60b4800904d605cc30c867900be0f04832800500160f1c042815d02de1c141b9821f046e227c27986a5069219dc3378123153e072c032922113ed003e014898f022a04cc1e3800b0076003c21780a31eee0de482e8fbb0c8900ee0079220805300a4031400b8016024c014c11d0011002e0b981150f4a32cc1e3800b069600a42b88969007605a4161403b86920dfc0a1830b049900a66598169069619dc1a480290499002e1e38daf0f4a32cc01d83c1079602140ae80810012010427c81b9068e09ac30987d9016a002c3fc40419966026c2b8814303860dfc4b48ea11d4615ac05780b6801f00646d7800f02d2341c0418047009a123c0208dd6809b376451f80ce808f00646d780411bae123c57a404182ba05bc34f81ec801f003c0238dae801f01041e58173001d01060208d071bba0e243ba87cf0796376429a834f1b1e00d41ec847b1ba900d602c881a805305cc40d4021895e42fc4d7852516e9006603783c700320bf42d240198032011c1dc83c70a8601bc1c8804d005210946838dc918ca36f41c2805508c208246c7810f00ae1df401a80210e61006603783910031011e023806f1bb9011e17e806f005210a46eb806f1a0e12440378029084a0fe46ed8dc90cba15ec0238dd5136212943d1878b0f820f7c271802181120082023c06f078a37640148ddb0cba12441c8804d084a011c0f589db0922033c6e4857b070a14e441990dd2312082451688250fe61c4c2b38af480df0ee4070802907420f141e3806501be00141bb83490d760d2c06c806f00fa01dc02585ff025a20b4688820104da02b206fc3b9078e015c07083c50052019421480e5017a037c12f806281cb011c11640e1a0ca002201ac035025e1bdc78d407992be0742027c7f50ef21b7c0ce819b1e8a013c03c40df80ee136c04a40dd866e32ca000c0010359036e000811881b300041d340d580020a12067c00115e5032e00089e08187000426540c18002030a043c001010d02ee00083968173000411040b7800228c2057c001015d02ce000835a815b000438c40a580020c82050c0010605027600082ee812b000415340938002115203ec00107fd01de000829480e700041ea406580020a42031c001048d0176000822480b700041394057800211b2025c00103b9010e0008fa2807300042bb403780021702019c00115f900ae0008974804b0004581401f800206da00ec00114dd006e0008a98802f0004583401580022c22004c00106e90016000820c8007100c88940018006000435c80051819000600a83770036000c00a86bd0bb216bc2d8827b1ff200dc004899b0742073c00083a513da0a74789882c8003006c00180150d7a17642d885af04f600244cd83a1039e0ee400e8215006e0004838898f004609d45a591c9013e0c9c19d83350862269c27990630bce0c92004c3c70036000c00a86bd0bb216bc0048001003e075c0f08016803f005400d8001085e09ec0048081013a1c1200ec003002a0024036827b0002007414f898f1336275c01b81a90772278c4f285fb003e00cc30989a701c621ba00fc0150036000c35e85d90b6216bc1d081cf074609ec7fc80370002468c19d83a504d224c4437842309e64284103831c803b009407a801d0036000c00a86bd0bb216c42d7827b00da266c1d081cf1ff2007c8d183a50255007e101800304f6266c35e85d90b6200dc0048033105a1ccc83882e4803b000c00a827b00da266c35e85d90b6200dc00480010406007430980330e6641c40058094803b006c00186bd0bb216c42d7827b13360e840e78ff90002468c19d83a504d241c424c898e802b006c0008015086a10bc01b84f3096a0f9c00e800900560be400f80430e0a09ac02d402b806e006c0008015086a000c10a842f09e612d41f38161001200ac021870500b609ac1338e8b093202b2015c0370036000400a8435000610bc27984b507ce3fe400481730d8a0f3403180ed04ce326a00fc003042a0be4745921e803b00dc00d8001002a10d45df8003003a10bc27984b50012275c4f1879d07f2170c015804302d205bc1e0805d0e0a3ecc12489c9003e0274318803904ba099c1358df102aa090459884448087000c00481768057007400a801b004a275c01b8001086a2efc0b9816b0416061a00ec9d70056053c00e402b8c26006c0008015085e00dc21a84f307ce00244eb8003042a00745fb831505ea0a6c7db80f30799007601b81610fe2094200ac01b074200dc00a84f30846007406a81e103ae1b6c87880e0803b007401b801509e600dc1aa80651371007601b8015003a0d64168816502b2))) (q (q (ReplayFast.packedGroup 6 0x1864009803b029a14a404680fc802700141bc8027005e3004114801301f900be00280270c32156c0488052804f001416282cb0c320044005800d06f60d241a3802f001209b4135821d0f060424013830700770124217402f80161864167886f00820b2c0b4802f0a2e00ea017c00d00160044218800b0c320b3c4378041059605a4017803b8086292c0588834805f0d1c1a484f3001209b41bc837b0a2614f425b862707ad0046008845b001a00ba008c00d002200be01780e9012500be005922080230994201832f013e0a0405c805b06f606d41b2400b8022006417e800500160ddc017820f0a8a142c2aa834b068e00c400e8cff1b36368c09c848f018100be008800506ee002c00c8083001a0fcc03582bd00fe1554004844d03660f32008c00d000a002430c82fd001609b4135805706f60de4008810707ae047c35482e70a0606bc34f802f0a8a0ca4215402f980e07aa008c2d103960072006c03d005e0264006805f211200fc00481fb03de086413581f2801b0034004826b04da00f401780050132004446d805706f20dec62e804700d60af401d8083201e01a400e82d10a060ba413c84bd07ad00ee017803d000a1094008882d1681003600688db005e00f401d8009000a109c212801100ae33fc6cd8da3091e011201dc0571b410036008803d005e109404b8427014e0fe401d8bb5009a08cc0288d071bae36bc2479285001a2eac027844680a301341198009000a004406d882d14f9013601d800904da00f40178427000a109404c801111b63764023806b008a12041bd873c808f0be406280cc808b01944168308807700bc002801100620af4416900e80630be41a3803a805f236c02082f90022000c7c99221000a00241bc882d066229f452580da802300f446d801105fa00141bc837b005e020c2ab8009039209b48328117009a0eec09d83491ec900be09d803d00220f8c17e800506f200e408b80f307c200c419d83490e7600bc0248f648063236c008803d05fa010417c8a4b000a0de401c8117106a0f840a38031008a44240ec844300a5004600280470022236c17e922100a2014e17e837706f6010400e804d0236146a008c5830ab60042028c8db05fa21bc1a480a50095011e46d82fd00030004910403d801209ac002803d008e151438e8347018628dc5ae4047800a0ddc01e808311b6000c525804721e224c407f89ce808f00141bb800904da0dec1bc882d02ea3e4c5ae87f70a2619b41c9403d80ae001401e8545068e00d201ec00511b6011c01e837b06f221bc02088350c620024136826b022e01341a383490286021c65d404d80820be400e808f0a35011e004826d11b6155c0e483bf2442113c049403d91b6010417c886f017e0ae400e82d1007a155c002800903920de41bd833b04da047c354810700ea140a01ec00311b620d443780bf00820ae417c8ebb149600f41dc81d88083193c002403d9d76236c2b6886f0bca0514028403b95ca00d60e081af0696007400c82fd0016072c78a852b006a00ec020803d00c101067f58065103500f617e801d0382006400581cb1e2a14ac01a82c9019e0d2c5cb80668077030403040358032070417e800b003a072c78a852b035e07fc01a820f05a62adc77d852512a500d605e80c5001607fc1a5801d05fa072c0e080191e2a14ac01d81d50e3a00d401cc26b001100d600e82fd0396002c0ff834b0382006478a852b19fe00ec06280bd03aa1c7402082ad02160fe46cd803d019e06bc0cb86e70d32130c01a85310a9a0e7a01ac0bd018a1b9c312801d05fa0d2c004803901d600d405984fe8083147c2928517054a1a2c146403b819e0aa40fe878f051e0dec3148d731b4e09bc2cb877680170bf4005403786320072005c33d00fe002c19d833f0c25002e00c833b003a015c004833d067e038c035837b0396052c0c5825d0a8a0fe4034800b006e48c47a58d6b01e23bfc1df82b91ae635743b78d9d0afa1c540ef83ab043500de0c580371b3636a477f876f1aba1c5425c82171b3a0efc6d24037827a0ae40ed8d6e801701a467f813d020633e434e84b900160efc681402d88b21abc26e827f0fde20647eb40218c3a46b200ec005005a00744d384c10276000c416401d93f20de400e803714e6165c357802d004207444b0807903ea0714809889d14da28f4530914b01d6269c0f9814f098100de1b688bd13f20de44d381d1005a0be41a5896103ea01e400e802114e21304182803701f603e4069806d11ce055c65940378ad61acc0be86ed0dd21bac37888010eae1c043f78fb9034216442e6845f0d120c8c0888632805b015c01b8003005a33fc00e89a7105a293c5388a6b14ce1acc2b58559100e1ff43d88749112241e4245821101e100de00e802103a2295c37c89a7034a29c2016c1d1003a00b452b86f914e200840d289a6805b007453886b30276258401081d1040629ac30e89a70ad6056431d8a67100e20143af87eb01923cd422f8a61147a05fc0758a6d076a174c52d80ab195500a60018c5c804329c40e88021013a01f42e98008804329b403e845714d600841b681f914ce119c014828120ca11341d483cf093a12a43d989610ed6030c3338a728053119c30e87b90f761efc3d7872f0ed6127c016849d06de074c1d4827d20ca134c1318a3c8043295c5358a6d0d66) (ReplayFast.packedGroup 5 0x7c26d812d004202a430281a6801f003400780cf002a007c0658349015207d400e830b025a17fc15f87470e8a1c1c39481a11eb6069c12c817d004a132411c84b30035003e013856b001a0024000800f003a0d2409b80a903ea004c04a8ae900320042009c3190016000c2df828b0025004604a80c915d1003e2b5800b0616003c01581ab15da060430e81f500e233dc01480110ffd00ae09685ff082618e2014c30b0ad6187467b88070ffe202440287070f621c9c3a0871f0fd6096c11a85930b1e00a4096806501922b5a014c1a105760afc0e6817902f6177c3cf84a0804f00340058003030e27744f28261015218741a489d7003a04b42ff80271da6201c38381a102fa0cfc4e0402786920be4604882d067e1772011c5970012061c054802d038a22744e789df0ba62752006c0090002002c001895512e225dc4b7800d05f20c2c182801d12c620b41628fa6801b0004015856b0d66156440287eb06ee00344bc833f005e01dc064896a801b165c2fd800d0106398200cc0d70de5003e1bb802880030cf41a3800106f607fc1bb813b047a00740618613039500060008347003a0064327886f057204ec05f40018012020c2fb833d06ee0064005825d005e000c07888350002002c41d80231d76003a00cc1970016006417e80090006025c1a380570062070401a8cff18ba020c6b580cb1b36368c6d280ff091e282c01387750b2e1f0c272402f80163aca013c02904ba002c71f8dfd1cba14dc86c839c8027002c83840118b7e1c9c405400d801631cc60c400b8022002c00686e1007218640058041004e00141a4837b106a18c44378013007a09b41134013801618640208039106a18c4437803b002602fc2f2818f005d00f62a1823f21da0ee407080ba807700e430c800b0082009c002834900762f5c43783c50c6220d201cc00904d609b401c800506f20dec330403b80160044006842e807300e457a402f8c32002c0418835004e0b1c00980bf000a0d1c00883f9001a10cc2f281e70ede00bc5d187a10bc211c425191088073002c30c8013017e00e40c785e48073002c30c803910de00ec00980bf0082009c002834706920db4158801107f20034189874f0ea63ba436e8ba3090a24c427983c70946008c21b82eb00f500ee30c800b0106004c05f800506ee292c5d18489078e179201cc00b0c32004c05f848b174500be6b882571b2d009e002801d00261864005837706f60de40178041017e0acc15c802710de0ebc1358134805f0de41bb801d002618640058041017e0acc15c802710de17a4173916f007207ca013c3b70271004e013800506f20044005800d06ee)) (q (ReplayFast.packedGroup 3 0xac4006401185620042004c009170a007200ac2b10bf1004e1a4801c8023003467f400f81c20172006c00d00160bf4050813b01b90036006801d001628cc185898e801b002c17e816b0276007400684351b4201745108a331eca17fc33b8da8801b002c05b816b078a0fb2005c0050003002c00b800d00160044001800f00260002008c1f5037d0006005800d001200045858349067e007401782d9037e2a6c0258ae702fa035c57a8b0d01f5003e4f1800b801a003c00580cb04c2008a005c00f001a002c0018011003a004c06783190bf603c2009c59700160ddc9184011861617f400885970ad60342008c0cf0066) (q (ReplayFast.packedGroup 2 0x140038009001a000c41680150022001451a8a21069604b44ad4007800a0ddc32d800500120034001808b105a001c00a8da88013001401b800b000a004c0398083078a080c00183bf0012003c0908daf14262882009c0050026001451a898f016e28cc2b580031b4a288418285fb140a37bc866882c801b) (ReplayFast.packedGroup 0 0x2800100ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30411 : (runProg 6 (evenMask 217) (s30411,get4 s30411 0) p30411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5345 u86 86) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1928,Z6572,Z1928,Z1928⟩,⟨Z2984,Z7356,Z2984,Z2984⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4426,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5621 u48 48) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2141,Z6826,Z2141,Z2141⟩,⟨(R u63 Z3235 63),(R Z7768 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4771 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1399,(R (R (R Z5859 u48 48) u107 107) u112 112),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7043 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u15 Z634 15),(R (R Z5196 u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7199 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z963,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z963,Z963⟩,⟨Z1944,Z6659,Z1944,Z1944⟩,⟨(R u63 Z3037 63),Z7478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4512,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R (R Z5728 u48 48) u112 112),Z1273,Z1273⟩,⟨(R Z2214 u44 44),(R Z6899 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7827 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4855 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z5960,Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z7106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R Z692 u30 30),(R (R Z5228 u84 84) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1750 100),(R (R Z6199 u18 18) u82 82),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2777,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2777,Z2777⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4202 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5474 u106 106),Z1046,Z1046⟩,⟨Z2003,Z6728,Z2003,Z2003⟩,⟨(R u63 Z3128 63),Z7651,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z286,(R (R Z4636 u48 48) u112 112),Z286,Z286⟩,⟨(R u94 Z1315 94),(R (R (R Z5803 u48 48) u107 107) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2343,Z6929,Z2343,Z2343⟩,Z3317⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u94 Z1532 94),(R Z6023 u118 118),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2570 113),(R Z7152 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3564⟩,⟨⟨(R u94 Z717 94),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6223 u18 18) u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2855,(R (R Z7261 u18 18) u82 82),Z2855,Z2855⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z5562 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z6755 u18 18) u82 82),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z3199 u30 30),(R Z7687 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),Z4708,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,(R (R Z5828 u48 48) u112 112),Z1375,Z1375⟩,⟨(R Z2372 u48 48),(R Z7009 u104 104),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3366⟩,⟨⟨(R u76 Z602 76),(R (R Z5111 u48 48) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6102 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,Z6460,Z1899,Z1899⟩,⟨(R u49 Z2932 49),(R (R Z7280 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,Z6600,Z1932,Z1932⟩,⟨Z2990,Z7369,Z2990,Z2990⟩⟩,⟨⟨Z194,(R (R Z4454 u48 48) u112 112),Z194,Z194⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5636 u106 106) u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2145,Z6847,Z2145,Z2145⟩,⟨(R u63 Z3241 63),(R Z7794 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4782 u84 84) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1407,(R (R Z5870 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6172 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5403 u86 86) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,(R Z6668 u118 118),Z1968,Z1968⟩,⟨Z3073,Z7575,Z3073,Z3073⟩⟩,⟨⟨Z261,(R Z4596 u106 106),Z261,Z261⟩,⟨Z1283,(R (R Z5743 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2317,(R (R Z6904 u18 18) u82 82),Z2317,Z2317⟩,⟨(R u127 Z3263 127),Z7837,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z455,(R (R Z4872 u48 48) u112 112),Z455,Z455⟩,⟨(R u94 Z1479 94),Z5984,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2536 113),Z7114,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3531⟩,⟨⟨(R Z697 u30 30),(R Z5234 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1765,(R (R Z6204 u18 18) u82 82),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R (R Z7237 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4218 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R (R (R Z5495 u48 48) u107 107) u112 112),Z1064,Z1064⟩,⟨(R Z2024 u104 104),Z6738,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7665 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z295,(R (R (R Z4658 u48 48) u106 106) u112 112),Z295,Z295⟩,⟨Z1324,(R (R Z5811 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2348,Z6974,Z2348,Z2348⟩,Z3323⟩,⟨⟨(R u15 Z531 15),(R Z4896 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1539 94),(R (R Z6034 u18 18) u82 82),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2597 49),Z7159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨(R u15 Z728 15),(R (R Z5266 u84 84) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1860 100),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2871,(R (R (R Z7265 u18 18) u82 82) u104 104),Z2871,Z2871⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R Z5569 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2087,(R (R Z6760 u18 18) u82 82),Z2087,Z2087⟩,⟨(R Z3203 u30 30),Z7744,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4716 u48 48) u112 112) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R (R Z5834 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2383,(R Z7018 u104 104),Z2383,Z2383⟩,Z3392⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5161 u48 48) u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6120,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2654,(R (R Z7184 u18 18) u82 82),Z2654,Z2654⟩,Z3618⟩,⟨⟨(R u79 Z751 79),(R (R Z5312 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,Z6535,Z1907,Z1907⟩,⟨(R u113 Z2947 113),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z5369 u48 48) u86 86) u112 112),Z917,Z917⟩,⟨Z1936,Z6619,Z1936,Z1936⟩,⟨(R Z3013 u124 124),(R Z7395 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z218,Z4480,Z218,Z218⟩,⟨Z1257,Z5658,Z1257,Z1257⟩,⟨Z2155,Z6880,Z2155,Z2155⟩,⟨(R u127 Z3249 127),(R Z7813 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1418 u12 12),(R (R Z5886 u18 18) u82 82),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2524 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R (R Z6182 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2762,(R (R Z7221 u18 18) u82 82),Z2762,Z2762⟩,Z3680⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z980,(R (R (R Z5412 u48 48) u86 86) u112 112),Z980,Z980⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6695 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3086,Z7629,Z3086,Z3086⟩⟩,⟨⟨Z268,Z4612,Z268,Z268⟩,⟨Z1288,(R Z5789 u106 106),Z1288,Z1288⟩,⟨Z2327,(R (R Z6909 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u63 Z3268 63),(R Z7842 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4876 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u94 Z1483 94),Z5999,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2541,Z7129,Z2541,Z2541⟩,Z3542⟩,⟨⟨Z706,(R (R Z5241 u84 84) u107 107),Z706,Z706⟩,⟨(R Z1789 u36 36),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),(R (R Z7251 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4232 u84 84) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),(R (R Z5528 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,Z6745,Z2029,Z2029⟩,⟨(R u127 Z3163 127),(R Z7672 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4672 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1338 u82 82),(R Z5816 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2356,(R Z6980 u118 118),Z2356,Z2356⟩,Z3327⟩,⟨⟨(R u79 Z550 79),(R Z4903 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6063,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2621 113),Z7167,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3585⟩,⟨⟨(R u15 Z734 15),(R (R Z5283 u84 84) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,Z6264,Z1873,Z1873⟩,⟨(R Z2884 u24 24),(R (R (R Z7270 u18 18) u82 82) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3793⟩⟩,⟨⟨⟨Z153,Z4372,Z153,Z153⟩,⟨Z1167,(R (R (R Z5582 u48 48) u112 112) u124 124),Z1167,Z1167⟩,⟨Z2108,Z6767,Z2108,Z2108⟩,⟨Z3215,(R (R Z7752 u104 104) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z354,(R Z4751 u84 84),Z354,Z354⟩,⟨Z1389,(R (R Z5845 u106 106) u124 124),Z1389,Z1389⟩,⟨(R (R Z2396 u106 106) u112 112),Z7026,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3397⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z5179 u48 48) u107 107) u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6136,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),(R (R Z7189 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3633⟩,⟨⟨(R u79 Z755 79),(R Z5327 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1919,(R Z6544 u104 104),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5385 u86 86),Z941,Z941⟩,⟨Z1940,(R Z6632 u104 104),Z1940,Z1940⟩,⟨(R (R Z3017 u106 106) u124 124),Z7433,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4500 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R (R Z5702 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2204,Z6891,Z2204,Z2204⟩,⟨(R u127 Z3253 127),(R Z7817 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1432 76),Z5939,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2528 113),Z7062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3505⟩,⟨⟨Z676,(R Z5222 u84 84),Z676,Z676⟩,⟨(R Z1734 u36 36),(R (R Z6188 u18 18) u82 82),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2769,(R (R Z7226 u18 18) u82 82),Z2769,Z2769⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4176 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5417 u86 86) u124 124),Z1023,Z1023⟩,⟨Z1978,(R Z6712 u118 118),Z1978,Z1978⟩,⟨(R Z3095 u44 44),Z7646,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z275,(R Z4621 u106 106),Z275,Z275⟩,⟨Z1304,(R Z5799 u106 106),Z1304,Z1304⟩,⟨Z2339,(R (R Z6914 u18 18) u82 82),Z2339,Z2339⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z485 u12 12),Z4880,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1499,Z6008,Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z7135 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨(R u94 Z713 94),(R (R Z5245 u84 84) u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z6218 u18 18) u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2847 127),(R (R Z7256 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z5552 u106 106),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2046,(R (R Z6749 u18 18) u82 82),Z2046,Z2046⟩,⟨Z3175,(R Z7683 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),(R Z4692 u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5820 u106 106),Z1366,Z1366⟩,⟨Z2366,Z6995,Z2366,Z2366⟩,Z3353⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5079 u86 86),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6087,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2632 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R Z6424 u104 104),Z1892,Z1892⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7275 u18 18) u82 82) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4406 u48 48) u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1216 88),(R Z5601 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6819,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3224 u118 118),Z7758,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4764 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1394,(R Z5851 u106 106),Z1394,Z1394⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7037 u18 18) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3417⟩,⟨⟨(R u15 Z619 15),(R (R Z5189 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6148,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2700,(R (R Z7194 u18 18) u82 82),Z2700,Z2700⟩,Z3641⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,Z6559,Z1924,Z1924⟩,⟨Z2968,(R Z7336 u104 104),Z2968,Z2968⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z5346 u86 86) u107 107),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,Z6579,Z1929,Z1929⟩,⟨Z2986,Z7358,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z178 76),Z4438,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5623 u124 124),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2142,(R Z6827 u118 118),Z2142,Z2142⟩,⟨(R u63 Z3237 63),Z7783,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4775 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R (R Z5863 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7044 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨(R u79 Z645 79),(R (R Z5197 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6164 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z5400 u86 86) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z6660,Z1955,Z1955⟩,⟨(R u127 Z3057 127),Z7485,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4538 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1274,Z1274⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4857 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),(R (R Z5962 u18 18) u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z7108,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524⟩,⟨⟨(R Z694 u30 30),(R (R Z5229 u84 84) u107 107),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1751 100),(R (R Z6200 u18 18) u82 82),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2778,(R (R Z7234 u18 18) u82 82),Z2778,Z2778⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4204 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,(R (R Z5477 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2015,(R (R Z6731 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u63 Z3136 63),Z7656,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z288,Z4637,Z288,Z288⟩,⟨Z1318,(R Z5804 u107 107),Z1318,Z1318⟩,⟨Z2344,Z6961,Z2344,Z2344⟩,Z3318⟩,⟨⟨(R u76 Z499 76),(R (R Z4892 u107 107) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u94 Z1533 94),(R Z6024 u118 118),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2575 113),(R Z7154 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨Z719,(R Z5259 u84 84),Z719,Z719⟩,⟨(R u100 Z1854 100),(R (R Z6224 u18 18) u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2859,(R (R Z7262 u18 18) u82 82),Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z5566 u106 106) u107 107),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z6756 u18 18) u82 82),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z3200 u30 30),Z7740,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4710 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,Z5829,Z1376,Z1376⟩,⟨Z2373,Z7012,Z2373,Z2373⟩,Z3375⟩,⟨⟨(R u76 Z603 76),(R (R Z5123 u48 48) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6103 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R (R Z7180 u18 18) u82 82),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5308 u48 48) u84 84) u112 112) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,Z6464,Z1901,Z1901⟩,⟨(R u113 Z2940 113),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z6604 u104 104),Z1933,Z1933⟩,⟨Z2998,(R Z7380 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4456 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5639 u48 48) u107 107) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2146,(R Z6868 u104 104),Z2146,Z2146⟩,⟨(R u63 Z3242 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z406,(R Z4785 u86 86),Z406,Z406⟩,⟨Z1409,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5202 u84 84) u86 86) u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6174 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4034 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R (R (R Z5404 u48 48) u86 86) u107 107) u112 112),Z969,Z969⟩,⟨(R (R Z1971 u104 104) u118 118),Z6670,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3075,(R Z7595 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z262,Z4604,Z262,Z262⟩,⟨Z1285,(R (R Z5747 u48 48) u112 112),Z1285,Z1285⟩,⟨Z2318,(R (R Z6905 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3264,Z7839,Z3264,Z3264⟩⟩,⟨⟨Z459,Z4873,Z459,Z459⟩,⟨(R u94 Z1480 94),Z5991,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2537 113),Z7115,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨Z702,(R Z5236 u84 84),Z702,Z702⟩,⟨(R Z1786 u36 36),(R (R (R Z6205 u18 18) u82 82) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z7248 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4220 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1065,Z5510,Z1065,Z1065⟩,⟨(R Z2025 u104 104),Z6740,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7669 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1326 94),(R (R (R Z5812 u48 48) u112 112) u124 124),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2353,(R Z6975 u104 104),Z2353,Z2353⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4898 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1542 94),(R (R Z6035 u18 18) u82 82),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2598 49),Z7160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨(R u15 Z730 15),(R Z5267 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6230 u18 18) u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2881 u24 24),(R (R Z7266 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4354 u48 48) u112 112),Z139,Z139⟩,⟨(R u88 Z1161 88),(R (R (R Z5573 u48 48) u107 107) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R (R Z6761 u18 18) u82 82),Z2095,Z2095⟩,⟨Z3209,(R Z7746 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4718 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1383,(R (R Z5838 u106 106) u107 107),Z1383,Z1383⟩,⟨Z2384,(R (R Z7020 u104 104) u118 118),Z2384,Z2384⟩,Z3393⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5168 u48 48) u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6131,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z7185 u18 18) u82 82),Z2665,Z2665⟩,Z3619⟩,⟨⟨(R u79 Z752 79),(R Z5318 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z6536,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z5371 u86 86) u124 124),Z922,Z922⟩,⟨Z1937,(R Z6623 u118 118),Z1937,Z1937⟩,⟨(R (R Z3014 u106 106) u124 124),Z7424,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4484,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R (R Z5659 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2156,(R Z6881 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3250 127),Z7814,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4797 u86 86) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1420 u12 12),(R (R Z5887 u18 18) u82 82),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2525 113),Z7056,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),(R (R Z5207 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1729,(R (R Z6183 u18 18) u82 82),Z1729,Z1729⟩,⟨Z2766,(R (R Z7223 u18 18) u82 82),Z2766,Z2766⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R (R (R (R Z5413 u48 48) u86 86) u112 112) u124 124),Z990,Z990⟩,⟨(R Z1975 u118 118),(R Z6696 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3092 u44 44),(R Z7630 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z269,(R Z4616 u124 124),Z269,Z269⟩,⟨Z1291,(R (R Z5792 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2329,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3269 63),Z7850,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4877 u107 107),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1490,Z6000,Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z7131,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3543⟩,⟨⟨(R u94 Z707 94),(R Z5242 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1797 100),(R (R Z6210 u18 18) u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2840 127),(R (R Z7253 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5533,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2033,(R Z6746 u118 118),Z2033,Z2033⟩,⟨(R u127 Z3164 127),Z7674,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R Z4676 u107 107),Z300,Z300⟩,⟨Z1341,(R (R Z5817 u106 106) u107 107),Z1341,Z1341⟩,⟨Z2357,Z6981,Z2357,Z2357⟩,Z3328⟩,⟨⟨(R u79 Z555 79),(R Z5064 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1549 94),Z6064,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2622 113),Z7169,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3586⟩,⟨⟨(R u15 Z735 15),(R Z5284 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z6411,Z1885,Z1885⟩,⟨(R Z2885 u24 24),(R (R Z7271 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4374,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1168,(R (R Z5583 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2109,(R Z6777 u118 118),Z2109,Z2109⟩,⟨(R u94 Z3216 94),(R Z7753 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z364,Z4754,Z364,Z364⟩,⟨Z1390,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1390,Z1390⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7032 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3399⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5183 u48 48) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1629 u30 30),Z6139,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2679 100),(R (R Z7190 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3635⟩,⟨⟨(R u79 Z757 79),(R Z5329 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,Z6547,Z1920,Z1920⟩,⟨(R u113 Z2958 113),Z7295,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R (R Z5386 u48 48) u86 86) u112 112),Z943,Z943⟩,⟨Z1941,(R Z6640 u104 104),Z1941,Z1941⟩,⟨Z3018,Z7450,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,(R (R (R Z5703 u48 48) u112 112) u124 124),Z1264,Z1264⟩,⟨Z2209,Z6893,Z2209,Z2209⟩,⟨(R u127 Z3254 127),(R Z7819 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4819 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5947 u118 118),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2529 113),Z7067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3506⟩,⟨⟨Z678,(R Z5223 u84 84),Z678,Z678⟩,⟨(R Z1735 u36 36),(R (R Z6194 u18 18) u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2773,(R (R Z7228 u18 18) u82 82),Z2773,Z2773⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5424 u106 106),Z1025,Z1025⟩,⟨Z1983,(R (R Z6714 u18 18) u82 82),Z1983,Z1983⟩,⟨(R Z3096 u44 44),Z7648,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z277,(R Z4628 u107 107),Z277,Z277⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R Z5800 u106 106) u124 124),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2340,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2340,Z2340⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1527 94),Z6015,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2547 49),Z7136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3560⟩,⟨⟨(R u94 Z714 94),(R Z5246 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1847 100),(R (R Z6219 u18 18) u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2849 127),(R (R Z7257 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4278 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z5555 u48 48) u112 112),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z6751 u18 18) u82 82),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3177,Z7684,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4694 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R Z5822 u106 106),Z1369,Z1369⟩,⟨Z2367,Z6997,Z2367,Z2367⟩,Z3355⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,Z6091,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),(R (R Z5297 u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z6428,Z1893,Z1893⟩,⟨Z2912,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z2912,Z2912⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4408 u48 48) u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z5604 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z6822 u104 104),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3232 63),Z7763,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4766 u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1395,(R (R (R Z5853 u48 48) u107 107) u112 112),Z1395,Z1395⟩,⟨Z2401,(R (R Z7038 u18 18) u82 82),Z2401,Z2401⟩,Z3418⟩,⟨⟨(R u15 Z620 15),(R (R Z5193 u84 84) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6155,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2706 49),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5339 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1925,(R Z6563 u118 118),Z1925,Z1925⟩,⟨Z2977,Z7339,Z2977,Z2977⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,Z6580,Z1930,Z1930⟩,⟨Z2987,Z7361,Z2987,Z2987⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4446 u107 107),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5632 u106 106) u107 107),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2143,Z6828,Z2143,Z2143⟩,⟨(R u63 Z3238 63),Z7786,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4777 u84 84) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1403,(R (R Z5865 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7045 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3455⟩,⟨⟨(R u79 Z646 79),(R (R Z5199 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R (R (R Z5401 u86 86) u106 106) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1957,Z6663,Z1957,Z1957⟩,⟨(R u127 Z3062 127),(R Z7486 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R (R Z4540 u48 48) u112 112),Z244,Z244⟩,⟨Z1277,(R (R Z5736 u106 106) u124 124),Z1277,Z1277⟩,⟨Z2300,(R (R Z6901 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z7829 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),(R (R Z5963 u18 18) u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),(R Z7111 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3525⟩,⟨⟨(R Z695 u30 30),(R Z5230 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1754 100),(R (R Z6202 u18 18) u82 82),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2779,(R (R Z7235 u18 18) u82 82),Z2779,Z2779⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z5484 u48 48) u112 112),Z1049,Z1049⟩,⟨Z2016,Z6735,Z2016,Z2016⟩,⟨(R u63 Z3140 63),(R Z7660 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z291,Z4640,Z291,Z291⟩,⟨(R u94 Z1320 94),(R (R Z5807 u48 48) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2345,Z6972,Z2345,Z2345⟩,Z3319⟩,⟨⟨Z502,(R (R Z4894 u48 48) u112 112),Z502,Z502⟩,⟨(R u94 Z1536 94),Z6028,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7156 u104 104) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3568⟩,⟨⟨(R u15 Z726 15),(R (R Z5261 u84 84) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2862,(R (R (R Z7263 u18 18) u82 82) u118 118),Z2862,Z2862⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4304 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R Z5567 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2083,Z2083⟩,⟨(R Z3201 u30 30),(R Z7741 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4712 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1377,(R (R Z5832 u48 48) u112 112),Z1377,Z1377⟩,⟨(R Z2374 u48 48),(R Z7014 u118 118),(R Z2374 u48 48),(R Z2374 u48 48)⟩,Z3378⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5144 u48 48) u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6104 u18 18) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,(R Z6468 u104 104),Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R (R Z7282 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,Z6608,Z1934,Z1934⟩,⟨Z3009,Z7387,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z201 1),(R Z4462 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R (R (R Z5648 u48 48) u112 112) u124 124),Z1235,Z1235⟩,⟨Z2153,Z6870,Z2153,Z2153⟩,⟨(R u63 Z3247 63),Z7804,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4788 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z5872 u124 124),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R (R Z7050 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3463⟩,⟨⟨(R u79 Z657 79),(R (R Z5203 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6175 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),(R (R Z7219 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,(R (R (R Z5408 u48 48) u86 86) u112 112),Z978,Z978⟩,⟨(R Z1972 u104 104),Z6672,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3082,Z7596,Z3082,Z3082⟩⟩,⟨⟨Z263,(R (R Z4606 u48 48) u112 112),Z263,Z263⟩,⟨Z1286,(R (R (R Z5748 u48 48) u112 112) u124 124),Z1286,Z1286⟩,⟨Z2319,(R (R Z6907 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z7840 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z478,(R Z4874 u124 124),Z478,Z478⟩,⟨(R u94 Z1481 94),Z5992,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2538 113),(R Z7116 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3538⟩,⟨⟨(R u94 Z703 94),(R Z5238 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1787 u36 36),(R (R (R Z6206 u18 18) u82 82) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),(R (R Z7249 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4226 u84 84) u106 106),Z88,Z88⟩,⟨(R Z1070 u86 86),(R Z5514 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),Z6742,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),(R Z7670 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4664 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1327 94),(R (R Z5813 u48 48) u112 112),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2354,Z6978,Z2354,Z2354⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1545 94),(R (R Z6036 u18 18) u82 82),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2607 49),(R Z7161 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3579⟩,⟨⟨(R u15 Z731 15),(R (R Z5278 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6231 u18 18) u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2882 u24 24),(R (R Z7268 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4356 u48 48) u112 112),Z141,Z141⟩,⟨(R u88 Z1162 88),(R (R Z5577 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2102,Z2102⟩,⟨(R u94 Z3210 94),Z7747,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z349,(R (R Z4720 u48 48) u112 112),Z349,Z349⟩,⟨Z1387,(R (R (R (R Z5839 u48 48) u106 106) u107 107) u112 112),Z1387,Z1387⟩,⟨Z2394,(R Z7021 u104 104),Z2394,Z2394⟩,Z3394⟩,⟨⟨(R u76 Z608 76),(R Z5173 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R (R (R Z7186 u18 18) u82 82) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3620⟩,⟨⟨(R u79 Z753 79),(R (R Z5320 u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z6539,Z1912,Z1912⟩,⟨(R u113 Z2953 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R Z5383 u86 86) u106 106),Z938,Z938⟩,⟨Z1938,(R Z6624 u118 118),Z1938,Z1938⟩,⟨(R (R Z3015 u106 106) u124 124),Z7430,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4496,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1260,Z1260⟩,⟨(R Z2159 u44 44),(R (R Z6884 u18 18) u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7815 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4809 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1423 76),Z5914,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2526 113),Z7058,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨Z669,(R (R Z5215 u84 84) u106 106),Z669,Z669⟩,⟨Z1730,(R (R Z6184 u18 18) u82 82),Z1730,Z1730⟩,⟨Z2767,(R (R Z7224 u18 18) u82 82),Z2767,Z2767⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4172,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6697,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3093,Z7644,Z3093,Z3093⟩⟩,⟨⟨Z270,Z4617,Z270,Z270⟩,⟨Z1292,(R Z5797 u106 106),Z1292,Z1292⟩,⟨Z2330,(R (R Z6911 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R Z7851 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4878,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1491,(R Z6004 u104 104),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z7133,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3553⟩,⟨⟨Z708,(R (R (R Z5243 u48 48) u84 84) u112 112),Z708,Z708⟩,⟨(R u100 Z1798 100),(R (R Z6211 u18 18) u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2841 127),(R (R Z7254 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R Z5535 u106 106),Z1075,Z1075⟩,⟨Z2034,Z6747,Z2034,Z2034⟩,⟨(R u127 Z3165 127),Z7677,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4678 u48 48) u107 107) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R Z5818 u106 106),Z1343,Z1343⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,Z3351⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6067,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2623 113),(R Z7170 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3587⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z6416,Z1886,Z1886⟩,⟨(R u88 Z2892 88),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4378,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1171,Z5587,Z1171,Z1171⟩,⟨Z2128,Z6781,Z2128,Z2128⟩,⟨(R u94 Z3219 94),Z7755,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z366,(R Z4761 u106 106),Z366,Z366⟩,⟨Z1392,(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),Z1392,Z1392⟩,⟨(R Z2398 u112 112),Z7033,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3412⟩,⟨⟨(R u76 Z612 76),(R (R Z5187 u48 48) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6140,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u100 Z2685 100),(R (R Z7192 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨(R u15 Z760 15),(R Z5331 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,Z6548,Z1922,Z1922⟩,⟨Z2961,Z7320,Z2961,Z2961⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5388 u86 86) u124 124),Z960,Z960⟩,⟨Z1942,(R (R Z6648 u104 104) u118 118),Z1942,Z1942⟩,⟨(R u63 Z3024 63),Z7452,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4504,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,(R (R Z5721 u48 48) u112 112),Z1265,Z1265⟩,⟨(R Z2210 u44 44),Z6895,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7821 u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4822 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z7070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510⟩,⟨⟨Z684,(R Z5224 u84 84),Z684,Z684⟩,⟨(R Z1736 u36 36),(R (R Z6195 u18 18) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2774,(R (R Z7229 u18 18) u82 82),Z2774,Z2774⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4190 u84 84) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R (R Z5427 u48 48) u112 112),Z1026,Z1026⟩,⟨Z1989,Z6715,Z1989,Z1989⟩,⟨(R Z3097 u44 44),Z7649,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z282,Z4632,Z282,Z282⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5801 u106 106),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2341,(R (R Z6916 u18 18) u82 82),Z2341,Z2341⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z488 76),(R (R Z4887 u106 106) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u94 Z1529 94),Z6016,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2549 49),Z7146,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨Z715,(R Z5249 u84 84),Z715,Z715⟩,⟨(R u100 Z1848 100),(R (R Z6220 u18 18) u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2850 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4280 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5558,Z1129,Z1129⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z6752 u18 18) u82 82),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3194,(R Z7685 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4696 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R (R (R Z5824 u48 48) u107 107) u112 112),Z1370,Z1370⟩,⟨Z2368,(R Z6999 u118 118),Z2368,Z2368⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5086 u86 86) u124 124),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6095 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5299 u48 48) u84 84) u107 107) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4420,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1218 88),(R Z5606 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2134 u106 106),Z6823,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3233 63),(R Z7764 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4768 u84 84) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1396,(R (R (R Z5857 u48 48) u107 107) u112 112),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7040 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨(R u15 Z621 15),(R (R Z5194 u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z6156,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2707 49),(R (R Z7196 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R u79 Z786 79),(R Z5341 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,(R Z6564 u118 118),Z1926,Z1926⟩,⟨Z2978,(R Z7341 u118 118),Z2978,Z2978⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5350 u86 86) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,Z6591,Z1931,Z1931⟩,⟨Z2989,(R Z7363 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4450,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2144,Z6842,Z2144,Z2144⟩,⟨(R u63 Z3239 63),Z7793,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1405,(R (R (R Z5869 u48 48) u112 112) u124 124),Z1405,Z1405⟩,⟨(R u49 Z2509 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3456⟩,⟨⟨(R u79 Z647 79),(R (R Z5200 u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6170 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5402 u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R Z6667 u118 118),Z1959,Z1959⟩,⟨(R (R Z3068 u107 107) u124 124),Z7568,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z247,(R Z4546 u124 124),Z247,Z247⟩,⟨Z1282,(R (R (R Z5739 u48 48) u107 107) u112 112),Z1282,Z1282⟩,⟨Z2303,(R (R Z6902 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4869 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1478 94),(R (R Z5964 u18 18) u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2535 113),Z7112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3528⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5231 u48 48) u84 84) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1763 u106 106),(R (R Z6203 u18 18) u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,(R (R (R Z7236 u18 18) u82 82) u118 118),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4210 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5493 u106 106),Z1063,Z1063⟩,⟨Z2019,Z6736,Z2019,Z2019⟩,⟨(R u127 Z3151 127),Z7663,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4648,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1321 94),Z5808,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2347,Z6973,Z2347,Z2347⟩,Z3320⟩,⟨⟨(R Z510 u106 106),Z4895,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1538 94),Z6031,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2594,(R Z7157 u104 104),Z2594,Z2594⟩,Z3569⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2865,(R (R Z7264 u18 18) u82 82),Z2865,Z2865⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4312 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,(R (R Z6758 u18 18) u82 82),Z2084,Z2084⟩,⟨(R Z3202 u30 30),Z7742,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4714 u48 48) u112 112) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R (R (R Z5833 u48 48) u112 112) u124 124),Z1381,Z1381⟩,⟨Z2382,Z7015,Z2382,Z2382⟩,Z3380⟩,⟨⟨(R u76 Z605 76),(R Z5158 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R (R Z7182 u18 18) u82 82),Z2652,Z2652⟩,Z3617⟩,⟨⟨(R u79 Z750 79),(R (R Z5310 u84 84) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,Z6472,Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R (R Z7287 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5364 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1935,Z6616,Z1935,Z1935⟩,⟨(R (R Z3012 u106 106) u124 124),Z7394,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4466,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5649 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2154,Z6873,Z2154,Z2154⟩,⟨(R u127 Z3248 127),Z7807,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4790 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1415 u12 12),Z5882,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u49 Z2518 49),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3464⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6176 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2757,Z2757⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z5410 u86 86) u124 124),Z979,Z979⟩,⟨(R (R Z1973 u104 104) u118 118),Z6691,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3084,Z7622,Z3084,Z3084⟩⟩,⟨⟨Z267,(R (R Z4608 u48 48) u112 112),Z267,Z267⟩,⟨Z1287,(R (R Z5749 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2326,(R (R Z6908 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z7841,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4875,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u94 Z1482 94),Z5995,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2540 113),Z7117,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3540⟩,⟨⟨(R u94 Z705 94),(R (R Z5240 u84 84) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z6207 u18 18) u82 82) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4228 u84 84) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),(R (R Z5517 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),Z6744,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3162 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4668 u106 106) u124 124),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 Z1333 94),(R Z5814 u124 124),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2355,Z6979,Z2355,Z2355⟩,Z3326⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4900 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6056,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3581⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z6232 u18 18) u82 82),Z1871,Z1871⟩,⟨(R Z2883 u24 24),(R (R Z7269 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3774⟩⟩,⟨⟨⟨Z147,Z4370,Z147,Z147⟩,⟨(R u88 Z1165 88),(R (R Z5581 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,(R (R Z6763 u18 18) u82 82),Z2104,Z2104⟩,⟨(R u94 Z3213 94),(R Z7750 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z353,(R Z4732 u124 124),Z353,Z353⟩,⟨Z1388,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1388,Z1388⟩,⟨(R (R Z2395 u106 106) u112 112),Z7023,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3395⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6135,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2670 u36 36),(R (R Z7187 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3632⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,Z6540,Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5384 u86 86) u107 107),Z940,Z940⟩,⟨Z1939,Z6628,Z1939,Z1939⟩,⟨(R Z3016 u106 106),Z7431,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4498 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,(R Z5692 u106 106),Z1261,Z1261⟩,⟨(R Z2162 u44 44),Z6889,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3252 127),Z7816,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1426 76),Z5915,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2527 113),Z7059,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3503⟩,⟨⟨Z671,(R (R (R Z5218 u48 48) u84 84) u112 112),Z671,Z671⟩,⟨(R Z1733 u36 36),(R (R Z6186 u18 18) u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2768,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2768,Z2768⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4174 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5415 u86 86) u124 124),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1977,(R Z6703 u118 118),Z1977,Z1977⟩,⟨(R Z3094 u44 44),(R Z7645 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z272,Z4620,Z272,Z272⟩,⟨Z1298,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1298,Z1298⟩,⟨Z2331,(R (R Z6913 u18 18) u82 82),Z2331,Z2331⟩,⟨(R u63 Z3273 63),(R Z7852 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z484,(R (R Z4879 u48 48) u112 112),Z484,Z484⟩,⟨Z1492,Z6007,Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z7134,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3557⟩,⟨⟨(R u94 Z711 94),(R Z5244 u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1817 u107 107),(R (R Z6212 u18 18) u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2846 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4246 u84 84) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1086,(R (R Z5538 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2040,(R (R Z6748 u18 18) u82 82),Z2040,Z2040⟩,⟨(R u127 Z3166 127),Z7682,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4680 u48 48) u107 107) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1364,Z1364⟩,⟨Z2365,(R Z6994 u104 104),Z2365,Z2365⟩,Z3352⟩,⟨⟨(R u76 Z594 76),(R Z5075 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6072,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2624 113),Z7171,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1891,Z6420,Z1891,Z1891⟩,⟨(R u88 Z2903 88),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4396 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,Z5599,Z1181,Z1181⟩,⟨(R (R Z2130 u106 106) u107 107),Z6808,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u94 Z3222 94),Z7756,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z374 u24 24),Z4763,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1393,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1393,Z1393⟩,⟨(R Z2399 u106 106),(R Z7036 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3413⟩,⟨⟨Z618,(R (R (R Z5188 u48 48) u112 112) u124 124),Z618,Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6144 u104 104),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7193 u18 18) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3639⟩,⟨⟨(R u15 Z761 15),(R (R Z5333 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6555,Z1923,Z1923⟩,⟨Z2965,Z7333,Z2965,Z2965⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R (R (R Z5393 u48 48) u86 86) u112 112),Z961,Z961⟩,⟨Z1943,(R Z6652 u104 104),Z1943,Z1943⟩,⟨(R u63 Z3025 63),(R Z7473 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4510,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1267,(R Z5723 u124 124),Z1267,Z1267⟩,⟨(R Z2212 u44 44),Z6897,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7822 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4831 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z5956,Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z7101,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3515⟩,⟨⟨Z689,(R Z5226 u84 84),Z689,Z689⟩,⟨Z1737,(R (R Z6196 u18 18) u82 82),Z1737,Z1737⟩,⟨Z2776,(R (R Z7230 u18 18) u82 82),Z2776,Z2776⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4200 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5445,Z1031,Z1031⟩,⟨Z2001,Z6719,Z2001,Z2001⟩,⟨(R u63 Z3127 63),(R Z7650 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z284,(R (R Z4634 u48 48) u112 112),Z284,Z284⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5802 u107 107),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2342,Z6920,Z2342,Z2342⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u76 Z496 76),(R Z4888 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1530 94),Z6019,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2569 113),(R Z7150 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3563⟩,⟨⟨(R u94 Z716 94),(R (R Z5251 u84 84) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6222 u18 18) u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2852 127),(R (R Z7259 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4284 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z5559 u106 106),Z1141,Z1141⟩,⟨(R Z2053 u36 36),(R (R Z6754 u18 18) u82 82),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3198,Z7686,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z5825 u107 107),Z1371,Z1371⟩,⟨(R Z2369 u48 48),Z7000,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3359⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5108 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6096 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,Z6456,Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R (R Z7279 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4422,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1228 88),(R Z5618 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2135 u107 107),Z6825,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3234 63),Z7765,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4770 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7041 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨(R u15 Z622 15),(R (R Z5195 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z6159,Z1659,Z1659⟩,⟨(R u49 Z2712 49),(R (R Z7198 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3645⟩,⟨⟨(R u79 Z787 79),(R Z5343 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,Z6568,Z1927,Z1927⟩,⟨Z2981,Z7342,Z2981,Z2981⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30411 ok30411)
