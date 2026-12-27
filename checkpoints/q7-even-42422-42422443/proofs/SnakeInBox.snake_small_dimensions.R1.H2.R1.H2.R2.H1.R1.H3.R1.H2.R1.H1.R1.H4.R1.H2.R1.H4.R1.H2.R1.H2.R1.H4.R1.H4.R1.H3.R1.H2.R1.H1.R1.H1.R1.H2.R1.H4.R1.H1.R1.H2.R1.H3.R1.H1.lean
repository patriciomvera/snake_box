import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s27193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 756690501989793816) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 129749620613168) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 103359462211632) (lf 16040943791) (lf 16040943791))) (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361715851) (lf 9297996768450533867548) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 7231952413996934955016) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 909828285167910968) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 466965) (lf 7896071250339426730030) (lf 466965) (lf 466965)) (node (lf 138003542139083) (lf 990873288056373268) (lf 138003542139083) (lf 138003542139083)) (lf 139104664395965)) (node (node (lf 3959644179) (lf 8855139796094808195088) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 8855401031261475225664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 828753597881057318) (lf 16443547845) (lf 16443547845)) (lf 3440913))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 11677319192) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 945864779774967878) (lf 127008023109831) (lf 127008023109831)) (node (lf 111225898279994892218925104) (lf 111056043720752) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 9150539909450900865052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 666609716033650700) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 9002956967253887303740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855401021365870575662) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 8707691946493453205524) (lf 16980353243) (lf 16980353243)) (lf 115457138689183988937637950)) (node (node (lf 85835946946058649289785356) (lf 8043564121643404345360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 945847188192903206) (lf 66528037642341) (lf 66528037642341)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3277139) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 13825064984) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 6567671468958578475016) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 6936804531906789441586) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 9731940485) (lf 9731940485)) (node (lf 35737416572945) (lf 7600923341861002149928) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 828739302619283468) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599027) (lf 9003074066341757288518) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 1116999922857476160) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 8855392018564662329398) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 8707745989688981749780) (lf 876645) (lf 876645)) (lf 8658034753)) (node (node (lf 121506572181645) (lf 8855274904083629555728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 9298140911126400680014) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 9002857878166480322602) (lf 15906726091) (lf 15906726091)) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 12349415590) (lf 92369446043676) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 747672311913824264) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028053) (lf 1098976173398556722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 105564055535640) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 6863008546213539004462) (lf 133603213631667) (lf 133603213631667)) (node (lf 135254360342678) (lf 765693303735009300) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672658419772)) (node (node (lf 12282159239) (lf 819734300642705424) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 9150666026733141884986) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 765703203097755686) (lf 1990851) (lf 1990851)) (lf 3227907)) (node (node (lf 778263) (lf 9298086833846011674640) (lf 778263) (lf 778263)) (node (lf 106115557171361) (lf 76972794044428) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177963) (lf 990889780730806320) (lf 16175177963) (lf 16175177963)) (lf 3408183)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 954848888546885656) (lf 12953329821) (lf 12953329821)) (node (lf 15369543813) (lf 891810589130145842) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 1098981670956531760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 756683911430455428) (lf 3342709) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906201741) (lf 8855301932278463594524) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 9002902895471056437256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 101162049732664) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 981877088682983464) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 958485) (lf 9298023799943902789678) (lf 958485) (lf 958485)) (node (lf 1126020867820241098) (lf 6936777493816350752788) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9445872513900345000124)) (node (node (lf 10537361547) (lf 6715371526736136437776) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 9298239982621621616704) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274567) (lf 882796791798988838) (lf 7047274567) (lf 7047274567)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 864791188308672536) (lf 96218610196615) (lf 96218610196615)) (node (lf 13289160840) (lf 1098987168514957382) (lf 13289160840) (lf 13289160840)) (node (lf 17181843694) (lf 115454224498736) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 95668786282536) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 747674510937079820) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 107759119499332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 9298239972726016966702) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 7453331363877431509012) (lf 14832803997) (lf 14832803997)) (lf 2105535)) (node (node (lf 85837127663781805736230924) (lf 7084369458605781860368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575901) (lf 138552827412566) (lf 4362575901) (lf 4362575901)) (node (lf 13282160193960349040680) (lf 9003074048749571244070) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 16107044888) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 666607514862911496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 7231970451485188653106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 954870333050617872) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681310224) (lf 9298023796645367906344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134705007206549) (lf 882782499758440460) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315739) (lf 8707854110164899299410) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558232961156) (lf 14227767363) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772715033) (lf 7822284280641524072506) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 9002902902068126203924) (lf 942187) (lf 942187)) (lf 2105597)) (node (node (lf 8117288054694580748428) (lf 7822284257551779889168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 9298239993616737894484) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 8707746001783609655338) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12349415560) (lf 6862972507520915324956) (lf 12349415560) (lf 12349415560)) (node (lf 184725470322704) (lf 882780298319101960) (lf 184725470322704) (lf 184725470322704)) (node (lf 1135043461982863588) (lf 7305757431078695960632) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 136350381572120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 7896026214343152943150) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839167513) (lf 7453250299084138692628) (lf 5839167513) (lf 5839167513)) (lf 114852675792886373586534460)) (node (node (lf 1677910037) (lf 954842291477086224) (lf 1677910037) (lf 1677910037)) (node (lf 105565532897448) (lf 117660629778496) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315726437) (lf 882796790993518630) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 1319055) (lf 9150539902853831098384) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 945837291984273428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980484325) (lf 846777889042399280) (lf 16980484325) (lf 16980484325)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 1581217) (lf 11274616856) (lf 1581217) (lf 1581217)) (node (lf 12027664488512300269574) (lf 882808887433527356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722695761) (lf 107759119401008) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 15839084684) (lf 116558702215196) (lf 15839084684) (lf 15839084684)) (node (lf 1744981) (lf 9002956938666584981512) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 1062950674377801784) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170760) (lf 11678277678) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424767508519) (lf 119858445107246) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126020317460381850) (lf 801722104512135188) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1056891)) (node (node (lf 14698111123) (lf 9150341744470226436112) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 119860592590926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 7453376409769309945894) (lf 6912794663) (lf 6912794663)) (lf 3408153))) (node (node (node (lf 73733) (lf 3211601) (lf 73733) (lf 73733)) (node (lf 100617059360903) (lf 12482723864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 115455701016658) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 134148203872304) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 7084369471799921393704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 882782497342357516) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200461496) (lf 9002956971651933814852) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1220629) (lf 1135009371618508858) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 8707709960891962720276) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 121506572230797) (lf 8855256889685120040976) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 138554572243056) (lf 12953559227) (lf 12953559227)) (node (lf 1925227) (lf 909820588183650346) (lf 1925227) (lf 1925227)) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 7046832169) (lf 981897974504865816) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929432590) (lf 7305577260705321746440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131109) (lf 882803390479368242) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 119858042454056) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 747678905225494548) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846119099)) (node (node (lf 1677910035) (lf 16107462768) (lf 1677910035) (lf 1677910035)) (node (lf 8120705081) (lf 116560715481146) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 1062930883168305172) (lf 1990885) (lf 1990885)) (lf 17249018049)) (node (node (lf 8117414157133615890572) (lf 9298023783451228373008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 945830694914506760) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1062942977796210730) (lf 1941613) (lf 1941613)) (lf 3522863))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342130966965346314) (lf 8043564128240474112028) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 102158438002440724053245970) (lf 1062924286098276360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748884) (lf 9002857885863061717048) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26939175854089) (lf 837759151358033948) (lf 26939175854089) (lf 26939175854089)) (node (lf 466995) (lf 7084387489496965791790) (lf 466995) (lf 466995)) (node (lf 189121772027928) (lf 801722100888240148) (lf 189121772027928) (lf 189121772027928)) (lf 139105067180253)) (node (node (lf 3825410069) (lf 6420169578360718196752) (lf 3825410069) (lf 3825410069)) (node (lf 1116998273120780456) (lf 138551351017536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852630117) (lf 1062940778772693030) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 1564827) (lf 9150548910053085855760) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 1098983322371915796) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 101160438923312) (lf 7584210991) (lf 7584210991)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 160535408869380) (lf 1134999473395925016) (lf 160535408869380) (lf 160535408869380)) (node (lf 15503843527) (lf 107759119401023) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991999184944) (lf 108857020432432) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033385995) (lf 3375485) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349415) (lf 136349911810076) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933397) (lf 666609713886167052) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 9002893916859104002108) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570256915) (lf 1135002774548742190) (lf 5570256915) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 9150512897748741242926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 7231952420594004721684) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 1286173) (lf 7084333429808762830864) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 117661971955796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 909818391173873702) (lf 16577781927) (lf 16577781927)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 963875879145439256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 129749620686943) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 1098999263142838320) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094170578948) (lf 783715955024183312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 9150404808059149271080) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785989) (lf 6789203536828359393292) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 9003074065242245660740) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893637) (lf 981891934036115520) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (node (lf 17181671584) (lf 882786896194338836) (lf 17181671584) (lf 17181671584)) (lf 8658067577)) (node (node (lf 103914654638221) (lf 102264245534736) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 8855401038958056620110) (lf 12953559197) (lf 12953559197)) (node (lf 7315742763) (lf 1098971775351783466) (lf 7315742763) (lf 7315742763)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 1117024657037197336) (lf 57727649128457) (lf 57727649128457)) (node (lf 130855776895174) (lf 8707529810309797806088) (lf 130855776895174) (lf 130855776895174)) (node (lf 139104933028083) (lf 9002902918560800620594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 3959840787) (lf 8855392010868080934952) (lf 3959840787) (lf 3959840787)) (node (lf 5839151175) (lf 747678907372978196) (lf 5839151175) (lf 5839151175)) (lf 70926889558109)) (node (node (lf 5838659591) (lf 1117010366271782998) (lf 5838659591) (lf 5838659591)) (node (lf 35737953443865) (lf 138550948364346) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 9002956945263654748180) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 778273) (lf 131951059927056) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241712) (lf 666609717040283660) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639371844329750628) (lf 891810587452260400) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375413))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12550758539) (lf 100066027552796) (lf 12550758539) (lf 12550758539)) (node (lf 118211795902611) (lf 801715507442368520) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 9002893914660080746552) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398537) (lf 10469531676) (lf 44533509398537) (lf 44533509398537)) (node (lf 417813) (lf 9297996778346138517550) (lf 417813) (lf 417813)) (node (lf 104576584825608357357961290) (lf 891794094777827348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304224653533)) (node (node (lf 1946378259) (lf 85771570872336) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 7896161332227578953792) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 801732000116785190) (lf 958565) (lf 958565)) (lf 3244301)) (node (node (lf 1318945) (lf 9298140877041540218896) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 107758515421232) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 1098979471933243440) (lf 16175194343) (lf 16175194343)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 783712100156669976) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 134148203995184) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911055) (lf 945859281344233520) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907717) (lf 3539315) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 105563585773596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 828737103596027912) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 8707773031077955321912) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849055752) (lf 864783498371137576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 958521) (lf 8043645202929371578414) (lf 958521) (lf 958521)) (node (lf 121510733373595) (lf 81370840170516) (lf 121510733373595) (lf 121510733373595)) (lf 139104127525053)) (node (node (lf 3959644171) (lf 9150287701274697891856) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 9150548936441364922432) (lf 103916399648939) (lf 103916399648939)) (node (lf 134156258156740) (lf 7231970444888118886438) (lf 134156258156740) (lf 134156258156740)) (lf 3457297))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253702) (lf 1080959575597105176) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 990900776048754758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541484) (lf 111057654333488) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 9298113862040845713436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 8707529812508821061644) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 1062952873401057340) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 981884785264377910) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 9298122879135705120814) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 9002839851673342902292) (lf 14832853149) (lf 14832853149)) (lf 2105595)) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 119861129461846) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642281) (lf 990883184466690086) (lf 66528037642281) (lf 66528037642281)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3293523) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 14227767320) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 6789032397843495747592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 828760193340211250) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446953) (lf 7896071247040891846696) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470319253) (lf 9002839847275296391180) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599019) (lf 134148204068944) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670533) (lf 1135012670153392192) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 8855401025763917086774) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 9002893894868871446548) (lf 942181) (lf 942181)) (lf 8657969217)) (node (node (lf 121508719730837) (lf 9150422809263519252496) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 9298276019115222040654) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 7453367404769078444074) (lf 15906726059) (lf 15906726059)) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 11342758024) (lf 8855193845887406506012) (lf 11342758024) (lf 11342758024)) (node (lf 184725470322766) (lf 801715503818473480) (lf 184725470322766) (lf 184725470322766)) (node (lf 136905641205973) (lf 1062947375842918450) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 1335320) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 7084369475098456277038) (lf 133602945163411) (lf 133602945163411)) (node (lf 135254360244374) (lf 6789167512429386874900) (lf 135254360244374) (lf 135254360244374)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 837748699420622864) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 9298239979323086733370) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 801731996492890150) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 7896161305839299887120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 828743701672427540) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484331) (lf 97863514603568) (lf 16980484331) (lf 16980484331)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 1319069) (lf 1080949679992307736) (lf 1319069) (lf 1319069)) (node (lf 1026937276495052932) (lf 97863514972210) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974385) (lf 909834881834975280) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 15906349197) (lf 9150449837458353291292) (lf 15906349197) (lf 15906349197)) (node (lf 8929188018558074372242) (lf 9002920909869565952008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 1062950674377605176) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 1080956280485314600) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966112276) (lf 113261375242286) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 990912328639266970) (lf 7231925398996240449556) (lf 990912328639266970) (lf 990912328639266970)) (lf 9445872513899808129212)) (node (node (lf 12550643867) (lf 7084306408210998558736) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 9298276011418640646208) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 882796793409601574) (lf 7047274535) (lf 7047274535)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 12214255640) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 111057654505546) (lf 13289160840) (lf 13289160840)) (node (lf 17181843692) (lf 120952453726256) (lf 17181843692) (lf 17181843692))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 7895990182247599030312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 7231889365801174908940) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 1062957271447371844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 878307492936286266) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 9298276001523035996206) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 846758099175309332) (lf 16980353181) (lf 16980353181)) (lf 2056439)) (node (node (lf 86322065875085) (lf 100065222246416) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389140541) (lf 131956025983066) (lf 8389140541) (lf 8389140541)) (node (lf 13282196222757368004648) (lf 828755793683021866) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3211609) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 16643981336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 6567707497755597504520) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 846774591849726002) (lf 2007157) (lf 2007157))) (node (node (lf 1140973579) (lf 963859940119330832) (lf 1140973579) (lf 1140973579)) (node (lf 11216124835161333678120) (lf 113260972589096) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134704470204565) (lf 8707745985290935238668) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 9003002015344788996178) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 14228676692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 8855301948771138011194) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 8707773011286746021908) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 17249050817)) (node (node (lf 8117414157133615939732) (lf 7896071233846752313360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581247) (lf 9150666042126304673878) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 7453376411968333201450) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3260777) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 74772159791112) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 7453331383668640809016) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 138549404860440) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 8043600166933097791534) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120885273) (lf 765693305882492948) (lf 8120885273) (lf 8120885273)) (lf 139105067245805)) (node (node (lf 18143619751945) (lf 1080943082922508304) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780456) (lf 119859653066816) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852597349) (lf 91264834207782) (lf 7852597349) (lf 7852597349)) (lf 3457287)) (node (node (lf 1564833) (lf 9298113855443775946768) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 990873288258060308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135039063399416036) (lf 882806686598234160) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 927833887449874456) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 909834883244310596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695729) (lf 1062957271447273520) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 129754989936780) (lf 117658213859356) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820755) (lf 1062924286098735112) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 1098979471933636664) (lf 2039929) (lf 2039929))) (node (node (lf 87970662154376) (lf 13087653934) (lf 87970662154376) (lf 87970662154376)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 8707664924895688933396) (lf 1810525) (lf 1810525)) (lf 1056887)) (node (node (lf 12550627467) (lf 9297915697060171284496) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 131955220676686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 891803991053746214) (lf 16040911047) (lf 16040911047)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1080966172666970136) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 1062964968028889170) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 1062964968028782640) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 113260637044803) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 76971183046668) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 9003002007648207601732) (lf 2056315) (lf 2056315))) (node (node (lf 1946329107) (lf 12886237248) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 9002857866071852417044) (lf 778319) (lf 778319)) (lf 2023615)) (node (node (lf 121508719730843) (lf 9150404794865009737744) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 93463857463338) (lf 7449976939) (lf 7449976939)) (lf 3260709))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 1135020364117164056) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644899552838074382) (lf 7453151213295266594824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131093) (lf 8707746006181656166450) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154239499) (lf 1116982327450206224) (lf 3154239499) (lf 3154239499)) (node (lf 3959873587) (lf 131952670539816) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 6936723450620822208532) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298289549712696230074)) (node (node (lf 1677910023) (lf 16644333688) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 119859250413626) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 1098959680724140052) (lf 1876163) (lf 1876163)) (lf 2105585)) (node (node (lf 270363) (lf 116557896908816) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 74773770788872) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 828760191729549360) (lf 68727060930667) (lf 68727060930667)) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 3195245) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 8855220867485170778140) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 1098953083654111240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 882806687403638840) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 864780749122306076) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204083) (lf 102266258800686) (lf 7852204083) (lf 7852204083)) (node (lf 1549304248285167640) (lf 828743699055116308) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 139105067180221)) (node (node (lf 3825410057) (lf 6715317483540607893520) (lf 3825410057) (lf 3825410057)) (node (lf 136352328261800) (lf 7896134310629814681664) (lf 136352328261800) (lf 136352328261800)) (node (lf 7315693637) (lf 1098969576328527910) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 1237135) (lf 9298122862643030704144) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 93465468461098) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 990893079265738800) (lf 7449927727) (lf 7449927727)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 819750793317302296) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 107759119622212) (lf 13893165191) (lf 13893165191)) (node (lf 111225344864161882050265136) (lf 108858631045168) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 138548935098396) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995625029) (lf 6567707499954620760076) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131065) (lf 103361072988220) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570453523) (lf 1135002771931029550) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 9298086850338686091310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556701) (lf 828743700665794580) (lf 68725718556701) (lf 68725718556701)) (lf 1007727)) (node (node (lf 15944730714125) (lf 95667175669776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 8707773021182350671910) (lf 15503777959) (lf 15503777959)) (lf 3440925))) (node (node (node (lf 172037) (lf 3162451) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 1080969471201902616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 134148204068959) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 129749620686896) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930116) (lf 878297594512916496) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 102265856147496) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206611) (lf 7231925394598193938444) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 909835981749305414) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 1080969474624847936) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 131953610063926) (lf 4362543159) (lf 4362543159)) (node (lf 17181671584) (lf 7748515297854340235284) (lf 17181671584) (lf 17181671584)) (lf 8658067569)) (node (node (lf 121506840682637) (lf 7822257235954015617040) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 9150548944137946316878) (lf 16980123837) (lf 16980123837)) (node (lf 7181262891) (lf 6936777505910978658346) (lf 7181262891) (lf 7181262891)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 1135039055815114776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113813011087502) (lf 9002677715489687502856) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905641320661) (lf 9002920932959310135346) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 89620666875928) (lf 11745239183) (lf 11745239183)) (node (lf 7718002739) (lf 9298113868637915480104) (lf 7718002739) (lf 7718002739)) (node (lf 7986667603) (lf 747678908983590932) (lf 7986667603) (lf 7986667603)) (lf 68727329366109)) (node (node (lf 5838921751) (lf 702640708586242064) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 8855392020763685584954) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 1062930883168501780) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 221207) (lf 136349106503696) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 882782499154460684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 909824986230177840) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3391797))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 7084387479601361141788) (lf 15772115115) (lf 15772115115)) (node (lf 133605361361107) (lf 8707664918298619166728) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896951) (lf 7453376419664914595896) (lf 7986896951) (lf 7986896951))) (node (node (lf 82208726765350394861289480) (lf 1116982328255512604) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 958515) (lf 105564793733166) (lf 958515) (lf 958515)) (node (lf 104576584825608357357961242) (lf 909808493555744788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653501)) (node (node (lf 1946378251) (lf 7822122127965194256400) (lf 1946378251) (lf 1946378251)) (node (lf 94902964506261946789871642) (lf 8855392024062220468288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 827461) (lf 9002812839971183280166) (lf 827461) (lf 827461)) (lf 3293453)) (node (node (lf 2214830105) (lf 9150666003643397701648) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 5369225264) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 882808885621522480) (lf 16175194319) (lf 16175194319)) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 4362346513) (lf 864776894657298456) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 828760194346844210) (lf 15369674949) (lf 15369674949)) (node (lf 16040911023) (lf 103361072824368) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520453) (lf 3195253) (lf 11342520453) (lf 11342520453)) (node (lf 12684976269) (lf 7822284264148849655836) (lf 12684976269) (lf 12684976269)) (node (lf 133605361344659) (lf 828737105206640648) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 9002920936257845018680) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 499733) (lf 8855301942174068244526) (lf 499733) (lf 499733)) (node (lf 138003542139035) (lf 1062930883168043028) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345131228)) (node (node (lf 6107389979) (lf 9297861653864642740240) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 8855419045659984740416) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449944167) (lf 846767996390572070) (lf 7449944167) (lf 7449944167)) (lf 3490065))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 10847144912192706764806) (lf 1116988373152940056) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13356277897) (lf 108858631249990) (lf 13356277897) (lf 13356277897)) (node (lf 16175186156) (lf 1062960569982206000) (lf 16175186156) (lf 16175186156))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9298239962830412316700) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 9002677717688710758412) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283577) (lf 1098981670956892220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 8855419035764380090414) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 7231970434992514236436) (lf 139103053766869) (lf 139103053766869)) (lf 2105591)) (node (node (lf 85837127663781805736280076) (lf 9150368766067990708240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 131955757547606) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860044900) (lf 1062940778773151782) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 14362001432) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 7231754255613330292744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 828760194950823986) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 10939924496) (lf 10537246853) (lf 10537246853)) (node (lf 62125695639569) (lf 8855301938875533361192) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206597) (lf 7453367388276404027404) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 1099008059235991632) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 13825761358) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 9150666024534118629430) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 7453376399873705295892) (lf 876647) (lf 876647)) (lf 17249050873)) (node (node (lf 121508719730829) (lf 9297996761853464100880) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 8855401042256591503444) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 882798990822244394) (lf 16040943819) (lf 16040943819)) (lf 3195179))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 9297915703657241051164) (lf 101166412513416) (lf 101166412513416)) (node (lf 184723389923344) (lf 828737101985349640) (lf 184723389923344) (lf 184723389923344)) (node (lf 139104664461525) (lf 1098976173398753330) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 548888) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 100067235512366) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108003719927611542) (lf 6936741465019331723284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672121417788)) (node (node (lf 14429905047) (lf 864770297587499024) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 113262583201856) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 828753594659766310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443)) (node (node (lf 1319067) (lf 8043735258429244735504) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 882786897200971796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177957) (lf 1062947375842476080) (lf 16175177957) (lf 16175177957)) (lf 3473719)))) (node (node (node (node (lf 9518817189505810874372) (lf 3260741) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12953329809) (lf 783718697226534936) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1098983324385181746) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 107757508788272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 12617859212) (lf 9298023790048298139676) (lf 12617859212) (lf 12617859212)) (node (lf 8929206032956583854226) (lf 74773770665992) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 1098979471933440056) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724123619464) (lf 1134999476013858856) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 7305712375291212873748) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9335178535360133824700)) (node (node (lf 14698127515) (lf 92368640737296) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 8707745999584586399782) (lf 7986798663) (lf 7986798663)) (lf 3293461))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 1080963973643681816) (lf 100616656707719) (lf 100616656707719)) (node (lf 1622152) (lf 1062960569982378058) (lf 1622152) (lf 1622152)) (node (lf 7852679251) (lf 6979977264) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 8855220874082240544808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704818709) (lf 801717702841729036) (lf 5704818709) (lf 5704818709)) (node (lf 136905708437688) (lf 8117513256112264724548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161436819) (lf 12483584058) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 102266795671606) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 7748479269057321205780) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056431)) (node (node (lf 103914386186389) (lf 7822239221555506102288) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 136354072559706) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044840) (lf 882798990016774186) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3227993) (lf 1006706695) (lf 1006706695)) (node (lf 3825606697) (lf 16912449560) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139655) (lf 6936642379230459625480) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 8707709977384637136946) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 981874338628845584) (lf 1140973575) (lf 1140973575)) (node (lf 11216124826914795094032) (lf 116559507521576) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269653364932) (lf 9002893890470824935436) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846250203) (lf 9003074072938827055186) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747780) (lf 14362632278) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362543145) (lf 9150449853951027707962) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 9002920916466635718676) (lf 1892581) (lf 1892581)) (lf 17249018097)) (node (node (lf 8117414157133615939724) (lf 8855301925681393827856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9298276037806919712880) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 909820588586516522) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 13745036271623) (lf 13745036271623)) (node (lf 1342130966965370923) (lf 95667980976156) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 102158438020456222141603906) (lf 990866690986606600) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498644) (lf 846777890384609336) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26939175854093) (lf 756694358065217564) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376418857106) (lf 8855256906177794457646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120868889) (lf 8707628896098669903892) (lf 8120868889) (lf 8120868889)) (lf 139105067245789)) (node (node (lf 31337759285257) (lf 1116971880478343184) (lf 31337759285257) (lf 31337759285257)) (node (lf 136352328261814) (lf 131954281152576) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258181) (lf 990883183661023270) (lf 7047258181) (lf 7047258181)) (lf 3178761)) (node (node (lf 1269911) (lf 8043744265628499492880) (lf 1269911) (lf 1269911)) (node (lf 1153027620231119008) (lf 81370840555540) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 891813885987192880) (lf 1957999) (lf 1957999)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 981877083783626776) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 945863680263340100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722499121) (lf 1098986069003108400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 15839232140) (lf 119857237147676) (lf 15839232140) (lf 15839232140)) (node (lf 5704933445) (lf 1098953083654569992) (lf 5704933445) (lf 5704933445)) (node (lf 66528440393833) (lf 9003074058645175894072) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 136351119769646) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 9002812830075578630164) (lf 68725718605909) (lf 68725718605909)) (lf 1056879)) (node (node (lf 14698373275) (lf 6715398548333900709904) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 136353267253326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 8707755006783841157158) (lf 16040911015) (lf 16040911015)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 12885426200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 120953259155548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 1098993765584617520) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206973497100812292) (lf 89619861536784) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416622121) (lf 7600878305864728363048) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 1062926485121531916) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 1062957271447568452) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946361877) (lf 13087801408) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2097372) (lf 7305793440084505690132) (lf 2097372) (lf 2097372)) (lf 1958079)) (node (node (lf 88521223348365) (lf 9297978747454954586128) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 7896161339924160348238) (lf 12685107357) (lf 12685107357)) (node (lf 8255283307) (lf 93465468076074) (lf 8255283307) (lf 8255283307)) (lf 3309861))) (node (node (node (lf 79187223900077411688054791) (lf 3490139) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7046897705) (lf 1080980466318344216) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717255) (lf 7748299118475156291592) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566549) (lf 9002893911361545863218) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 5301985295) (lf 5301985295)) (node (lf 3691405331) (lf 136350717116456) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 7231871355800711905300) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072701)) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 131953878499386) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 8117513229723985657876) (lf 1876131) (lf 1876131)) (lf 17248952513)) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 70922862534705) (lf 1062924286098661384) (lf 70922862534705) (lf 70922862534705)) (node (lf 68727060930661) (lf 846774590507466800) (lf 68727060930661) (lf 68727060930661)) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 9150368772665060474908) (lf 11745452171) (lf 11745452171)) (node (lf 120410953392339) (lf 7305712368694143107080) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 7748515317645549535288) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361882121) (lf 864776894858919964) (lf 44531361882121) (lf 44531361882121)) (node (lf 499763) (lf 7822257252446690033710) (lf 499763) (lf 499763)) (node (lf 1794139) (lf 846758097833033748) (lf 1794139) (lf 1794139)) (lf 141304224719085)) (node (node (lf 84626873552489231146975240) (lf 6862891436130552741904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 893029) (lf 6936777503711955402790) (lf 893029) (lf 893029)) (lf 3178765)) (node (node (lf 1564815) (lf 8855419019271705673744) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 105015708942384) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 101162049536048) (lf 7449731119) (lf 7449731119)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 837765192095219736) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 1062957271447494724) (lf 15503909063) (lf 15503909063)) (node (lf 111225898279995991998988336) (lf 1062958370958917680) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 7896161312436369653788) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045651) (lf 6789068428839538032652) (lf 64327672045651) (lf 64327672045651)) (node (lf 8658034793) (lf 1062952873400860732) (lf 8658034793) (lf 8658034793))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8855392014166615818286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716436) (lf 7748461254658811691028) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1007711)) (node (node (lf 33537051025429) (lf 7822203192758487072784) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575931) (lf 131955623329876) (lf 4362575931) (lf 4362575931)) (node (lf 1108016365720617126) (lf 91266445082662) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473693))) (node (node (node (lf 565253) (lf 3195219) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 1116998268757737496) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 5460866824533992112136) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 134148204068912) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940491) (lf 819744752043212816) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446959) (lf 8855274917277769089064) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 8707664920497642422284) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255332443) (lf 8707773038774536716358) (lf 8255332443) (lf 8255332443))) (node (node (lf 5704491029) (lf 1080969471201927232) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 136351656640566) (lf 3825655849) (lf 3825655849)) (node (lf 2097312) (lf 8117450179329202356244) (lf 2097312) (lf 2097312)) (lf 8658067521)) (node (node (lf 121508719763613) (lf 7896044212248988041232) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 9298122896727891165262) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 6936804527508742930474) (lf 16040960235) (lf 16040960235)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 6420223628153316507676) (lf 101716168335497) (lf 101716168335497)) (node (lf 130855776895118) (lf 747672308155727880) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104664576213) (lf 990889780731052082) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 100066497314840) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357227327506) (lf 8855401018067335692328) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 135254360342726) (lf 8707610881700160389140) (lf 135254360342726) (lf 135254360342726)) (lf 68727329366077)) (node (node (lf 12282159251) (lf 756683904919994384) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 8855419042361449857082) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 1098959680724336660) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 221199) (lf 138548129792016) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 891789698409218060) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639378441399517284) (lf 97861903990832) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424565))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 102816082649227) (lf 102265050841116) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 9002812823478508863496) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986798647) (lf 8707755016679445807160) (lf 7986798647) (lf 7986798647))) (node (node (lf 82209907429028706310520840) (lf 1134996726765027356) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7852154901) (lf 7600923345159537033262) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 81369229557780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664527069)) (node (node (lf 3959660571) (lf 7895909104260166680592) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 9150539929242110165056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443613413) (lf 6936804525309719674918) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 6375997488) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 891816085010481200) (lf 16175194287) (lf 16175194287)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 10469212184) (lf 10805813393) (lf 10805813393)) (node (lf 14295801989) (lf 846774592856358962) (lf 14295801989) (lf 14295801989)) (node (lf 16040714415) (lf 1062952873400696880) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342585993) (lf 3277173) (lf 11342585993) (lf 11342585993)) (node (lf 15906349227) (lf 7896071240443822080028) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056162730178) (lf 846751503716155400) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 990893079265935416) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 11274838056) (lf 88520417976457) (lf 88520417976457)) (node (lf 958525) (lf 9150449847353957941294) (lf 958525) (lf 958525)) (node (lf 138003407855771) (lf 1098959680723877908) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513900345131196)) (node (node (lf 10537361555) (lf 6420223621556246741008) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 9150666030031676768320) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986815079) (lf 9002857875967457067046) (lf 7986815079) (lf 7986815079)) (lf 3522833))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1135002771930857496) (lf 100617059377319) (lf 100617059377319)) (node (lf 1622212) (lf 1062958370959122502) (lf 1622212) (lf 1622212)) (node (lf 140753663541484) (lf 1098989367538040880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 7084333443002902364200) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 7231871351402665394188) (lf 7852499029) (lf 7852499029)) (node (lf 140754200477940) (lf 909834883848290372) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 1135007172595253302) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 7305757411287486660628) (lf 16980353237) (lf 16980353237)) (lf 2105583)) (node (node (lf 85837127663780156267462668) (lf 9297942718657935556624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751488355205487820840) (lf 1098969576328986662) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 14630469656) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 9002641686692668473352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 9002839868166017318962) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 927831143100301328) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446929) (lf 9150449844055423057960) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330671253) (lf 882782498147827724) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 990907373722501202) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747794) (lf 14228414548) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 8707754996888236507156) (lf 942183) (lf 942183)) (lf 17249050865)) (node (node (lf 6936696433977169445004) (lf 105562780467216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 9150666041026793046100) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 882798992432857130) (lf 16040943787) (lf 16040943787)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 6715398554930970476572) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513271052884099088) (lf 846751500763267080) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9298276040563618513108) (lf 9003074055346641010738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 7822239238048180518958) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120885333) (lf 7231889370199221420052) (lf 8120885333) (lf 8120885333)) (lf 114852565098911132447113276)) (node (node (lf 13745439023113) (lf 9663873040) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184553) (lf 116561118134336) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 846767993437683750) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1319063) (lf 8855391997673941401616) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 891794096455729172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980517101) (lf 1098976173398310960) (lf 16980517101) (lf 16980517101)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 1319057) (lf 864783491727163416) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854511682) (lf 846777891391242296) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856913489) (lf 990899676335603760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 15839232170) (lf 113260167282716) (lf 15839232170) (lf 15839232170)) (node (lf 8929206034056095482002) (lf 1062924286098538504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 9002956965054864048184) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 878307492130979886) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 801722102901522452) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 9445872510601273245884)) (node (node (lf 12550627475) (lf 8855193839290336739344) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 117661569302606) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986798631) (lf 9002893904764476096550) (lf 7986798631) (lf 7986798631)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 1116992771199516696) (lf 127005875314855) (lf 127005875314855)) (node (lf 1605768) (lf 990907373118521426) (lf 1605768) (lf 1605768)) (node (lf 7852679219) (lf 129749620490288) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9150368779262130241576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 828739301008605196) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477880) (lf 8707809066472044118084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 1116994973108994106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 846758100785922068) (lf 778331) (lf 778331)) (lf 2056383)) (node (node (lf 121506572230805) (lf 8043600150440423374864) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 136355548954736) (lf 8389107741) (lf 8389107741)) (node (lf 13282196226605860028456) (lf 891806189405732906) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3277145) (lf 2617319431) (lf 2617319431)) (node (lf 3288670217) (lf 963883575726948376) (lf 3288670217) (lf 3288670217)) (node (lf 100949364644900102929465358) (lf 7231790284410349322248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 9002857882564526833714) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 3154255887) (lf 3154255887)) (node (lf 11216124835161333628944) (lf 117659019165736) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 990909030104334484) (lf 9003074034455920082956) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 1099008059235991656) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 9298023806540972556346) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 81370840432660) (lf 1925349) (lf 1925349)) (lf 2105593)) (node (node (lf 8117414155484147122316) (lf 9150449830861283524624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 74771018940424) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 8707773023381373927466) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 1342130966160039946) (lf 7822203199355556839452) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 102157552558725185994768402) (lf 74773770403848) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980628) (lf 846777891995222072) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361898509) (lf 819744752848519196) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 9297978763947629002798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189124053745748) (lf 9002776801278559600660) (lf 189124053745748) (lf 189124053745748)) (lf 139105067245757)) (node (node (lf 1677893641) (lf 1134986279256260624) (lf 1677893641) (lf 1677893641)) (node (lf 136351858475176) (lf 136352327729216) (lf 136351858475176) (lf 136351858475176)) (node (lf 860261) (lf 91266444820518) (lf 860261) (lf 860261)) (lf 3211529)) (node (node (lf 1269903) (lf 8855401004873196158992) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 1062930883168428052) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 909828284765110320) (lf 7584211023) (lf 7584211023)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 1080956277062172696) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 990899676537126980) (lf 14430101703) (lf 14430101703)) (node (lf 62129454063665) (lf 909835981346619440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885902347) (lf 3219847) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 7852433491) (lf 9003074032256896827400) (lf 7852433491) (lf 7852433491)) (node (lf 8121147497) (lf 8707746011679214305340) (lf 8121147497) (lf 8121147497))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 138550143057966) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 6936804515414115024916) (lf 51133398294557) (lf 51133398294557)) (lf 1056863)) (node (node (lf 8043618171440365453450) (lf 6862972500923845558288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 138552290541646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 909818389563260966) (lf 16577781959) (lf 16577781959)) (lf 3375389))) (node (node (node (lf 106501) (lf 3293521) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 954868679756480536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 1062970465587028060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111830139851395719213236274) (lf 1062970465587003440) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1206980094371930122) (lf 756694357259911184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 26941189333009) (lf 8855256902879259574312) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726246480931749908) (lf 1098955282677366796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389615723) (lf 1098986069003403332) (lf 8389615723) (lf 8389615723))) (node (node (lf 46731190542357) (lf 981890282822516800) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1802400) (lf 7453367392674450538516) (lf 1802400) (lf 1802400)) (lf 1153058960071049406)) (node (node (lf 103914654638229) (lf 7084387473004291375120) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091067) (lf 8043735292514105196622) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 1062942977795948586) (lf 7315742795) (lf 7315742795)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 7046766601) (lf 1080981565829988376) (lf 7046766601) (lf 7046766601)) (node (lf 113813078204559) (lf 666607518621007880) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 8707755013380910923826) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 138549740404776) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 7453232284685629177876) (lf 1761367) (lf 1761367)) (lf 68727732084829)) (node (node (lf 5838675991) (lf 981897979403911246) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 136351925076026) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 8707809040083765051412) (lf 1925351) (lf 1925351)) (lf 2105537)) (node (node (lf 270351) (lf 119856431841296) (lf 270351) (lf 270351)) (node (lf 96716463925156082222497824) (lf 1098953083654496264) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788193594314408036) (lf 882803388063301680) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162419))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15772016811) (lf 9297942725255005323292) (lf 15772016811) (lf 15772016811)) (node (lf 133605092925651) (lf 7748434226463977652232) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 882806689014251576) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398541) (lf 10940022812) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094058517) (lf 8043618181331607306286) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 882786895388868628) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719037)) (node (node (lf 1269787) (lf 7084252365015470014480) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 9150512907644345892928) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 7231925408891845099558) (lf 7852564549) (lf 7852564549)) (lf 3195149)) (node (node (lf 855771900466610318) (lf 9150566924451595370512) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1614019) (lf 107756703440944) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 1062950674377408560) (lf 16175194347) (lf 16175194347)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 864786790262095896) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 1098986069003329604) (lf 14430036103) (lf 14430036103)) (node (lf 111225898279995991730552880) (lf 1098987168514752560) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 7231790286609372577804) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032761) (lf 1098981670956695612) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403094675) (lf 864791194952532022) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9298113871936450363438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853205) (lf 828743702276407316) (lf 14832853205) (lf 14832853205)) (lf 974943)) (node (node (lf 51129237020685) (lf 7895990169053459496976) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 1062940778772955174) (lf 66528037642343) (lf 66528037642343)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3227987) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 1135012667535654936) (lf 3288670247) (lf 3288670247)) (node (lf 129206509461643) (lf 630578717843881992) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 1099008059235991600) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 837759150552727568) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688721) (lf 105564391079976) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319301) (lf 9002812825677532119052) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255135803) (lf 1062958370958999622) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980732527781374738436) (lf 1080971125838446656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 138550679928886) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 882786897804951572) (lf 843877) (lf 843877)) (lf 8658034801)) (node (node (lf 103914386137229) (lf 8043618164838932889616) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 9150566958536455831630) (lf 16980091037) (lf 16980091037)) (node (lf 16846266603) (lf 7453313361573549899818) (lf 16846266603) (lf 16846266603)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 7084306414808068325404) (lf 101166412513416) (lf 101166412513416)) (node (lf 130855776862350) (lf 6789149491433807593480) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104933028069) (lf 97863514849330) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 102265520603160) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 9150666016837537234984) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211594469526) (lf 9002758786880050085908) (lf 118211594469526) (lf 118211594469526)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 783705503086870544) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 9150566947541339553850) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 9003074038853966594068) (lf 1925283) (lf 1925283)) (lf 3219847)) (node (node (lf 778267) (lf 9150512881256066826256) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 945832893937762316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441600868452) (lf 945853783786012720) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359031))) (node (node (node (lf 11342520455) (lf 3482023) (lf 11342520455) (lf 11342520455)) (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 6936804508817045258248) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499769) (lf 7822284274044454305838) (lf 499769) (lf 499769)) (node (lf 121510733439179) (lf 945837291111579668) (lf 121510733439179) (lf 121510733439179)) (lf 139104664527037)) (node (node (lf 6107144219) (lf 8043483056850111528976) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 7231952430489609371686) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 4362346525) (lf 9298275985030361579536) (lf 4362346525) (lf 4362346525)) (node (lf 1459221260487139394) (lf 6980100144) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943823) (lf 909830483788398640) (lf 16040943823) (lf 16040943823)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p27193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4415642b387a20aca205c3f7081511261fd844888870fec221444187f61102338c2170ce10cc61e78330866b0f3c19a4337879e0cda243c3fd090d0e661e6839887270f341c94391879a0e4211cc213047108ee109823a85cf085c17342eb842e0baa247c3fd091d12261fe8488846b084c11a432f879e0cba199c3cf06650bbe10b82ee85d3085c17442ed842e0bb2141c2150505108e1fc8422888b0fec222444787f6111a246c3fd09190f9e1e583e69db70fec76d4fc387f23f0a1dec20907793ca610b8f289e0b0f3c78247c580921f127e8c03f01111e4e4488792855f08d411c8595055d3f3e091814a8f4b1e940f14fcd8ab219a23e0c8910f811f8e44887e29f9717f43114fc980e231927e3c57f08153f1602d806708553f0e033859b08453f0607180df0051100e1f784029f7f149c29c4915832624527dec497095e12ac69d448b87fa122a7ddc1ff073e05f40d147a1900a1e827dcc6c707253ede2fc85f70ac93ed60c38028911f22444474fb380b601040444fb19a8612647584faf8e4a1cac382448b8c8e122a7d6c189017e071a7d5c68d083a138a7d4ce151a0e128471a448b825a122a1cac3cd07293e9e02d80889f4b16e4048854b04de218c3e5c7f70f953e8e091848c9f43006c0444f9f80b608e27cec5990b2a1cda7cdc27307252c1e15f8b069f331b1c1ca4f2f8e8e3cba7cbc3fd09153e562c480510b5601d47c9c86d0ee3216c3b84f919c3e389c2268e309f1f033c1504397879a0e5a7c6c3cd0d8e0e5a7c5c7390c9e1b8a7c4c2070186043a158c3d105610f961e5820907c93e1e2b685aa9f0b0ab47c1c6050c021592279c4d909e53e0604882709eff1d4c29e43ed8eae0fb2621cc4318ca03d46574c4381ee03e46214f7d99e605bc6324f7b8e561c8c3574f798e761b8a7bbc09b04e1203e42d880e8f1b216c3c64f758afa1bfc3344f738aae15643694ab98b362ae27b8c13d03451cbe397872d0e5608cc19b81f305650fa61e5875704220fa23a5c74b0e153dbe3ab8f6d84220faa7b5c5f107920afc067829e9ed3036c08743bd877a3d9e3a583ea9ecb1cf41ed4f63841a0faa387c0c3017e1c3c02f80289ec30fbc2b984009ebf1f0c3d64f5d9e921d1439b4f45841e3d127adc7571eb51f5e04d826e822722543eb410d822607a4086499985720b0c4cc4f5b842214f2085c0dd02153d662bc85751d713d5e2b286590bd50c761e3831c9eab00cc2004f5387f2018407384229ea30c8455c4f4f8146110a7a6c18d0312110a7a5c7f90f9b229c3e64799913a1e6240ec61f103a209a7a4c6c30d8215927a3c20d1e8b036c0884237842608da7a1c0a308892ae61098ab89e830f2c3a8836307d93cfe1e583ec9e7b077407f4f3b82fe13f279cc5f1043a0a8277bc0e71ded3cde05184469e6b0fe4158845d00ce108a799c6c908f61432798c6bf030a0dfa797c5f70e6d3cb629485389e570f3436887369e53191c09682ea83a318e42b286830cd9073e0e781e503a13c362a58f0d0bb90d261ac8349165d3c9e2c8805308293c961218f2384323c8603987af0edf225c3b74f1f808a051278ec1211e313c6e10787570a793c6602286b1837e0512356c6b10e4a1ab278bc8750f613c5612b82189e271b6c2ee4f1184a20862787c54b1e1b21c444a885e9e1716dc2ec4f098b721762783c80b10eb222c43a4f058d2205941994f038d2205942704f018bf6189a77fc1e903ce0ac439883349df717f4158414d8d8a14320a3c14d0026051a2efc3fb1df5176e2ef85410bb518ae77881448c4b1894393862a9dfb16dc2ee4efb8b9a02ac2224ef98a8a16a2778c11f023a07da3dccef10f713bde303845c9dd70f4430382b09dab0f44157470f835606d405f81f7023a3b52386c70d0e461c3a76ac213018e00a40d581b51da93b7610b8edc800b00140018eea9037216c40d481d914e21ea409c89510391d6e3ad88129deb0004779c58b04453bc644a88648f8b0fdc3e247c3912a1f0a777c815103d3bb600188418b7209ba3b1c7631081219e00280010b12104a3afc75f10cd151e2d585470cad20563af88149dd716dc21b47678ece1f22774c81d112a21c2411c73b0c3d1f162c084cb08150aae1e882aa8ecf1d9c41147bb8f76225c3e24ee7912a1ee23e3c88b0f8d3b962c585aa8f0721fc3c1416382be058c0144ee382c2057401443eb87960faa599c0cf0576040255cc06704712ac63f588a711310f761e183dc8ce30484175407b80f60204014466b8ce21544335435586aa0d4419d834d15710d561aa8b33067a2b1a1aac34106aa2ac2517ca2f14533b8c1ab834114513b8e5178b33067e28f2517c35106760d3c5174edf8c2e18547484edd824218fc1754edb831206342234ed986420db249fc2130ab20b8411d490f921e24fc76d4e4b9db20bfc1788e4a927f0c0c1788e4e922b1ca43918279072d243e17f8ede91a30bfc76e48bb917624fc46182bf121d22ee45d891505762342770c2fb1ba93b6e76d8edf860e0bd47234997857a0b1c4cb4edd860e37e276dce4105f639c2751cea30c2a18447024ea39c0e185c7514e639db6379430b8e629db718543088de29db3390c17a8e6c91770af416388ba9daf017c76ac06303ed3b4e15e82c713493b46023840a9aab12542528d54987b00c401d80371879) (q (ReplayFast.packedGroup 6 0x68a372c6b90dc942fe3ca87e6a17b425c0d150bb85f631ca85cc3b11edd42de322850ca16b057419750b385a63cc2856c15b215942c609082e6a15f059427150ad8a620f1433f82d3063a42ae3f48882a1533f0415850a781ce0ac2852c67f0639428e00d8144a14306440fb509f80d6040284ec7230e4e143c0f7845ca1370d8479f87250e4e422284cc7a10349425e3cf87f2a12b17c410d88909feb05f435d8ff50349424e3d086e2a12309d476a508f843609ac156508d8ebe152a845c227055a0aac3989086a113089c158908783e60cd2842c4751e051dde40a8776a0670ec4819508384e63d560738f54a1031df4408500d8eca1f22099c133201941fe3af8808a0fb17f48304fb588be07dc20d8fb4a057082c815507b84163dfa83cc0471f8d41de0208f13005141d67898088a0e707bc088507182420522837c19507293d160438f44a0db153c2ae866ca0d710642245069882e109a833c54f1e6d41961ee81a520c71e7c40050618ea618a282fc4311ded41760f4853ca06740cc13983eb03ca07a4817505b8e5a3fe282cc7551ec53ea63a48fa8a05b081c0618087021106260be902c830f061c0c48028a0af086c133502d874e40b27b3c20d1ecd0cae19582ea8f071e0c3d1482990a220a243dc87b0c3941560c381410395414e392872b0e1541462ee904f8efa21da826c7490d8e1c2a825c7470bce188a824c6890e6d411e3208736a08b1d541f5429f8bea0a7a821c5ab20831d7c3d75031831640c281fc039017140f62e58282a0771b14290870aa07309cc7fc81ef1f1940de1d6873d07b940d63a385e71f9540ce13987230e4e0e5c0f78ff8a06309cc817cff90e5a0e5a816c6bb070140ae3a9853aa0531cf481250278eaa18a2812c3dd20471b94810c8870ff53bee113833503e63bea80fc75f0eed40763af8872a0371edc408501984ee173a80bc7491f09405604080c10219404e7718334a0230354228500f8da21442806c1790345402e2f28564a013030405e8028a00f3b8c1974f9b8bde3e6a802c045018d400e1ee8fd501fd40067db86289ffb1b2c7fe4fff81b204427fec18f05ca0e627fbc5f1057a3fda7fdc0db1ff309cc76a4ff79fb2220430e47a58f321e927fac6e50f431e844514ff3810e04327f8c1850d7e0e027c4c0db1f113fbe20c85649fdb016c11b4f3d9e7a06927f5c7531f093fa6105853c9fcf06342874fe58bde113a7f1c17f0a323f8635c84fc9fbf0654368850e9fbb105c22d4fdb826e068a38ac41708be188639884e28c37188438a861a9fb307fc7ebc74307b93f563c288009f63036c76a4fa98a563d5a7cdc0d1089d187e43e861e9103200c4404f8f841e14e27c2c20f0a793d963ca88009eaf082c29c4f558c0e3b5279dc5f505413ce641384509e6b3ef47d4478782021e1c30f4f2f8ec6203227dc6b909f50fb61e583ec9e4b1f2c3d34f1380ae01640fb486183c621823c3c78711013c4600c80889dff105c2714b3381a204024ccc0df055522c62fe82ac915f04b432382ec915b221c374470f808a1c3a455c3d11e6922a62be8f568a8f15ac2a342af84260aba453c3d11f0922960188f24913b3ef47d8489b8ae23c4a44bc2b91e7122563618f2e91230f247c7488b87a23e6a43fc2c5133121761e18f6487df0fbc7aa47d78b761f5a42dc52f1e7521560f58efe900b15bc78843df87860f7a14fc3c9053d11c61028b32881f0fc4207441587e2105218fc3c7063d0a861e482a0853b0f2414e443787e610da18dc3c706350c661e3831886fb0f141be42a387920a8a1edc3c307b50f661e183d887af0f0c1eb440187de10021ffc3ef07fd0fd61fa847088230fc4208441387e2104a236c3f508d911be1fa846e89fb14bc27e444f8a66113a27cc52f09f1200e40288028feb20143fa47e9900a1fa23e8c8050fa11e1e402878683c721740f1479f90ba1e7a416c85d10591fde42e88548f0b21743c2479590ba1e52006c7f700191ede3fb87b68efb1fdc3be47738fee1dca3b2c85b0ec920de42d88368ef7216c3bd484390b6210a02ac87f00a921f643f887c905721fc41547cf90fe1f3a3eec8910fb9221e44e889a90a322744284847913a211a3f6c89d0fd91f6e44e87da8f57229c3d54769914e1da2413c8a7104d1fae45387ea8fbf229c3ef487990f2221a42cc87910b1213e43c884e90af222c42b4833911620ca410c88b10411f5644587d48ef3222c3bc484b912e212a418c89710611f4e44b87d28f5322543d44759912a1d6241dc89510751c864568720910722c4390486391521c82430c8af0e41217e45587208f5722943904637910618da2a5c8610a951ea642f854a8f4f218c2a541e38f56078a3d1c7a903c51dae3d381e28ed31e8c0f140558ed60152006c76900191d963b2800c8ec31d84006475d8eba00323acc75900193f4e02484c708150dee1e2837a86ff0f141bf4381878a0e0227dc52f09f5114e299845288a314cc228443587e610d221cc3f3087110ce1f9843288e70fd42394d55895a35527e3c3f71f8d3ee61e68fb887db08441f64f9f84263e7a768c3f71da13e661e68f989f470ff47d14f518b363d427bbc5bb1eed3da61068f689e9b0fec7a64f4f87f63d3a79bc3fb1e6d3cb61058f2c9e630f147984f4387f63d0a793c3f11e4d3bee1e88efa855b) (ReplayFast.packedGroup 6 0xc2472c4d11a4a639941848d10a4a70bec17c8d5ca4a3411c176524f81ba07da926c1ff040a080c4ad524b90ae20fa51bd24b027a04d451b524b940a04ec542524985a60c2a923c3bb1ecd49162ff8564a4871cb422e524181a211842f78450a18f0844863523f8e8a1a9a91ec44d172548ee8bc8488a47318fc8e752378c7e19a291acf5f0fad43de13990f6a467206c3da52318242052a917c5811da1201640887b710091e263b787889f3f09747cf51eb9dce1db224dc49b23d548b619082e89ddf15bc1288eeea0ff1d6c7934f87a0fe3e1a32bc6db0cad2f263298bc8a457007c0a248a5809e2292914c77d2319489e8c18218a44b02bc148522382420512910c0371009410e8218218a42b113490a521f80823e840a44f158ade3c5290ec56f043142068408400a43701247e352198c7e485e09082eca3af18fc8eb521580a6164420944378ec2208421b51798aa245e2909c57f1fa5484631f82eca4170b1c905520fa0421b828f7c12123dd0a7e06a829ea41b212c404520b8e8617bc10284612413187c1ef50f18d7e43c4859461f8c3e1ffa903d0210dc545b68b68078a40b0a6411152038b821102900c6d1032a0e5a812c73d0d7240928ddc5b70ae646ea8ffc21304c147f63a686aea3f741fc2d442498d3e09242d551f984b2461a49fc321127e0baa8fbc0530445453e305914ea3eb1fb41bf51f385f60c246255161812616dc8b051f187060c8417351ef876a0bb28f6c69909dd47ae27b8b9aa3d3156411c51e78b8211128f2c557046d478e2e68446a3c315a48da91dfa08208628eec44b08cd476e04980b4a3b316dc30885d8a3af0e0c17651d59e060baa21bc0930b6e10da8e9c321047147462c485aaa39f0c8417550e58d2243928e6c42300ba10ba622c037006231128e5c27903260e423dec223059a1f543de51c98af600f410c51c789fe3e8a8e2d0370ed21fe2832c1ff20c9470e2be866ea28315f48a048939006224a8e0c74107bd46fe7738222a37b004c00f80c6a377100c78385d8a373007c17351b78aba0ba244dc5b911353c5e78b85d8a36b162430885a8a3671624777c6170b51001622680051dde219a8d8c5890b5146be2b485890c2216a480e85d8a35b1dd44098436a3573bbc21b51a98f921dec8a44a1f857e0b1c50f51a78c7a15928d2c295051a170c1414f258b763c947bb51a38aae17aa2d3c75f0b4d0bbe1e683cf02420bba8d0c2c7057e2bfa8cfc5c11e85467627f8486a337014403a51998aba19a28cbc63d0246130c7cb5195879a0f3c1e8919385d20b9c2ac801b047546460508282a31f0714147518d812202d280dc03d203610028c5c557047546162c48051006246128c4c5cd01560a0a8c3c6130b51461610c87ad0f6a1ebc3ad87710ebe105403a84eb0b55423684685aaa30741042d451818e5207ac29e517f8b7610da8bec00f081545ee16382bf15f545e6009840aa2ef271c4cd82bd13b145d61fa85ab0ebe20f28b9c763103145c629980d503c51d7640a875ca2df01d48b6c76f22d71ebc10c484390861ed28b4c3cf07a2459e2cd8067047545962e08f36a2c7006406351618f5a1ed43d888130ef621d421b80b508c217628afd0630345457604987b50ef602e28adc589081d456627f8f36a2af026c2dd8438a2ab024c05c51538b02131476851518b8217aa2ebc8750bad453e36a85ea8f471f3c3d1514d8ad2184c2ec514b8c7e0ba28a4c0910171451e00f8148a28b16e47c047798ef21ec28a1c6fd0cd5450631e86fd0cdd44fe2bf912ea27b1ebc3af87b110ea15bc30985d90a8a169a89dc5892273014420a51378c6a046c1fa5135808244ce261913182460522897c043081544b631e8fa2a2570f3c1e58368a2531ca439986a6a24f0f3c1e8912580b608d2891c3ab10b944861e286bb0f55447e1d0815b0cfe0b4c19d831d10ba44763ef87f8a2371d0c10282c7200544664018882a22f00f41ff901ba0360862673c03d0076339a88ac21504260ab2889c74d0c45411e3229046a22319e416983410635346e68d83091d1942460148fc12121443e32e86651f05443676a82b104ee08ac2b2510b8e4a138a884c53d220f07a422e509f8c26427c21551058e4a1cc43115103832a1b44286510181ae036401450ff8a5243f63a78f569fab3f541ef50fb82fa43e635d837ea1ef0edc7c643eb87720faa87ac67f02b60c7a876c36721d943ce3f187eea1e31fb443150ef9c76093c64950ed8ea23cfa7fac3a71fe943ae8758257049e37d2875cc6504a23212874c67906961a82873c34b02aa19e418f50e582ca1392093c12b024e07da59bc15502ae2cda28ac6b90a2a3de2870c20321c1438e10585290a6d43861d5873d069e0f6a86fc3cd031607da86ec18b072d436e3918628865724fc19550d98c0e039c22f50a582b6429286bc42504d143560db8ef0a1a718fc33650d1840a3dac3a187cd0ff20f7a28bc17f0a2e3dc243dc7ab10f53cf60fe87850f3e3cf2867c15b0cfe078c3f3831c8463038c11882b08f071e0c07f40f188ea1382076c17d078a07f407881a101da03cc3b5c76b0f2605d2078c79b0f2e1e4c3b480f102e942de85b819105cd43362be8668a197013c11250a78c0e429a864cf5f043142de79490b705d1431e3ab8538a18b0ee47b750c39eb62dba860c13503f6))) (q (q (ReplayFast.packedGroup 6 0xa141ca82069e4700c4791536988f2138293fcb89075e2a22103c5c70505042610380c3021103660f3927e80d303640b08068a6bf15349af536794920af45104a81873a0ea41d58a80a62f079c98b4ffd8c7e3ff29b2c21505214d8e2ba916ca6c30ea4994906303514d7e2a7860896bf05fc0be8b5ea6bb07fc1d4932920c606823cec82b0f394d6e1d4839d14fd4d669aa82bd26af0ea41d58a76a6ab0ea41d58aa4a6a71cd4396872726914d461cc83c0a69f1714222534d813e02740fb534b85a642929a4cf9d04754d1e2b1848ca0e70794839534584360a8a93cc3fd07ee13327fed2fd09a524e601380251ffa3eda495c3fd07f624e493c892a926f085410b8937251624a29a1c47509d62c829a0c4ed16394c560f39314a67f11fc9294aeb95de1e84575533d82fe078a3d0c6b90a3205fc3d0533b89da279a99cc4ed16f54cde3938f2ca66b14645b553338a3e11ec88149ad89da26b2998c3a90a2d4cbe8e68426a65b1bfc337532b905a2002994c1ff07520f6a993c47f0c914b560aa924905a64b543ec53258ab21574304532383ce3dfa3d0c1a30f423e2a990c53302aa03b298fc477263b079c270531b8a4a3cca0c4c3ad0d7605f40c486e1034215d4951531986660cc40b08236a62f07cc088531583e6043a987d30f066d4c4e1d180eca62311dc27052e38a364b8a987c1ed07314c3620b84dc84cf021c133530b8426085c1984fab82ca3eaa95dc337217b22bc7814fab9f564aea1d3d0fb074e05f485e4f2180623c8478a52f3882e4bca922c60324894c263298d22a60f34843098d1ea60b08448764ea799923d0c75353039f8610b2980c3fd07f2137297fc165066e3c0c97ec21707fa191c2b2462183ce188284dc3612136089c42a52fb849e315a97cc215042649da97bc63d0cd94bd6380866aa5e711dc26e52f18aca4bbe23b8f02a5db22647c552c789c64b1c26e52eb8ca62eca974d0bf06394b9e09d8acca5cb1ae40bf92e38dc61e840d152e18d760df296fc251047e3182456c73921c20eac32788aca5bb081c88090de9b3b09446ce52ad881a4ab26cec23f1b394b6e27689c88dcb221c372527b8cca49ea96cc137034d43c629790f0a5ab1f7c96a52d78386343a96ac7eb06320a641be52d382ca0cda968c13502762a7a878c3c721e14b3e1138260a59b0d8c35451f78f7e47da855c3c70cfe42ac87a4c7985f631e2965c1e50a194b261b68260a58f057c24652c58a26143a95fc251257d4b0e0f68336a583055492d52bf849e323295ec5210a1d45b6018916ca57742bc95cc4170c114ade09481f6915b22b43fd52b5844e0db2959c30d06d94ac60ca818f091948d691a8218a55f00c478a80511e4146fe0b2833490ef46fc3d648718b7221c42ec45d78bae1ec2438c87110ee1f0c3db8eed043147de2c891f6a55b20b422852ab83ce14f2944c129251145ae3e9916aa55307fc1d6885c90a321443fd52a3806e1de48c652a1806e000c3bcc7790431316662c82f918f542660bf90990dc947ce09a817498af47cc62d82f918f922869518c56834f069c0e981a88f37193c39d879b0f3e223c4508f8b0dd21c6495052a780760862952c513218d4a8e17c8c78997b0bec65e52a18c261a8294fc64f026a34ca94ecfc31ea60aaa94dc18f00f54a6694c83570682258294cc9b3067e25b294bd29706ae0d045165297968a0cfc52c52959dbe3a2c3098e8880c7018c11c5293942e2b141a28ab6a523147c863528f915e0cda272c05909c94a3650b8adf09d62b72945c1950731019e0338236864f018c19347b98f7216a288ec7410406447293dc72d0e4e49ea5e4c64f17914a261c282ec9e73034479c528792de13b44f54d5b8c263aaa6a8cd510c2e18546ad4d519aa2184c6a752858e4e1cc4357481b80b6016419b47bb8cd6160a111c7bb04451efe3df881b1e4d0c9e1938238a23b439c88e83da882b1d6c20a52838386051a940c58b0b511af635e8438a4ff07cc084527d900204d43cf81a8a4f7149c3824ca381e6328a05dc7270e621a9a05bc2270669000e05d8003016d49e60ca8510a4ef036c1555275a4ea0d441a78a58a4eb2e1c1ab8a3aa4e7193c5d7527183ca07bc084526f8a8a45328fdc6990b5d10068fd84008017002c05c470f84261c3a455cf5311553c961f98f24a1234454848510d9f064432867c531219d436e39690daa0070814801526d8b8a111a20fc689083d3d2e1028f4aa4d700dc8f046578ae2195a8fcc56923f144f6128913ca4d315ec88b432b80c60caa7fbc7431fed499e01b8218a36b15a48da4efd8ae63bf28ecc56923b145c61e49170a1a30b1c8685031876a40c244bc3c9112d498e2bd9262a28312ec8a052658eaa3cfa78ac0311e29311601e8c44a1f70e9c87d503783fe40da7dfc7491f7d44b6261912ca4c700f42004d9383ca07bc08749318b12162c6c943a1a4c60e84498839f11f90e861d083ad11e1498e4948943074e23ca930c24d21d5497e2568402a4bb13fc223441f8ac615840b18029083e138a857c691215d0fae10483eaa4b719e418e520184e6480292cc5232055495e050809d1da949561058536a4a71cc439686491f6d018603081f688a703542fa84529e970aec1eb8f4b1121343e68782f906123982687cd5305f6343a686cd0d05f60be46a44d0d9a1a) (ReplayFast.packedGroup 6 0x268c3fe911d026a1e4c447821f02ea3c848744b019ede2b8a4cac5270e11245e48b8994951b0e8c1d28a8c84db148c7f3402380461c9c7f4402384da008c7b7828b0c492bf601f80c6933f0ebc3d0402384da06a4011497d826a4d82011cafd146a2bf4541872716023a74136802317162bf4100938b015e1cb431285d105160a242f2899f007e031c04f839712f9267e393899f0a692bf6136802317160aec1a890c90e4e18942e88afd14ef29dc5a5cb0111592bf6057872715fa2c06289853495fb1d04102935724fa4ca2578d33516e125f65b88b470e723fd2011c02304da06a62f3862480473a744b387270a6a3a7405789db0e5a25b413685f70bf63d0c0d487390c124e2c39387310a2618949c3853d0ba20a2c14481e503ce0e5c571899f007e031c0118fb709d625f427092ef08fe14b24cfc625085e09a413183f722a641e425c8ed924a506a630489d1130a1d044a0813526524d74400817702fe1e7c4fc92c5035125f64de8ff512f909b63938fe91eb63a749d2895f04da267c3938731237a13ac29e853514b2079c29385211dfe1384992848c933f3a7439393a512be02bc9c7896d133e18244c089cd272204d41d488010f3e14d428981a8933f3a749d2895f272e135c276899e84db3a744af8727274a09b41ab8731237a45ec78f8b2915c6193c9d78bc9092213ac29e853514b2079c28f8eff09c23eac7a784bb097216f47428d231cf23a5409c91ba84db3a74593895f0e4e4e9413687310c9e13ac29e8a2503ce3bfc992935f275219a44ec89a18c2e185476748bb9602266a136ce9d0e4e09b41f5895f144622ec2768f2d23424e745bd48bb84da3a74393879d87d6257c51184ed1e5a3a4a3cbc3051aa509b613693a71d3a4e9413693b712be080445d80af0bda1cc49c59163237a3c7c27684eb14b234841cd828b076e1e5c57190af02ca3c0c2068417115e0ccc4d089b1160a2d2c5ba813502fa40443ce81a08f2f08042f68731058e0afc8d089b115e23efc93d813502fa079c97981a109c62bf43cb840d1e71348674e88bb260e4d0c8578593082e4c949af8d2126f94d0e74e895f0e4e4e941ab80af0e5a4d0c9a98b7b2706149c38553079d3a257c9d2835711760b1c8d089b1026a4c1c39687270a4e1c2c384865d09d634849d98a58a76f3a749d2826d12da4e3c4af80af0e6213b42758a25133e26044e689e7026a3efc9ae81e702fe03c44fa499f9d3a4e944b6938f12be02bc571899f138d4ed645d872d0e4e149c38587090cba13ac6908a252767164c857530786da4d4c9c19306a76346849d5d3ab16f5182610181fb12ed09b67ad8e9d12be4e943048357047a46f478f8ae322f64ebc2758a591f5616f41368b6ca75f02bc4af917b165249fc10084ed09d629644d089b116f604d484287a11709268615d89a114e52ca64d482bb16512b8e1b68ae2a7570aec58e4aff858e0afc57f46099eb61822761c1fb026a4e12749d3ab1391182674e93a512be25b49cd84eb144a2c9c3278ec315c63c0c8578f050b26105c323860926be19a42de8e951d264ebc6914ec39d3a4e944af939b09d62894593864f06da42bc20b932526be4ea43348d531d8a3b0c9d7c1350c2626029d6c56f20354eae4f382bd13394ea62de85eaa74f0eec7b753a594464e8e1e990c2a7430b4c8638513074d4e7e51a90c985762882593cb2713a134862de8aed8bd21592571c26904c2016c9a9491795c60b1c57648d5922e23525c5cb8b16dd29d654582bb14e92e2e15d8b1496572cac15d8b8a9793051c9688bc90cd6348a671c35712bd09b610080af058e0aec3a08a7307524ca409a935d1a2e1ff469081db02fa0a143c98ce302ea16e41368575006243229cec2c705764d029cdd1bd1e3d4d0e16382bb0e8229cc09a935d09da05dc0bf8b1d164a147c9a1850ca7334ca44b8c2bd12e14e5e2758b06971304b42464b098a421c124b6c96d139e0d5c4b2496d869e0d444b64ae395c62cc24d8ca89057e29aa4d4cb89057e2c224cac9a9132a26c2571c2bf15c54e56327865313d54e4e294902a92830eac1d48984922f250415d89168a77079429d4aff89da2bfa9c7c7410e7e273296ac8cf057a2302576c2bb15d9265615e89949da72c4c15d8b6c964f269c15e89fc9643193c96a49a185761d0419c84ed09d604d41b68b1d14b24d74842817f1649267e15e8971133a267c09a908526ba05fc4d04b0794b22896512899e96030af44e34a5994b20afc15d8b8094b32c041638b20944b272c15e89ee9447288c5128b8705762c9a512ced3160d288e9c789fa943728b415f8a1a943f296451282bf12d9257e5118a1f12ca0af44af5391939a4ca44c04a23947625ac15d8a229e1b16dc786538f9da6273a979c73125e649129c6c12309994e2e00a8021018d458e0079162a71346f417653878bca18929c2c2d3074d2d361d18b4c8f7b014c3de538385163dbc96452d5826a1aec96a53818afa17aa9bfc735256f049495b529b83264a6a9bec72d0e4e1c1c38585270cd94dee10780dd021d4de63a183daa6ef0ccc9bac25d066d4dce3a083daa6e3055418c4e9d8e4e3e1274dc5930845324e74e86131d35323e15e8b14991b323430b8613191d3236646861519254dbe31f82eaa4ff4d6493f535ba6b62d2c1d18a88a6db0bec689536b8e5a)) (q (ReplayFast.packedGroup 6 0x90463044a3894632124dfc25304ae090c6c045958ade15d42bd8eb4846f165411b44a3848a317a250c4a3096a128474744a39cf2128c73a462f8c5a18bc63b49bd8c2231c24dbce15095e33da4d9c045097a3f3a4d4c9b3135231ba4d9c257048635ba4d7c25518dd126e67d8d0119ee126c67f49a984ae091462e49a5934a3ae424b8eae934b12542558ecc933b191c5c449978076313a4bfc579254525c62dc809120a202d230fc7430c3e3f624b6c74307bd25862bd901a926f1d0c30e46198e861862495c275017a0a4248ec27303160ed41cb4919a17e05d2489c273076e0a3a46cc0db20591ef62c887bc919f3c0c98148c98afa48da461c593257122ee1d18f31212e145a45cc7dd24911fd60f09359075e26c23d0c96124b515861e2867906820b4c44187e90fea149692d83fd83b60dfa0f0cb29058e26a20d4c5250e09005e3938fe9002d06262918f56804f0e945a3401783c206a400b80271eb64e7a013c8b9002f3d6c0f08e9d002e009c53a81890ba22a0c39382bb14ed009e39389771306261431285d11695005e0f08189132e005c467802703f617e42fb872d0e4e193c09a83af0f4215841e0828706ea2b8c49b892b07f9158645d85350a3e2daa011ccc101e6320a00bc8cf002e07842fc85f700461cc415d84ed270e18942b083c1050e2b8c48889130bf217dc39683fd87fa15922b0c9ad1226159458684eb133a2c3a1fec2e112e1009e0f088cf002e009c5b841898c4a0782013c5f90bee1cc415d8919123a13ac59193870aca26742768b1e802f233c0f085f90bee008c74e823d0e6223644cb80171182230c2b284eb1396267496d401792fe25b427681890782005c46289a4802f0ff400b83f7004e158446481450cd2134a4d2c1fb10ba1ff43ee84ed0bf217dc39885650c9e04d4275830b0f420b444d2899d0cd64cfc4f249a593c64ccc4f64189934a06244d6c2150519269600b80270ac20514334929e83131cc42fb85f90e7207ec42e87fb110e1fe43f588010f3e15944d2864f026a13ac45d899d031226f24d2c5f90bee15940fd885d0ffa1f7439687310c9e04d427588bb06161e844ce82d120de27b24cbd38703c1236674e897f12da233c0fd81e10bf617e42fb873111ae274446c89a713c24dcc06a813509d61ff440087f913e61f743cf87cd132e15944ce866b272a27ac185933105a24cfc4fc499da63e3dfa4cbc1e1004617b439885e515c60a541488165078209ac1c19345066d25fe4a08975875e2742467cb8b119d25c61cc88d583ca3dfa467ce9d12da3a740f085fb12e2269406a88cf139e0eb439e88d30a6623540fd87270e620f6c400879f270e3edc09a897513e214f429a85130346079c0bf84e108fe27da4bac3c303f6055c0f184e902fe14d44f4851f13ed25c64ef8b1905762dda467cb2b13fd22ee0a3866b1a6522e674e89668f3b014c112479ba3120a420f0c79b1d3a1c9c0f083eb12be288c3ce84ed1e5a4eaa3cec72707d6288c99b8afe8f373a74393879d03c307843cd885f86c20fb23cdce9d1446257c45d879b2672217c45c479b91763a744af8a230f3622e415d885f268122ee74e895f14461e6c45c885f15fd22e674e895f0f36288c0f0917b165249fc5b68201057629cc09a84eb09da1e8452c8b1d210a2c92431c51b1fb51e6e74e895f144607849c7886312da1e6c9c8898110021e7c99d8e9d1446257c4e68135117222ec4e048b9919e0edc9da479b9d3a257c511879b25b6218c42fc5271a411e6e74e81e110c622e43cd885f12be04d44b68a23271e4e64400879f11773eec2898d209173257c51183b711760edc51182bd11724ed4276899c917723049da92da90c73a744af86091446078459388bb130249fc276813513ce1e8427589f5210a289242fc97112ed1e6e4cb89b683c33a742f68b0107362c0c1d883bb10c64e8c3cd8a1b078e19e41a0885f141628cc52d82d30d761ce40f0485f857e280c50e8a2705a61aec87d90c70fd6144c976479b90be2cec10082bf14ce2b84577813506ae05f4575929115ce146c3cd8f7090bf17b41e3834b0cf225d44bf8aa514fe1ce416986bb25821f843f187ed10be077c1bf497f840204d44b98b6309da1e845ad929116b925ce09a8155069625ca4bac6790bda1cfc15f897514d213b4537929121e229c24bac2bf069608044ba84ed026a1e8486385130f36068c0be8af50a3e2bda4bac15506962be409a897385a605f498992c10e3a25868fa87e090c717b494c89b312e625ac4b0895b12c625bc39f83c70cf20b4c35d81e1a1f61fbc3f687e310c6078492d4973936625d44b989b503f604d43d089af252226b24bac9b3253225d44c089a313822c844fe49758bda26cc33c92990e7e13b486389c5137e25ec4ba851f21e225fa4dfc51303f604d43cd87a1034605f44dd851f137d271633c9287138a147c87889f89367287c4d98983138627fc5bac1fb026a4e82581ce9d1446257c5ba8b0309da348429393b096072dd41b68e9d12be0804511891706962c041cd8d210a262c0c5948bc90e72193c28f8f3913622e1409a92e49e730aec5894b0384020b1c15f8aff136226a428f81350f422c0a5bace9d12be288c580839b047a13b45ba8d210a4e3a4a690c7270a692dd6304891706964e3c0aa8b270c9e22ec9c889cd1302) (ReplayFast.packedGroup 6 0x14845cb864d08122e52417c4af17d5207e1fb8033107214cc29885130db6129c5cc8b1d17191b6e299852f0a62134436d894d171e2e8c29a841908f64274406c5c10ac91b6e299852f082e169623a8b90886720e429885a5186e129c34c84ef07de212441d846d186600cc36d84c108651b6e2058049086516961f7803310723f4c219c30917dd0fbe1f78432893f11b441e884b09e10fbe41c856b07dd10ce60e849f08662f6a24fc8390516127a2a9c7490a6912762998bd708c620c440f44098e9e2caa019c40910721274019451d909e21aa278c53123d912762bf849d0c22185c600449d8afe159c2998463105e20dc3ad886d1f561274613842517aa095c8fd44b586122f62258c531109247b224ec5330c2210d62318831106e21cc43685d90bb6151432785a4881300cc41c8405096230d42bf84351872102424e8c3106123f3c5f644b18afe10d418482fb17da302c02484c7246110d661c852f17fe189430a8bab0823148c92a4033806620e42088435093f0c1c6084435983610cc1458bda886714cc21a922117f110462088033107214cc60e8433093e20bc61d8462893f153c409883b17ae304c8ac8fbd182910ce019843317b510d63da88370db61192219c033183a20e4299843308ca20bc4098bd7182620d442784110aa2306c298869909de1244257849717ca471c60a443380661b6a208c033183600cc41c8c170a6614c434c84a709de213441984630c2e2fe21ffc5330a5e185c231882f106e204c43684330a8a3bba019c8390066159c1f7c53109561a641ff920d09dd00ce41c84110ace2f4c0198c3509623f6c07c8bfe8067159c019849f1862154429883ef097a2fb425a8403101a213c27843ef8a6614bc27f8c2b07de201c4098bd7086a30e4049809b17c20a245f94411882220e225ec4bd1f45104693188070eb614cc298830917da1474025805d082114762b3803d093e30c493188071026154c61a9263101a2164427852f0a6212ac277864f0a39154e2aa85530aa214cc2978041097a048c7d1802909fe022c21a8c2a893f127c797441188223092797c4031e5e11b629785310c5a11b27edc53308ca313c1ff4f37820e493a281c03f1e6e115c051850303ee041c0634fbd8c5a14bc2988fbc8db703dc5fc449d8a5e14c4316849d0db6492c23646db8a5e1b6c24e851c9fb3028c0144fbd892e11b279fc0a1005130ee30a8bf8985320ec4244c1f909e2062601c09d0146117241cc83918052f5e299852f0b6e10ca278c16f09e120e661d8c1f17ae3ce441c4c1f9876300c417875b1e7e307c7d5842518513eae299853122b5300e61d853308c6185c6014f65824600a27a7c5330a5e14c45c88ba30a6e105c0f384de90af1d4c29a483f8a6614bc41e883f1062215c231914f0a39210e421846e9e7f300c2bd853324c63184404883108ca0b1480d4c618a66318279dc5b708713ce63db8f149e0f0f3c34387369d5f19cc398831f04360ac274ec5e120153a4e2fe8a629d1f02ac8f14e75a20e14da6dfc1e908bd360676b823a9ab30c2417d8d0a9a431a342714d1da08e0ba2071c0e3047133065d0864f173d32168f385df1907037c76a4c61a4c6313c23142cba2d60b2a62fc2d3117531760fd81fd12cd313e419880a979318ec31c87369717035479d4b898d061a042b24b858bfa2dde2f3911295db178c576461d8bde118430e4b21840a2c825b1c20f0eae3cfa5aec16525752d2e293853496571a143534b29882e3bfc593c1f308bd2c96102807105822c867ea8100963f0b1c4b64b1d882e10b2360c6c50d821cac91f86610cbe4b1c20e8f489633198491f4b038e8a1c12580c659247d121634284e280f31214288407780f2000403b4aad8e9e14d24c3c987155a263c15d8ac48f434ec474942418f4209541204aa78b2e1cda4c3caa7058e0af44c34aa7954e0afc4c54aff8e9e14e257cd11500523f0402d82b0958f2b1c4c882c715bd2bde11f824d1b012bd610289e095d708141ee4ae79faa03fa50ec46122351e8650e8df483ab0eac39e920721c1074e0ea81d30f410ff63fe87f90fc61fac1fe831c95c705948578f0300ce4a3a570d191051d2abe391872b0d4d2a967518e0094ff1cb4391862294ef1d3c29e4a638e9a18a252eca5d14c60af452f4a758afe17aa4e5c3f9139508de153823694e32abc15e8ac694df00bc92f432b824a0caa4d9c1c113651826100860894d31a249884a678d8a4af21a5c34b258129662fa9010946715d49334a278e9e3e12512c691237d019e2cd8066943f184484f44e580ba1392120c2411add28761228d6493ef27dc38549fd85860af455449cb8b2615921afc9cb06be27f45b7435f86b60d7c51a4a1b9e0e0ffa506c69b0d3e38f24fec359149526de4db84ab095a341a4fbd153052917162e2844093d736744f5489d913a3ef425684951ab127d615a8b1293e33d941eb423780b608da4f6c1ed0a1927464e88e0493d738b41228d6a93a309146b3493783fe24da085c20f0215186630c896c935327444d449e9942e283c15e8a0c926f24dc4b649e58b6e16e46df49e394222afc1a28ab29103095c6384619910218624f0cfd7126f220449b49df813645fa4e8c24f25bd272e5088ad506ba2afa4e2cd191a46127c68e49c18af238fa4dfc56f1d9d128e4df84a304aa)))) (q (q (q (ReplayFast.packedGroup 6 0x82c29181ca8843198c32d856483b3310417d8c46815320fc2c085370a6a07943a788350c7a12fc3334033806602a427840339eb602a4019864b0e3a14cc0ef81d90e2e20fc24e885903ca20cc41a842108ea20e2419c0a90066192c38e853303be076438b883290b31274019883f1eb602a4325871d0a66077c0ec87170a6e20ce28f8838893b02a42998411151d108641f8f5b015200cc325871d0a66077c0ec87170a622dcc5de8a4f075a12745da851f0a6a20cc3a9835d08422ee241fc7490a4214d241ccb65172e290424e8b8c906b14343918534905f00fc7ec481f8772411238fc55d0cdd14ee7db8a62815314ec05487570e921d4c298881f0e3e2e945b48ba9105e147c36d8b98905f00cc325871d03b21c5c2989255148a2a4c1ae83ad0843108490793728e3f207c054874f0a622e9a29dc81f0a751086019864b0e3e076438b86110c2a108240fc4b10151203610785368a1f40841ee443b88f6159421d850e815314d440680a90a3e14ea054c80d01522162406c53d03ce07a438a46db89da29121ffc1950da20e52054c0a90a5e14c47ad85351fd20ffc5d14603869e25f21ffc513015214c4290886b148a02a4019864b0e3a077c0ec87170a620ffc0ea8a8687ff192c1d783fe893b0eb41ff40a9a0ba02a221ac6851dfd10ce213912f085910861ef88930d410ffe28d909310c502a601980a907fe108431e84170db510863988491082e4b1a1fdc3fb0afa2032054c0a907ff105c22f40a9806602a42c083ff08aa109a054c033084218f439893010bfe180c054856487ff00cc2c083ff0866304c60d8611093910ce2198bd71856184463044339026201c93143ff806615f46168c3907fe3002210c7310db6138422a881e8153124400a840b20d100ce41c8033086602a441a853d03d210d4210882f1fb9108621a88350a7a07ac0f481e7086614d428f80a90066252c4a38421107e1cc4922884f88fe138241fc47b0e6e1174344843b0ac910d621988350a6a147c2998b8d106a10cc29a8521015220e42998b2b086920d621980a90e4a20fc41a8533171a20d43a4874f107214cc21a483f8a3e03c40f38536906b02a4258c7270e4a2ca2210c5590ab6108441a40a98a6212c4054874f174d02a62998531171e10cc29a851f0a622e6429e81e9086614d47f48f851eb602a401988390a6221b4427883f1dee11742fd8b0703be07642988b69152629141d6903720c6218a427cfd3109d21b621985350a4221ae2988ba8896310cc01988390a6614c4258886b0c9a21b429a853d0a4207a45de882f08b921b641c886b0c9a14c43a48ba8905f20bc41f486b8a6614c45c784b1086600cc29888590a3e49e429a8537213a07940f4843b1e66117c4a68fee90b314c45cc44b18d2610cc41c85310e4e14d4290851f0961213e2578bec909b1c9c22c482f8922102c02484a7105e13fc257849717d120fe25584a7092e305c27f8c14907b00449154835a48a116422f843b03e634842b2481f83da07cc92185108db7137c26e81f30e62117a219c4330a751b3653b8685263910ce299852f08662e42313d02307b510ce31384332619189e21987250a7a079c26f841709e314cc27845a5a0c60f6a219c4330a7714bc2988ba28a131d245a544338a6620e4219841709e314bc5c84433886613c429b84b9084d13c6299852f03ce07a4271873108be2e42219c5330a5e10cc0f381e909c61214398845f176e2efc2768a50886729dc29e87250e4e1d242718b270a6614bc2198bb6896b0654807449f8e92127a258cba7175219345cc44338a6614bc219449f8a4214ec533447b8d921b342b2446d991e2eba232c7470c4d10d65cb864d172910ce5df864d17810fbe02380a3018d02a641c80a90c2215ac2998434821715142ec40a990720fbc219810b015241e490d84b4815320e401984910152144c7e98834815320e424880a90066109402183f70a6614bc34c84f110921d6c41e8fab09822f745f382fd1812085c096864708ca16944194465a48a116422f80a301ca00a2054c49107ee00cc41c869909e2212441d846d08f613445ef883d009212c440f849f0836105c20c84650aca1b247998509023e02a4014449f90663d0c284850b0e5607b4270447b9072124427888490eb63eac34c83f70066130423d86db17b911ee1fb8047085a127c258847d08f611d4419841b248a300c01448338a6614c45568bba896314cc29791650a6a1c9c3a78e75177d127e299852f08ca105c23a895688cb14c4556895882170fbc219810b07ee00cc41c804308161094248849f1066119425c84b1107b1d6c41d8fab08da3082232c465184520ce01985330a5e14c428984d11066253c5c88ba325e636fc29b48338a6614c423d8475129a2e3c29b92451b7d127e01980430816124421288391fa6130424f8f4f103e20fc2368c2108cb3eac60f84f082170fbc2198033107214cc0858fd324361244260849f1e9e207c41f846d17a203d427884651066213240fc5bf0b82142224fc49f185d042e1f78433085a20e440f810b092220d62788491109220ec236883509720c245f5483586122fa2085c3ef086610b440f80af10721c74299852f03b214c441a8b99171e2e8c0858f5b105e27545b485230a4203dc5498ba9075a40a241ac5330a5e105c5c68b91105e) (ReplayFast.packedGroup 6 0x2c1405585b10a92202441888071076460402e83f917d6336c0208103005211a40448da1022a047c08e847317ce13d48354beb81560c2417c8da71af218fc1c182ed115e04546d0828508e632a427a80f723ba1122282c1230a092fa6128823f1b492f9e5f3836f06e62d2c106924f08452f9e5c78423249e08341b48687066d1f6634c8d8e815b4c546c980ac88d30484020821700ba0fe49118089036e06fc3ec4003884a2f946ce823d04a208fc57b800308d2358410a877d050e36123bec05d07f20c1418382f519b6369c6bc804124323b74090808924460c8c96e4469a4c6202441888110efa201c3e1823f04a200f45f58ca9233e2c143eb82b9056e11a2001c42517ca498c408877d100e204c11f8251007a367402e83f90896000c5f38b0517d235845f58ca9105e085c6bc828b05ea36125f5c0f723192fa602e83f9042a02ac0148287008236141828cda800710945f28d9d047a0174009800301ba0222001c44b1dd6000a5f3c9df1ac20a2465480f723b5000e9318809106220443be823f04a200f411e8be7195203dc8c6800308ce358430582b9050e36141d781af1336491c58b4be7a3022f9c66d8305051636125f3c03f1de2041c0444be584a208fc6c54b0584a208fc6cc429b8aba0a6a4d1c3f9083a4bc243fc87f160a268a5f0c2c516d92f7e16082b513352c1615b82b51399268e4d182c116092f7606e80d7088902b61fc841d082e1594344848309c24404014847f240602b2241c3f9083a057c27084830ac92f6e01c856d0b16100257bc25115ed2f662fe801697af0a54050828e97ab1d7c43a926f0b510a061408ed497a71c943988628887f10fc22e4bd1944e0222534cf7f0ea6079c800862914d22f062fd8e9a977f1d3c5dec6850d5d2ee63a28707176f1cac91f4bb59c6212ac7064ba7a3fa1cc45314ba381b60ac25c7c68509c12dce2108b2a96971a449694b299bce0be468343d5a3524512188c27b061f1b3c1cc429b84ee229a047c3a505a642cc87990a4811b28cc3d887d50f6a1dec3d68ee70aea00dc07b8615254202d416682cf0a0e001c046808f053607fc1ea85450b6a0894187831110c109262c582488f4f1e9c7e14a8789762a1a593c44723ca2c767478f5508852b8e2c0866e950f18f453dc4ff0919294617d830706123422527ca4f05f20c147274a4f9a660bd468a444f81a207fc1e18533163e482c400933d089d17760cd80fa889f1ffc43e8801105a1e141638743040a18742f780d10ad2113c07f85b7016217747748f3a943b146484c49fd9d921844763471f8a9e1c7a4d8c257255d26064c08a7304220aec4d848718aea08fc14c861510e127d626292f4938b132c0a3497d95022a3453d495989fe44b24abc2d31c81252e2a885ea927b0b1c23089e0926b19ec33e8fa4903f082440f48f589aa497426948e782ca1a447828337044e0dca45cc4c503af1604205410380823d9207ec0fd03ae040a44cc4a9094e341a449c73d02fe1464832488d81a2287243bc71906fd21b63aa83e68e971b1c3a5486b84d60dea431c75107d521662a685590cdd00361d2800c894312844e24839998219549754835926a24cc01447e991ce238c01447e586a20d3c52544e58b82111a17eca35067e2cba0d7c1af157e2bec15c8b6c835f27f44fa8ad28257104492a8529041614f439280830fca3d6c53b8fa91f1213940d7812b01864c52095d30109c2138c4ce805d05fa04ac9a3818685fb138c06181c7076a19ac17e8f0526ea2b8a17ed16725920dac5178cc3193a0bf465c44bd8f964d920d7c0c308224954105853d0e4a020c3f28729035e4c5427087e90ac612f23f4d30109c207dc091910089cb216492a85291f52082c53b866b0186104429e872501061f9441a80eb033200dc41c88630fd21392431c0c30ac3070c14a44e5a602218c10b899d09ca1384781856102be0ed41734859a4aa14a47d4820b14ee19ac0618f89082214f439280830fca20d49808f5b1fd603ac0cc87cb10b200dc98a810f09c244044ce81230fd2218e6ac8e5505f2350a42cc08706e61e2c1aa88458af615bc73b48398af619ac7ac45778ae615b42bb8ece906b102c2128551258d1fa684080028fcb4954294820b14ee1b6e3f286db174e13a452546db89ce1b6a3f2ca43173213ac5cf47d9a202043a3e5c55f0aaa17aa3d3cf0315711e2e85780671449199e1e887530bfa1cda31bc3510756193c18545f58d0e0cca2b0c187038d14967db86228a0f15d478b8a328a0b01040a4440f8b721772048c0910eb10d062bf91508447011c06341df844609ba0edc7c304dd074e2b782571e2a41048e8418390ee086202ac5070a0a133a006c34105a619e435d87390c9e0ff429281d30fb2223444c885d24921a8437186e1007612a42b485130cce1fbc87d8f3106fe0df40ee81db03be06040c185b924b615843f287e90c1a16144198257048a003409f878b10ea1762006c4eb081e003440c88150ec601542a5440fa18e20d2006c00d108a1e9c02ac46f0c6d00363e5800d04de01542fa840e906b23d483d893c906700ec91346678c9e1aec39c82d30682149444c86e30a2619e444686a107fa074c42e830d0d261f8c18d834b048a199c10d90c72591199e8638a0e83a70d0416981d28a4b1f7c3f5852489e322e43f7449d831a)) (q (ReplayFast.packedGroup 6 0x1d3c45587a1130214d409a85130a3e46f40ba82950f220e6c3cc81a302fe2eaa404c0870c4a2024495cf5b12bd202627593a48f37080c1008f5b139910fe0528187011a18942a4843f010e0d841b28b30887f02940c3808d0006189402e843e8a932d2c0968f02887f0574009843f025a3c0c5e8928c887f0cdc5a586872519061e12e8066814b2ffc21285950c4a01741fc8f5b014a1e6c2a4823d010a021c1309169030e257c51191671e0a3c0c0b2812d115e0d5c014929509da2f5c13c83b50522488c9a68981026a445c68c41878a920984113892b0f3625ac0af801f0a9209841139169010e02145ff805d07f220241cd8295018e0a3c0c382a5087d25ae1fc805d0a9202145ff802904c2089c5eb839b101224ae5a0929490131524130821b014a3d6c3128baf252e2db459d911d149115263cd84170a921e9c55c8f05025a019c02e88af101209cc7e8829090132ffc02e83f9010624ac01445498f3602947ad805d0006023451280130112057c3128355252a2b7c2a484ed15b11e6e0528f5b17fe01741fc879b0e623a6c303801700ce000c0468013003e295a3cdc0a51eb62ffc02e83f912d6000c04682610026007c51d8b0514aa0f3c809880902ba165c16f81290846429c79b879a960b28ec4b5826100063d6c3128987214e2b1e2ef82ac947725ac046801f0026098400180a51eb62ffc312805d07f228ec211859714af404c52ac62506aa4a549464a3ba14e117406e898692d73f0c4b58ef7158e019a4b5cfc312d6019c7aa80ab0896109451d824d252a094473b8e891d2200f42318c4f1ec128ee55c805d014a2ffc31283f9251a4a545b080291dc60c046a8812106660224516c7251f0925ae7e18457043602947ad8625010e2b1c1138b41252a2c145a1896b147628b452b820521ea139c3ef8a551ff21fe4871935b26e52d0e27584ed16862e045e2911d21c614249aa4b05949627ec5c38b4517963fe410084e916092d060528f5b145d2b1e04380a51eb6189459849fd89d62f124f3c45d123307a453b48ab8e9e3fa2402ca770416031a052cc09010a300c9428f7b00ba0fe4052874f1e0e42448b344c38e9e1aba21fc20b03ed0a06402833f158d029605286ad1806166c8b492851ef62ffc1fc8a770e9e07940f381e90d5e2f2478385350d0a459c4558ed50b9a10848ce812f04e60ba2052cc11026210943568c09047a021404389fd18064a147bd8f5b17fe189402e83f900d6029421f828104362dec3d08a5513ce0814113909116822fe41a28155178a246487a443f8986302a052cc09010a1ab48998c09010e021460192851ef61ab47ad8bff0c4a01740528c13028e0a063a784c90a6902962cd83f9003e0524210843f014a108c781828122cd304e2cd916907f200a408e814117f21e847e182951ea606dc7da4c11981202146019169250a2ffc1fc8491028e052400f8123024204745fc85f51f86459c0738fb521aa06d414a4c0b80ba0fe40818fcf225a26cc0518fe693fb165494a8bd50602354488b8491094a125417f82f1028e052450b81c3024604844fe8e5c9813300c9428f7b15721d3c7834c0380ba0984046801317a1300623c8bf897ff084c012808c97f3057c5c745cf87820a52052c0a5014e173a5f9c68526d12fae0558290887f038421f4be98cb2197c2b24be787720f925f2c59520362f565ea86171ab52f5675486151d692d8602092950602354256ccad91f0a11e439284e0969f083c0874b3194464e5c4af4b05978e2d84284911f17992b76511895f09da1e82563c33b14752b0e5638ac3058a0b0c4e74ac393f60b045c34aab955634942558d32955712b42578e98951b0b045b6497d951a25f41d78b4e942f3a8c6494871a5ce284241dcadd15560af4561483780260222405c05d01112026012801f0026401a402ca2d069e2cc23bec4ad0956357a358ced313b115260438a16889300f44029262811b023422480032759119e2cb8685084511260468625000610942248eab0c2e15246e48467199603dc569808713b115260468425089236342c58eab00060a642ca8eef08e721944378ee70f6e3bd410c4467842a01741fc803f1e7d114e14c85b91de6001c1374449811a184c2b4800308920b3c10c444980760fe402e842500060234224803f0c2615a42298d891a72162c23385a90052219405087c31b8a0a64776445380760fe402e842500060234224803f08a633542338029017e0512233c03f042a1ac41474453884a162c777886510d23b9c43a8ef523b20a64229821519ce3c641474453807e01741fc882f005202846e144498ad2114c9108219194e331c015858b1dde21944348ee710ea3bd48ec8299198a112465544538c2615a4167c7b117aa1eba046c003084a10342ca847320363aa46c58c1918363ad466480f70c2a023401b8a3325421ed43d89161106e1f5443a8467059a0b3c2ed845326564aa2239c425000601741fc803f0a9200a410a84728a930284239c4691d52362c75a88711b8d11a62ca901a800708fc0014449842a02ac01441158846155c224400384a236740018be90c2a10945f2857b24c6202c43a85d90b6e2c1408a8495095a12942558da119b6368c4ac8da6822b094411e8af7084a2f940018be91b3a498c30a857b101621d47848d61042a1df46c285d90b6e) (ReplayFast.packedGroup 6 0x84c4194bc5842e084c10a839307221cac9614379842a0de45e24be586ce1e723dcc17d0f710a4e2e880af052520ce1b1883290c3007400a808886f31d541f58986862b02bc5f2431386f20c4c18a8860964b0344590435b86b6168c561480b8ac61554405493d840a24f2488c35916491f2e10a821312220aac88a81e90e4e22c497c87cb271614e45f9852709792fce48892f90426085445891150e4e0aac0f487cb0a724e2c5f9852109792fce48892f90426085445891150e4e0aac0f487cb0a724e2c2969365042a1c0c14647cb8e4e3d5c295c52b0f9612f410a918e943b0854147828d0ba202bc50e4be58ba24d923ccc7990ff60f5a5f0c217042a0edc7dc4bdf8a3220ea5eac217042a0ed44144bcb842a491c82c8bc58f960a3a56fc20100e205d243bc877063906560ca8ade976f083c7df4b8b8c020aca374c68706d11b9e37487110dcd2e1e16f83989703181c9a74b7b8cc22eda5b0c4c51f8d2d162c5856f048a16aa5a1c8991a010f6639e920707b12d061d58a9a8c5f18bc63e863519212c9e25584971d592c1625384a509263ac256fc217042a1b441cc4ad983fe07f44604987a71626b243fc87f130d2a8e1d583a915452b1e92683d695871d0c9044a8d8e9a3f2a538c74d0d4d29a62f5828e94af1d343544a559026277a384c72d0e1129461e1817f23891ade34383348d6b1adc35a854a949f1cac3844a3b86ba080c58f4a0b97b2188a4f4c21b171527361ae92a893031c9429c496b9aaa34f424c8eac927b17bc49e492b892634ea48cc9611bd523fe61483f490b70a5414883b10505213e1d690c120c64382423d15f15d5068e0ff817f034520ee35c873d0dc520de34384c290671a1c198482983160e42405c66921fe19ba404c0310aea3c5c10c479d8ea20f9a1fcc5910f39090657b824087ef0fdc1fc84268f0f2944527473f8e7e034423085ef058a168c3c347a582aa0f1c3d290c08f773f94414885a8f7304f432a92e28f1709cc146414da42222bc094814c8c870d8c343833303ce3d02292c54d0ab214922d8c643090d11ce55c90a686d71be43788736815b15f4167408d97be2bec15b89c6810716c44c6402b921623fc15e890280070174015808d00060dac3dc874d0c521cc42de85f917824a14353857d25fe11cc04183690afa1d347b1828705162414056447380561ee4046800306d61d3431487310d4e179c2be805d0bfa3d6c239878a8f7301741b5808d0f72429c7ad802b0f76246415847bb8e621c9c2de92851d361a9c2be859706d11ee604680031eb60dac51389868f370fe420e91a7171d1e462de85bf0e6d0dae046800306d62b4c7f5805d10160054015808d00060dac56985e70bca1e2e1fc8a691efe1d4c0f3820b0c5214d480087311782213c29645b1957e0aec5544473920622dc15d88fe86d73d6c1b543718a9a468a1b5c08d06e211cc1b585b1011a000c21287910c2e0d544b08e768b6302341b8802b24ee036c1448b4e86e302340018a7106e20dcc305808d000627a43c584eb10750dc6305808d000627a4538802b084a0d541b884ed0b62185c9348e768f23182c561808d000600ac21283550b6339cc744856f222e129434c84911d0e450c746447380ba0dcc2394597883a1a4497f4473a14e289474d84230562165c843408d80ce41f4046846b9eb6065e235819713b20b04569446b832e0b0c163898c88d315f421fc63d0cdd0b3e7c185650b863b520c3d2d1027a282a046c08700ce036c5a780871572019c109805d07f240240ae808c814b16f42e18fb0811b017400f80db010e0f4408390a1024e2c9c77b87a68057029401580871eb6289c1b9402b884a061c167805d011200ac0c380a5002601040468d511ea20be473142cf847a2f920c3c0a5059e0174020808904ba02340908f5b023a061c4558fe906da1c949bb4187814a0b3c0c3805d0082022412e808d1eb6007c0638295052209cc0a3850907810c9e0e09254859f3d6c31289d9059e189454642cf814a1894167825d15a50b3e0158187084a1654853829720360b3c69f8eb5007608643d887d510ea0b342ec80f70b6216dc75342cfa0360c9c1678219000200ec66a858b0f723bca193cd8d064e350211bd0a7269e2b1a015c0a5084a00ac11e825d17ca08da193c58b106508de0c38297084a165480d8d891d52162c23985a88057017441b802a80ab111c22e402b88d2061c0528bff084a01741fc808d0b363d440448fb3002200ac02a8237064e397c17c8d4e864f1a4c2ca8251087e086482085ae846f0a541f08372832f271c5f08abe831b153c8cc40559f663e7c194832707a20a54148827704e60a9411b81f7031a0d8c1dc83bb07c6065c39b847b00aa1eea0c6c29506e6343c3528be91e0e2f241e0818d0da511a602e8fd0887f16545ea8d51095a445a0c3c43f084a2f540528187000611a221fc0a5030e0234009805d087e11ac0448f5b144e0dc225bc69306dd11ae312808712563d6c0528187011a021c3128809160e057c21f891702aa1e6c19c806b08d605d41b6813b17e61e82235c0a5010e18944048b07087e1e44423836d014a061c046815f0c4a021c3428bf917e61d3c45586a708d61e8496885350c96144c25b8003084a11a2404c087014a061c04683390c4a01ac404836712be055c3cd84e914ee))) (q (q (ReplayFast.packedGroup 6 0x15411f874f0a6a22ac380831680ab08fc2b180210abe17ec3a981951e02019429a8a770a3e07a402a4195847e158c2aa8f7508ca19a20a5c14b0329087685d8c62838708746b182fb1ae506560108025003a00547ad8834829706544a8814b118a1f2c15d823f0ac600942aa8015077e4e4c92c902b1016102c4a3848d03863cd20a5c8c511ee052c4a38753004a007401080150fd2142429a89550a26147c427817f129d052e01087cb057608fc2b18025003a0054248814b0c4a01943dd87e8832b06544628461128906562ad8021032a2314012801d002a0c5441a4195832a156c11f83b90c160c5e9c584bc832b065447688f6832b1f2c2ad860b0be2065419e88c7117e035427d88d70e76187c46d83168c3f1f2c108861f117a0b4c00690fb11a61fc487687cf112e22da30fc21704262d2c41988cb116a13ac469431782fa1f2c06a8533047e0e6c10b821315b223041ee88010ff245c43e69121029e0a843398317066e22f227dc17d0f9617c4305823f07361b541dd88db15b2230430f87431fee0f74430856910021fe43cf87cd03420a7c01b8970867b08fc19e83bb0f96156c15f8199042e008400a8315114613ec67882fb16521bfc60d44fb826a238218ac7cb019e0afc2f8823f07360c5219ec55b032a13ec3e582bf0332009400a833d0c6224344c381450f7623aa318c1990ac600942aa8015260a051447586690f750cf63e582bf067a18c40cc8563004a155400a83ed260a0d840a286690f76237400688e88f77085c09a87659a0e0bec67846318332158c0128555002a4c140a288df0cd224bc09a864f1a0d13ee012801d0042005441a823f0ab60e6c3e582bf019e17c418acaf5062a446a0cac19517c225520cac55b0e7606541ba87cb0be2182c11f839b07920ec446d8ad90eca231c46688c10a6603540bf86b90a3240941ee87bb0baa20043fc87f7105a1f343d584fb14b20a7c2c686308ecb06545e58375004a007401080150eca20d2318c6311e491d963e580cf0e7617c411f839b15ea446c57585d3016202cc40087f90f3e1e1441687cd026611c47b582a1009e3e043e4876507e249044594c1989d6466a2adc9511832008400a855b0bce306e06393648ab730643a98563003a15542ad8c1b0cd219bc29a84bb098a1b3421184269837085c4518d0e983308fc1df880b12a208fc10b92d7205501962be932c80c301940304ac386a208141638ac289e313c485940e581ca00a23dcc6bb0f71305e380863d25623e62344c4dd215e1a241754c158e621c9c3544aa78a3e14e40f380f08f7f012409184c1029116be3df83f88b5b185c07c80770ee621bc2c9c5af0a7e16b229dc593154d0fde1fb853a859f0fdc16740ad87ee02b25f4c3f717d12bb61fb8aec8a4b0fdc2924c1387ee42a214dc3f705352dce1fb8b7282070fdc081442187ee1082417c3f7105d10ee1fb843a88f70fdc23d4c1187ee400257cc3f715f11b061fb86c097130fdc5c44c0b87ee404a604c3f71d39300e1fb929a97ff0fdc9224bfd87ee494a5f9c3f7221d2f7e1fb909097ab0fdc8864bd187ee3e0a5e2c3f720ed2e1e1fb9008964f0fdc7db48a787ee229a387c3f70e1d2c7e1fb8f5c91530fdc45441d187ee0742580c3f71e9128761fb8ee282c70fdc0b1407b87ee01ea014c3f7005115961fb856493a30eb495490210dcd26b61d290b290ef1ff43fc87e30fd621da2e2c5df163a17146414987842615542b18669047a26a400a801d17a125ce4018422928707c439b49038aa2240a49dc3ad17bd1b862538b2680571b84015492d876e40e2449c3ad112506a636281a8925302849b54927831e2e1a0c8c205163d01e60c8807892471a04580403380662ff248fc3f7052e1f2c7e04909874625ca481c5591ff9240628c92e48c07080c30148fd84ae3c82298c531215523ee1e390ce91e707fc99848f1868a4472477cf55253923b61df823e91b71f2c46d82bb057e24ea46dd2d50f95200e06e845c847f200c7d4823e9007200c4c348a3804a00540a24861826a22d2401d017047d1b863e582b5057224ea1d0c74920750de628c90c085270e7419d8956847f0de411f91ff12aa0eac4d683a103321cf419c8215051e174414988610d761b84451880311b62172430cbd512590a4e17d829287430ce41d583a10526085414782fb25521fec443873d0ba2218437043a187560a4c1d0836511de0b4c47688f087431f2c2b185550426085433483a111f523b65ea88f691b7081410188b50186236a430c217042a1acc35d839312590de61bc89328743193c7048d8705323702149c7cb042e084c10a8dbb1baa0a646ba423f86f20a4c1d0894312520e941bc89030426218411f82511b0921861bc886112050e8614983790f96084c48282b5067a26b406183a113a10cf619e890490c3084c4e8433d842621844d44293852624345e28927042e08541c8818b11fa1f2c10e837912860ad410983a91acd0a4e10b82150722062c1bc8293067a0eac479433d86f20a4c1d6893285270de43e58293067a08744764293842e08541c8818b07261acc5e281950f96247c491890111de0ad40ff851905250cf61098bc506f223b419e83691af923b610b82150722062c0ca8903121223b439e81ff14390a4e449829320512f2e28c894e86f32f2c1bc4833842e) (ReplayFast.packedGroup 6 0xe1e322838691eb17045ee427d81be09f2364c4611f3501e6364807889ff4be400e448d89fe12e42a78447003e15442464847810a01fc043801d00511e9e0fe88468f4b07ec3d2479b8f361212227c461089d165e2978a5089c7170447a41878922061a1fbc597215d0f6667983091bf106ee55f834f142106c60dd81b0811b18947f58465011a00fc044805d018e17948718432836306c41ec408d8c4a17942f085e71fd60074046874d07ee2e2431485590bf617dc538843308d2109436691cc811b3d6c1b98feb011a1094021808900b2016c1208bd309c62e9c612408d9eb62e9c31285e50bc2182c1af8315084e2f6c02e80670b3608e47e18c8f0f4d020e0468082991f3c1411992fc990f0c141838d2285cb00a40c7c18f05c9320e66a82f91aed2a0667b82f91bad25f6540897c98ff37ac6fb8def19e600f425691ba980738541848cf68693300c68d434386920d0a4cfc1fb133d2f86199930b14390cbe5f08213065d3186148828307070a441c18294989f177c1484b7f96fe0ebc5424c47a3de488a605d30b181530ee169817d10ed307e60f8a4a8a4b179c2924c398aaa47f261bc3b705050b9611f82e5072d30d65b7864f16e10d0e51a8343145530ce1d58ad697b725a45ed4be99afa37a41238e6e91db063c5c3489586ce0f02313c73d0c4d1d1e39e920f10b91ce639c864f0d410b9613d82e50729188e8b3826282c7058c2704483804a120a292d1ff0e8e188c882852511da22545f447bd85321ef24a7c94f0e6d230609888c098634dfc1734b1997122c62617cb89247d30b65c48b290dd61cda1c3c38705d1286e4688de9060233d21eec1ff07bd095690783dc84a7176412a8253190d1766737825718fd15ce2b98a1b0bb130ae8c08f9c86f30de45a54939963e24e424442df846a0b7c0144c29a42e1342613c397031e22f41c946e98dd21a9a405c80b21d5309656a8a1109d62b3a5edccaf1bea37ac1208bdb1ac9286670a82fb1bad28561e681f6941f08fc5f487069403280450c8a0f11262852200c03d0b160914200409b8b76026c22691ab2429308e67a83091c1130865f480ba983f2934518800d145530762b685691c25306e51a8b6f09d62da260acbd3066527062ba89c082e305c40b98c4898070c041818d5297c31a3c1994bcb8d1e0cda5e2c07d1ffd280e09d813d1405097e153825e8d971b2c1cc4b2997121a9a58fc6d125152bd65c48a70921b16742b245f78bee24324c4c989067e25724cfc135133d213e7e2823a8ea31d444274ad986c209a252acf9d1b01064e493819292af1a3c39b48e987a20ab476a805f12ad006600c88e8935f284409a8a60930f185c07c898e93030da494249718bfa0a5c3e583d10e9a2e2439b49698006109a4abcf9d047125567788bc482bf3ca40af49538b7e1b2c2b248e9801e23a24a7d0490d1a15924a6ce5305f2350203ad1eb00e925164ed8967138e23c44d5492f87a214ec7a9492588f64c9a347c68f0d161592490c2970f961814300890d884202ea485c6a30d4a1cda47dc5c30ac923ce0bf88fa8e6b4b440c38a428e5323cc34f869b1d49188e39487350c45241611f8c03072d23ce73886991cdd23b660a911291d71d1438348e980362be20e5c1ef03d2072a470c1bb036207da46fce710612345a172c2e50ac922fe45f8e9e91bb2e2458f48db97921592200c56d0801043e106810e91af0c848b348d3810e09a2466d1fd0d5a15f45c4443f8b0212fc21f48cb919604ec09e895a919725a409a897a918f2c0438241f583d607d408748c186122ca23bccdf3033e32ba2a0c7790a82231a3bcc0f7006e1de446048c781ee024c8d688c0918b058c26f48c1806e476a45fc3091a5522f682382ea8dbf1b7c2ed4193832600a245bc305060e341a45ac5370a6a079c88548b382ba04ba451c33f12ad09f613e8193205d218628f898101e117fe0f78f4d1db617fc22f4647825a191c8e7456b8ad63b9242fc0410c55213e34392cc906707fc1a791f28887111422185c90a19202e19c825324c226ba2d2c1ff073e16947dd479983fe0ea43cc88f28c2b185433447f194aa1eb23f2c7af0ebe46c23e7c4c725051f2624a92688f7700c4027824300e91e264af813b0f411dd600790a284ff09fc1cb46e38082488a344c4d90ac645cc89b4681852a0a4413d83c08cd3093c40446318082051230fc0750f1204fa2b1c4d91e4d0d5e3f28b6f06ae28d22adc25d1745155634186810e623024889452b8caa146c37144fba70e304225ec30926d911960088f1087b300fc83a437980ce42ba18bc4c12435057e344815f09bd052e79484b4803b052c00e83158ea606520e1c7752291015635c851907b100860bf8378803b23140e18953062e070c02a82170426008418a801d16960db200ec01d09d6253218ac31506a20d5c4704317862e1f2c46d82bf056e249442f890a862f0c5c010c23f00420eec25e4021847e008400a83b9018d0cf66ee82fb1c610c5e18681c300aa236c517836d06290aee65682fb196d070e0e188db00aa007415d852b15590aee0128015028a1eec47b401d804a007401080150fd1070e41980550f96085c10982bb056e070c49042bb8576241218ac2171bf20bec6e942bb86ce47fa0cac5fb0c510196262842e80ab158c2aa80550cda142433440558296)) (q (ReplayFast.packedGroup 6 0x12cc1049162877b49a467b420980ae00fc10483bd103e0fac86f87250e4e206c57c82ed0aba15441418a68896706c401c803f01120ee48b141b1807200fc04483cf06e60d7c6f59163007200fc044805b13c606c46798df30966090493449e3807e06ac0da907493130dcc1b4874f12031a1c35348f59a3e0be472248a98ade410a42dc291156a0a52408c25124d11b4e92e855d14f51ade15792768b9b4dbc31f85cb8252049450a82e88b830d7c5fa45019ede0dca25bcf290ec904ae182812a87b3172c1ec43f994922e942758bae82570be46ea41158c122402087c4a5095a340201cc12b0b822fac01c83f902563da42e0885a807302340958039021e1704212811487f304ac2e08039011a043c232804305221734044805b0a0208dc42d410f8b8204ac5f5810f007232cc2e08e2f07f204ac9bd80eb1c5a15bc22285df269e155c6d98fb11fda27ac95143f9884a38b42b78e190b12010c044805b1ad627ac51987ad0f5e3b9c3af83f9049216ac18684b71be1170601c8043025602341a0857f0a12102a280c465150e111222ac24d12c104560d790d9189d043e087811508aa045435b410f8b82043c3698039084a023428085c11b261b4c01c804302560234627802b068215fc90181af08164c6c5e88c848b831b4c01c8043022a04ac04684650112016c57b85c11dbe2b4a369c6d326f61b4c0958c4f11ea2d3a369c0390086109408a812b011a1194044805b0482170464f86b787da00e408a84250086022402d824100ae0164046835f19724a1435b845f13c611844c445c1868220fc272445587da289c1af43538c7e19ba01ccf5b06a64dec4b48353144e0d4c075811502560d7c6f58caf0072204493143538b8202343698a8718260454095842700ba1154044804106a63dec53b874f03d63c1c45e8343198d0d4e1af83d9185a331a1a6c353069a28d22e0c6d3022a119409584e50b820234543801d084e017420c8089008222a441f93811995331e67982f91ba5216e14885cd10b52a1e00190d910fd172633793251791043e09583cb262a364c106924f021e035c2e441159eb60452369c465025617262ef91e70521140686c81ae822b0dcc664874f0a6a04541fdc043117104561b9836919921d3c29a812b144e304c5438f0314ee07a40f38465003a1a1c1e7842700ba045422a841912162f242e486ed0a020fec3698c2d066e3fe40334ca99512192208ac427022a4cbc280853a98ff06349c04b4395962b4c230898c8b970c041818d0688d70c2467d4389968a0cce2b791de85bf0c0467e41f58e3e4e02095c38902563d6c0468b4f01b606ba095cb430712289c7ad83731f0a1d243928b4f01b6035c6c981f5041e3c4c095931508d6109402185cf05be090419a8355193d0b7e109912505be0cca235cb430712289c7ad8f850e922034046846b0cd613242e54b438712289c7ad83731f0a1d24406808d18fe010c5b08a75141a2d0c1208ad498ff0e245138f851eb60dcc392931518fe090419a8355123131fe1c48f850e922d3c06d808d06e23fb255ac27307812a2609186308a8311342a0446b86e62ad21c4c08d08d60e22535c17f0f49240e1c182ec871302341c480430112016402d80571eb6240c3a7853511722abc05d8cc70d59240e7ad837304821c561b9835f0e290e26609801d011a240c7ad8a6b0b960a4414a874f0a6a29dc0f588ab1eb6109c66d8701078209cc13d83890a76108429684b50c7a3e5c34288c30e6d172e1b9835f1be237dc5448c7e8b8f172c2e3890a985b0e0c90849039206109a535cc13243e438c31849039eb6023402e80890082336c2be890314ee1d3c0f585350dfa30b43518a6a92073d6c1b9835f1bea37ac6798305095a0be46f48ca91ba6240c7ba4cdb99920dcc665c35f07b1332605d874f0d5a2abc663cf0706d13316895890a920304d44804cc19a060c2471e4bd5879e1a1c3c848c18d4a2f523b2c8c10ec92d0e2ab80a51fd922a645486ac942700f4509471b8e3640a2535c7910bd5255e1e7895694bb17a45a1447388e6436215ac2b514d60b0c52e423384ee08ca65cc05900b61adc1209292995739a491e8e6a993f37dc6578df11bea2b069358dec9023177c40892291b552ad6506835f175e37dc6f88a898c2237d2509c0370076327a1ffce8f07fe462215ac2b51511278e5098ab5068a2b021a1c34313c500ae27f802a985b1d3c02e92850d5e119c8a889e696871d14616489991322d0c2578e388d1335ac70c8ddd0d1238a2506ca0d1bea1a646fc4be997fe117a539cbd105610ade15b82c516251ef67348e6f1cda35f46de8be90c2e1ef2118c23117bd0ad652e82b514e529ae52e82b914d532a65cf8acd0b462e72157d12700b6449406d82ae846708cc2b24715832e2b4c56a8a11131a37c42758461159e1c545654ca7a4162a3a64ecbb316de0eb454c4c93a702323e2e1828c929715744a54c1792ce276c27589d49827004c7d0448f89aa134c28f848e97bb019c2cd88ee8faf340c17c8de28ecf1f5c3b3915697b715bc12882ca97ab1a8c3c884208f73079c0e345ad84b216b21d2c3a50f7114ae1d7852a8b2f07fc2cb42cf89fe0b3a056c4ff015917de2fc85f6881f15d42074ba78976305a538d11518250a6e2a7829a920715744814a5189fe2f52453c4ff114d) (ReplayFast.packedGroup 6 0xdb2491c0ab1eb610bc001825d010a29c41b6854906e22d32417c9611c211be669f82f91ca11bce1b6922326ed02ae05584268de30394417845a8a7709d442344838bc617a43798956883f00748de882e815710bc05585e30bd2021c491801d13960a4c0c7c1eb14ed02ae217805d0bc617a4043801d0e923ea428485350a7a1c0c37881e703d207ac001853b04ba021457680ab031e0a244e7841e831f0a340c7841f91861b6a043c0870005063e398812704ea120c20f40e184ba000a055c70300ba178c2f480e10156140c22e40e18de21be44a7853b265d02ae1468419214e2c04055845d01c203940c791a497231d247c74b5b947e2622582d2171695293e1d48a4e9543288c32781e0953f2f342308bc29413030c086453f8a7e10543b649cf855a247c4778731090526de58289b692ef13a45b4496383d614e21cfc2c7153e0e7c5ad495b92b6259427689ce92b725dc276895b073e258a468c8d1141101860da8060870b254c1c282e107310b961708aa0815708fc8c480ab05c92e0e9c684d492af255c1b64b7f9c020c1c71842a9a32634741548c3087970f2c1b08d8104c52df697d8764923f247c1554b79854e2f7a311c3610c452d3e3a780bb0d4e2abc1588685125d2d367a982b09693095c62482f918c507860f089dc96830b1c5b34b0592be13b451147f58fea250257cc74f16511886310853c9333177c4cc48dd842a08ac15388dc9347268c8b34af784c60d948b344d38286134a562c0bf157b03140144ab98642464a460c94b06e223040fa4a8596920e8c5424ab7a2ce10a255ac9611c2919265768b010c912a8e9348cb09543472c4fe4a5b844e098a516c28d0de6178c2f4837306da098c347822f064228b2529c8c9031a2f2c1b641c783de07a40e34a3f84c60d946c0496f94a625bc51f893d14b52a761318372870b07b41c28336951724841564a87955e0e6253dd2bf1c5a095c6354a699242287648f8ed493772d3454549439376052450e8121066d0e3e1918325071e250c0fb48c1918243323f8c7f10431297676e8f29099d293e1d78ac89347268c7e140e581c2039251eca8307462d1a384c7270e1128e63928a4e8e671ccc27049c9860a0c1c6a149bb8022451a4bdc9c912f60e7c4dd47d98fb2362a516c64915d9060e2c58182942b42c4338864521b90e3e0fb838f103527f650e83368b631b142d849eb97222eac23089d68dc32c143708eb3092a3b2a4f1c9611ca9270e4ce9201115d231646282e9264a3472462c397184e07bc99288c491a3234455047338e561cc4399894e8b97172c17548bf8a7615922e0c5c1117d260e05d88bd0f0d25de4e1839f130525d6090925092d72f0483040839fd6020a12ac73d04a925a664c80f519f925064a0897512ed06ae6198abe80c305040d58061005124ae06280bf181524369a680c6846317f411844d382822f7a23bc47709a5175e2eb821891eb29244b38461148105c60b88f7c91a313ac54e48c5a56e0baa2ccc5991c852016468880506063822011cc43004637c2073c60701ce0aca42fc58b23051cfe03882010e7d207e101896c8b330bec74640639e062ae426e84df0b32018a40dd2b705d920164688de88f7b22f4794812109a1009e0138b708f730e741d58b588f2f2a8c5bf471585f2392235bcd5512d612a449545c1860e1e5a2b9c9fd178d12ce5e882b304ee1a3c486447b938e11845b2447385f6394a1b5ccbd199d0bde17b836b09ce13ac521436b947a13a45be42f7970628e42768b78856b2d9c1d58ba0827b04f409d8a06855f1e4c41942938bc62972120c24116e20ebc541424187522d020c3cbd106d5049e3038e9a811b3a3c77b408983da1ee203ec1bd036607da015c7270031000e0018a270055016623d850c80731844682402b800600e4232803f1009000e7ad803900b201f47f58187011a00ac0448b8706e6000c7f583d1035d000e01c8107020a06c41aa8feb017a00ac212803f1de2049c95b8003252a231457b928c8007030c144828b000506c61e792b72169022602c8feb011a00e403e8187084a030c1b9808906aa4494157847304e60a2414285df252a4d6c6558e6c811300e40838105224e3fac0158088811b00e402c8105020e01f47f58187084a00fc1b985c1011a0a4c1aa8df51be237b46b282b51bee09040d842b5851608fc5c38ef1256e331a149c0bd145a302a0d8c611236a4a3443284d720fd02361b985c100720164082810700fa084c5c38ef1256e02341aa8cc6811b00e402c8107020a084c03e8089970e4adc05e803f145a2f8202ccf5b007200fc044805b06e609040468039007e022402b80590e29061e0d8836f07da061a104c54d1f99061e4b4818680072bdc0018feb01d61adc3de82b51c9623d41d486171589061e1af803904120414083807d1fd606c41b78bf51bea030c42f8186841306c41b78039007e11941048be7018d08260d8836f06be082401c803f0112016c02b8c13011a21fc155827305120a141738241252a2adc5628293157908261af8039007e022402d81b106de37ac1208960836325a40d88039079e01f408381050186217c78d80c31fd60dcc1af8df5030f33cc0c3823f1bd22e1c95b82f71ba5061e6f58df1050a0a2c6d58df70b7218440c38572836306c401c803f011200742328a1d1826))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a47c6451191ae098a250c227144912662ac868b26310f965e88ed484a7094c177cf6f0135094e17b84a11296094c4879217024219c417783e5100a144413c8499108e09a2288c28d21ba1c3c395892a89bb258473c42f785ee321c46f44a19f52094a23dc35f259e28ba233c00310150e7e4a9839685ef0c0417f83031a65094e7b7839f00060e7c17b82530136202c1af809b14c2293c46f439f8136094c17b839f259e0d5c50d8aa10fea39c21cfc2f7073e01fc04d894b06e2098411d846705d60ba48de878a84a7026c17b847b08ce0484318824104a61ca456a449984e621fa23dc39f0dc6119e04d890e873f026c13442f78e923db404d85e90e9200741ab82f70dca265429385590d8e243c4578c2885ef026c48788050bd2178c00e814711be119c4e1839f04e63e3414681ed20f21ccc25082f6873f0e7c24c847b13750e7e4bd839f150911ee0a38653093228dc69142f785ee0ea4468446b99c6288a233ca230f421e24984437987ee42bc46b8378861f026c00b9213218d0b3e20e84dc85272ec42308b96839b11ec5b641bd95e22a0a0d9c9630f21061e17483cf064a1e4204dc187155a061c1678293002e0dc4233809b037a14a40d9913f22522d6a04dc187002e0b3c1a0830f08ce1d3c53a8bd505260a1c34981cd07820dd41b4823d0d9610b412e86f309be026c2b5846a861f119c167801706e2061c149887f22520c3c0de8529036644fc51f430f802e0b3c0c3846710fe0a4c365874f0d4e19cc53a8bd5122e257c0aa81e1050e0ce41e0860914ee10b40f2806b061e0b4418e87e70fbe1e543fc817521c2272a233c1870e9e005c1678a7517aa16fc2bf93a90a260d0414982870d26073400e85d106720f447aa829b1daa23a43c8821b04ba08a406481ef0ce61a14233889d0a220ed468e87648a230e6c1e0830f05a23ca428886e70c4e28d45b28a83165e2dac2998a6a8dcf25bc30486e716e22e5c49e8bb0913b144c44e83b51a3a344462b81d31a1922761cd83c1061e0b4479485110e12189c51a8a83165e2da45b5860911e5189e926885d0c4e1ff435c87e306362ce2384c9dd16e20b1c5d846e7930a26d44fc88f313e51b2e2128af68527061c1498aac8397495c76a81cb018d0b3e00b857f030e00742f18c2e8527005c0c381cd003a15fc1679079017644a414985eb0e9e14a45ea91bd13050b3e00b8187003a15fc05d91290526323c2f540e38bd60dc44a5829b01c60b3a347cc5716fa34444c38d0e8b8748cc90a4499a6b60b1c4ad4193893212bc750418786e60db41e78193030e08f436581cd002e15fc1318043084a42bc34783410bd6252c2e18b3121c61d9419287910dce0f041ba86f309be026c23586990ad71c242b588650f861d6c7bb92151b5d1c261848cd0813736e46b98e1f0136389a379ccfd061238c2373c28d018e46f448a82ec8d1f142436544df9c4635bc6da809b1c350b8e17184b911690b8e26e84df0e4a4aaa0c9c6cb039a007400b857f080e0db411683210a1217ac2df85c303260b8c145878685c70a3487183c08327064c18841878d96073400e80170afe0f441b6822704c60a6c0fc85eb0d1e057419b812d05c6061c26846e58e922c044ca46cb86e6005c2bf840b0086098c0e6836d0642089c56e87648c930b1c54141cd839a26222dec22916f1120e1148bde839b07341438017062e01242bf840b24260074241894b188e17ac92a85bc8c330bec6f144d593b62dbc5d7893d1729120e143828b0bc61bec1df8b1909060514516873109a9073600b857f039a17ac2e1828d064e4e6a2dec1450782047c187453ba3020a349cd81410e1d073600e8017009215fc20585e31632484c18b836d0b7a07347d49222839b0f3c51c801d066e14ec0f681e703e601840e6862a8b7b0db476c822f1472192229dc7090a75167670286991c1114ee51c859d0c9113968e7855923a5138e45382ab03de1b2a26ac11d02821bca093d0a7024d0e1614383850781133654484cc891f039422f43eb9a4a0c2474c40bfa1c61e8200bc017084d02ae9348e1080bb0f341734017885e021c2178003010a097400e80bf0b7a1cb4393873101564e0405d8017118607e400f816308f201720fcc085108e063e13a891e80bb000c12e805d123a0fac5ae836c824f26645c0405d8a7a14d40f381e90a5a138415584810a75005e05f80ab0b7a4e0405d842f000608f439385ed00ba174419c8127002e2ad436d83f91eb63cb429e85350a3e306c0fc85130c3225b43a186990ff62ecc64e86e5175902fe2178087017e02ac247801d031e2302247c42f000602fc1b3825d047a0174055894b09aa2d3c272874f0d4e2cac233848f13ce007c27144e580ba2ab43a786a70d0a119c4f3919d113a2bb226ac0bf085e017426a88ab155a1d3c28f86310d4e007c23384e513cd13564558146817f02ac63f8f5b124610bc001825d047a02ac19c836d136e02fc26a8513092217444e78aa112be288c0f088ad21c61fd437384eb113e2c1c3ee8b4b05a20c2c4e5c135150502fe49189b706da10bc001825d01560dc44e54061803a4e6c05f80609397438c37186311696007c0ae8b83239a4ddc28f872509ca44224dbc42f0006021412e823d139626dc576c7a1139f49a460149cb86da00744a1814712af1c947f4494f9eb6) (ReplayFast.packedGroup 6 0x298c27d85f90c7a11da171ce0d095a33f2129c18704a6005c3564253830e078600e86e6830f07840c38c7e83c301841458023047a094c18790d703c20b8c0c38341050e0b9465b8f911b72389c4ef8037104a1edc90e8e3c85cb0b941f6835685cb32bc6d58ded1bde15e401b844d0fe10b8e6598e311be238642bc80370d3608643d7875f23a238b20f0c0610046094c18790d7030e0d0411e828b050e0e6c2e882e305ca07847428cc30a8239fa0f0c3ed065e0782171c253061e061c172859906920484909804924aa05120f0c1e116620b8c3d0430f861e094c011823d156a0c0c48c430f84a6061c1728253030e008c11e8061050e0e6c2e884dd061e2a84197cf550e12193c26a430f84a60fb2172c3ed05c90bbe8bd86b085cb11ec23541e183c219345114253830e31fc1878187804617941298433030e0984134807f003a11fa129c02321b62f4c0c38269003a094c24c939310ae1324170c6e31951094e011806121b62f4c0c385e10bca007412987530932199c7bf939305de079c1e082e1065d094e813825317b223241ec4253a1b649943aa902703ce17f460a82ee830f008c2f085e504a609740c383f7129d061e0c385e50046094c03f896b0865094e0118bd3030e19ac2f2801d04c60b94219859b18121e5476c89250ea63fa412942e5804601840c3866b0bc21794143801d04c6436c5e990610cce17ec2038fc306c20c842148bfd081617a40088013078211141368488830f008c2f28061003a2f4c0c3836d05ca097483085f9164e438c1c242e5830e0db4011801d04c608b41178c0925de0b920c3c53b00c1008e0018023030e0de4356842f08a62ab2011c18700c2202c14585e706be008c4c645e7830e0fb21bcc5e1030e0074466837900c2000c21789f510ad0de60c380610006202c2f3828b0ba2007437283ed06be008c3a98535132625744c8898b0a2622b20e4c4c5118207c40e4418786f20184314837903a215fc9d485eb0b7e061c6628379061f3d6c04d418783a215fc1bc85eb00c2000c1b9818718fe0c3a0c3c94b07620f8c63f81870d1e1d92314c3bb0dfe026a1bcc6310e9a17840e8857f0006007486d862912e217dc205800f1eb60b941bc89808c633d6c1b9453b87c23dfa24cc7530bca3042081cfa9028d018603081030dea1bf429a434383da3e62177c26904c201fc0e5cc2b047506ce700830519f9039e5b08aac80c301840d98269010a098417785d907a2039c081857d12964ea40fa834314a218c40f481f3051a243429481ca868715f44a581f50c6214ea177c0e7020607d4177810301ce13145568c7e85df01840d980e702060dc463f80e384c220dc42740618c760074081857d00c2039c2f580e30e9e2f52030c1b301ce040c030866b23861e7431f849910fe0d0c6f482f51ba50186001810305de132c31c80452302018421542ef8366039c0818c7f0f3a0bba31dc0e718fe040a31cc0e71926040a2ecc22b04c1167683c828c8a0328d4524841d858e259a177c0031016000c43f8171142106ce0738103002e07d42be84c50bd631fc35186a50365039e17780e70bc2040c00e88cd0cd50bbe20e82ef0205107608180e7003a17840e888cd219a18ec31c857d04c2109c3a98667032a268a0e8c003085d039e0e885e1020615f4073841d0e9a06548e1846910b218ec4b884330d9611de366932e883b039c3358102880f09749a9917d091d039e00e80e70bee298a073c01d03a2040c7b780e705df131442b40e78afa039c9918a5283a31784081857d003a0bbc33591c308d2074431f8f6f20c23dfc366843306d217ec0f38fc3066d0bbe00e8f6f20c217dc1b942538a5a215a081c2ef0206179c12940fb840a3f5407d42e5a0c22f0421641039ede040c001847702060bbc1b982e527360bda172c10305de0d7c1b98477004625042ec8e711326193c4c841038a021c3c1778103080e1074172828921c6031c04f90db072e25f48308bd918450b963c4841d0a02040c203870f0bc21794177801d17a61d4c7bf885720c2147c0ca84fb03ce12e45ec92030e661fd42128a1b04ba0db437982e512fa37fc701859d1bfa113426c8bba8feb1c3c3a9801d0bc21794280819517a6436c333842d1346098a3c4c501083a14a40e7441d8a02040c38784c710ad040e3878501003a109c081841d0e1e10bc03f896b084d040e23b870f085e021403f85e5003a20f4081922317fa418223bd0e30a01107623b841d181115ae0798ca08a0315ac17785010e1e15ac177878900fe09747b785e5086617841b683f712d51e2638785e50ad610cc3c48795a04e17f431147898e1e1794177856b085e102c008826320f2436c1b68ed914b6469446a83948ad71c3c43682ef0f120d7c00187531fd2051c2b59079085d1e2638785e5003a09a4130807f086611fe2cd8c0921b62f4c8c0875320c2199c42b8fe926922f04296847f1e051ca641c8e708e1f094c177c01d0dce0bbc35646e78bca178457a46e58bca17845c48a56814f029c5f44453898a1bf40fa4247848e114a20fd163083d1a363a489948d1713fc53942cf8d1a0b3a14dc4ff053518c610a88fa8c4f00747f5895086270f1418945e9891624e22f1c745141d123e55b82628837106c247456b8046232c4a08d1681cf0974217408d811a039a175c2eb05d2)) (q (ReplayFast.packedGroup 6 0x15a412c806b0b22092c4c789b11a92354c07b8d2300623c548b680570f621ebc3ea88750ebe12f48ec8593052e353427680bf07dd092e6a98d5d0d1e3294035822d1abe184c12c859117e203dc691814515a508b603585910afe41e436189b11a92354c07b8d2300462edc11685eb014a019c125468f9aba1b9c6af80af00d61a3a373c61301e602bc0358591021a2762231c83108c51b9612b91848a0f15bc3088ef90a0d1b861288d068a0708f4001445788ae2384281424b8062354c66f824b0b1601dc68346cd85e20012365c0f51e450146028875d22751ac63a98a0a8c431804310448b968a3e4c3dd4283a3160a0a060c9fd066e030406c415f82be122a012c0db0049199e102885c8c2f0be465645ff898a2b8a2d6c18b142a0e4208fc84524d232044528d7e81c7047c07145a9828a0dca1c7d047071d104e2dc8f0f1e110e7601b824507110d1e90882f68667416c44542cd8e860f0c1a3867922320642124c50909621b6a0daca3d07520e7453e40f782e61a7c2d640a3a4421a6489e4073a3a2306489d405787a6188c14b8bda800b00146bd8e611cca09142c5805718fa00c407b405780ae18ec7334057849200dc65f803b1a2a00f472a800100e600740028d7b1cca162c122856f1cc2303430885a910ca1d6c7738ef5052e109472c92150826396c22580a307de015c2ff81b512a909260028d7b1cca162c12280f71cc101ce043807281ef379c03bc3331ddd01ce07580051af639942c582450ade303463e8031009e01cc3b687731dce21bc86585ab04920c343498e47008a0dba002cde71cca00143098076800b001403bce670d8601da002c07701d6379c7328251059a185c72c86b118fa398407b91e1197e00ec0028d151cb603841f781bf121d185e16680771bce398407c842518f90b366f38e6504a215bc80d8e5480ef379c732825113c6379c7328251181a164433386cb18fa09a478a89b111fa05143da87b10f5e396402587710faa1d7c2cd80771cc205bc30b8d15059a164c275829713de08ec3df8f028d97199c2c88e651bce021c12e8e611c8e1ab430b869f13f5199e2c88de71cca09443658c7d010e199c4c746cb9bce39941288f1513621ec472c87d500ce398414b861705991b0e07580228a7f13640288f230a7e01ca358c56f04ae1f9478a469b8ade1f94953468f821a008a333c6171cc118f62cc80168c77021c01145a79466141c3d785450b4d18e61d783ab14bd18c645b8c228c53024c77e904f207d188636190188bf72f5c423420797a2081a1f5c9c907d517e6027824307fd175e2ba85d68bef155c2a7906d118d17a65b3839d16a1179e13080028bc300dc8ae926688cf08f423345cb83ba03bc0d243cf879e05143748372879f0f3c894836c8b333fac011438f871e172a296cf29220642da258c52d096116467f5830e8afb42f45a5457ba5de2c122bbc687211115c6161835907bd15062898aac8963105c258905d08bd14b620b87270c41123e7f9834d80060432012c0030221005600a8025029106ee1a681ba84e316e413841df8b22077a244c51f08ea2a9c29c872b259511b639b83251a390ffe018916e81d30974853405780ae03a218bcde304ae318a072c1ef01c908fe5578b02828b289c022412387720a52022c10d008a05141168feb002e098c18b846c808b0514116804501863c7c3ba9223024610b48398263051e166c11f836d14b63c0c49483ff12e511b67b78489119e0db2106c46d16dd051611681bf028e3c7c41e8123023e047429683b1248e0f8c106924f1e8e0d84131823f14aa3dcc0a284c7091d14b60df8f1d028e3c7c08f8285041e3e147df872326a11206240852c8913083c06e811087972d9c5ce82bd161908b608680c3045908fe839820d1e8e0f2a116d0170a82098c1168a271db108b6244823f202a098c8398f6f0ae2296c1168b87116641cc4068f850e460e5421784b909f641e42a78ae08ae3289c1b64489a0e60a14244836107820e643918f84891312242a0cf470c4610b2244c489078114ee2bf801689f712e420544dd857a2c5a26ac3210b9512f630982cc83bf0a6402981de893315c42b48e3c844b162c1124489950e0db223fca17154911ee36387490e0d11e65e8890a88ef160435285c711b511ae54b82bd14d911a625e8e6705f2357a1cfc23f073d114e2bb8f5888872cec0068b5488532dec47541f183e207bc95b936e883731ec17d8c96880f31e464a43f798ea0bec644412f870646dc63040e583e604bc072438587060f021bcc27b051d0dc6011829486934e6c14a432f837e4e6a187c0230c49009e3dc802685df44c4370428b8af615bc7084287803e094e23c816282bf42bc0af41f585ea33c20f5c227214d07266248195861231ca0c3c12b19e9017602e88bc828b110c28540e78f2222fa071c1ad0289018649782b08047018401186fb0e0614d2056c2ef22ed003e007801b0835008e0118187015a038c134808501ce1ab2071c023030e0d9c00e8061015a065404d828b03ea038c3e281eb079a072444a41958afe3a4c53186cb0bee10ca071c01d1182026a056c023030e018414382530afa065400b894b06e24ea41348085084e038c05688ef143a07cc5c78c0108d1038e0118187032a005c1b880e285cb49345024195830e1d340ca801d04a6) (ReplayFast.packedGroup 6 0x5540ab89ab094227521b7c06b03320e5c4198a8902aa055c4d58f0313a90b1601182908587140409a816501063d548458b6505024c84597420b952e19244bc41cf841614a47d69055157a073a15fc357057d0a0614082fd069e1072160c26902c90afe3358728831f007c0c74287850e2e7215ec2c718690a1e5a089d28467120c5384197952613ac503416582ca0adc04183ed032e070e107802482cb08cc34983730006020c7a382330d26070c15b816512ce4e9c15e90c5050d059615b81c304661a4c1b782c502ca4e9c5d84165856e292411986930daa13ac5d28165218a084454b899f015a21845d542bd93ba0b145d841c384661a4c1b98a1104661a4c9d390c515ae070c53042539fd6094a15bcfeb01061d4c129c0231f9508ce1198ad504a6276c16090c284a708cc56a8feb175e0b0c78d8b6e846708cc5138083056e2b5c1298083032e218c8198a1114c22aec1f68363218e2acc2898ec2856f020c15b819710c640cc15f82c51762292454b8b5504024a945248135270a0e9c15e8b3a857f27744b389791372317409a92a5270a0e9c4d582bd85a2190a15bc08304a7008c54641e18e8e192c0f0423384a6412c12982b704664e9c0cb423381063ec4135800301b61d144969247021206ec0da82bd04662b4c5088a6115761d0c0fd817d07b61fe43f5838106f61acc78382d3156508ce0418003248e2e8c1198fb0857b020c001924717463ec455f823390160af432c865f04660da215ec80b248e1d141e74253810617f412982b7975e2b5416182c516de491c4ed42538106180430284ff18410696305862704a5020e04182111efe0692143c979015a267c94889d6838702b44cf81c284a70d9c61c41a58106069412989d9056e2b4c1438bb1260a0fb47b78baf06c20ec422142b98bea2cea143d3a70105094e0418253050e4e9c58b428784a606944cd82c51552020c14390b915e50a1e98283ed162a0d840068ae484a7069404182bf0572263412983b1077626e44ee83ed06ce0d844ed800d1355094e7b7808283874a4456841af886212d20d2cf1b010502b60cc8147022220e40564111833204d409e8a42815b19ac02b40838bbe04441e580830bbe2edc0564083810606942ef84dd176104460d785df041a020c2768110834b177c05681af041a021c08680af0186020c088820308d627341d684ed10020f2c3cf880d0a26147c0d2817f17560af458841118bbe4d9a06bc28709021382041c5df010602b480a820f010e044406b8bc5106a28d449981af041a306c2768f8507961c9412940918122070a2efcfeb0046020c0d786b08b9305fc5b5459d88422be2283d1810b9106be2c88a270159020e04181ae83c33fac0f044b79a0612dc02b44b9847a000c4d442598456254a022cd2f1a56011412c8c4c8893141c8208a32808b112469284251a56011469884491a4a010c25c8d270b3a46d411e82451f4e334a2cec0451a6218442ba886910ea16747848ce48b3b21943ad859d04a233d22cec589008a34c467a8077017e167443344499a5e112467a44018c221002123c7c31dce091a2cec44b0bbe34a229fc003047a258225ccd2f097234ac12cccf5008a34c412c86150062151403b44b9810e3132022c6090046460431e857f19ea03ac7f582890b3a021c29384b9098a31349d48d2d1f623c6c513824f0a7e06bc02290d71a4d18f640680228c13349467a863d08aa345a29fc0310a7d0e2634c8388872f04d4304422984e63b5415582290e5a1e2c47683968ee70b1c81b475d8a321ae43fd88871f150e461db847a866709cc1c881ef06651d565eb8afd05291bce63f809a8c130d3c68b44378aea15bc71d42438062090c1c443f387e6024c21b42e58de61824172474b8d320e721eec74307b917fe31f85fe8e6712fc97b461f805e05bc30f413f899619aa005c00b027d018e0318bdc8e1f0f243d188968e0f454c21742a18be20a8225bc4b70c96160c181823919e512de25b823d04ae000c62444b78afe34142c080570d3233f43088625080a2ebc5698b9d0d5a0d9424b84b719fd1b4e2b28b010f221c2a246c48d0972102c00880130da50526090804902911c0e5eb80c68dfb07b40f381f3256e0c8c7c682e68ae32fe48ea453b898e051a103c215040d111e1018570850f004c14343e58e92111a1d9c36500050dde1d9874a83e307940f842398bca14ea11ac2390ab2084c2a683e5046904561d7811486270ddc18944b389fe12ca311c62304d11bc601f86f087a30f4446e4015802a250a37dcaf704d10f361e68c2685534654154412b873604aa119c21504651b163308b02851b0a54144828c888f1b145844441809213047e740a7888e029c22046f383f607f40ff89648513021c14446e9828a0da2144c289021918e631c8ac9075229922f5c53b0bd51a2e06d868a8dcf2edc01146e1a02e008a361c0db14a11a3e10183a913e220ca25ec611101110ee21d87430e7a2ec221dcb6d0e762dc2125c295186e0a4202bcd5d1a0e015c2248d42845b3ccc21d40579aba015c62d8425010e35246a980231abe02fc6a6822d049633ba231d0e30822419c205424b8b721b848d7422d8b12177c683844b04a23bbc8f080f790ca1d6c43340bf8c2211348ec846310e5015e683805701f2354a02bcd5d0d1e32941168d5f0c26))) (q (q (ReplayFast.packedGroup 6 0x3b40a7815716d21a4495d40c1834a28d40d2813106ae0e8c0be8165010613fc5158a4b044e4dcc3fc87eb206a140493b8ba304d609d4398837b01030b44060808113f9049e0d2830d035209840988127067628a2098c1ff1469049e0d2826104be0b4c1d1817d01060a040988a3513b619e49b9911107fa1fe410d86bf0fd6275c1bd826b055a049c24f425f9fd6097a098c17d07460694130828105a6020c14b82af10021fe441687eb06f642cc1bf826b0ece1c647aa831b043622c415682ab024e07bc15c82c702610ae65338baa855f0e8c0d28261055e4dcc52542af834a28d2140c2d3034a1f843ef87ed0ff20dfc38883db1469098616983a302fa059411e81fb026a055419f887705021f8413087ed01da1c741bf4281a4b60c745b78713265106a616981a502ca08f404181a90a4a006407580db04be07ec09a833f04c24dc410d92850561098616983a302fa1f9c3f0879f0fb61fb40d0924912fe0dea12fc2d3074605f40418a35149207fc19d93790ffa1fe43f187eb06f60dfc135871924ee086c18d41a9a3020b4c18683a302fa06940418339035228d40ff825f04c217f4524850126f21ba43fc80e10fd621ac93b4261a302097c0d2808316ee140437480e11745097e0d28165010613fc32f865917a21b0c5bb85008353460419c82d3061a0e8c0be81a5010613fc09a815510ee08a40d486e104be1bbc32f865908f1097e0418a8d03f60ce412f826101da1c5c5f78bed07b6184c5b64261938e4de44ec425fa302021c37441a9828e198441e8745010613fc3738b7b03522c0c58e853b0c42160c58c4229808a051c33086e70851073e1d1817d06ea06941e08b71039e2ecc03d8b3f06760b4c526813502aa011443b90b1265210ec7f58c0701da277203dc16501060d94113868710aa3bec03d8018839f2dc40ff837507820e8c0b280830d261d041a883db0ffa1f8c0e78b3f044e2934056813509d601142bd8ba8839f1a4c1ba830d05a60d2c60f41a582ca020c7a281650106426c8198f6f07720eec0d283ed06ce073c4ee8b5917662cfc4848a9a839f0594041909b039e2cf453c80ad133e4a4459c41cf839e2d5c5ba8a98839f003453e80ad133e4a445a941a59ede0eec04181652066426c60f8367034a00620d8c0db09fe08a203dc0db09fe422c11381b104ea2e8c03d825e838f0cec51541af869e0bf208ec0191f12020a00cc3ed00310226011828e80572cbc1638b3a80331404041801900561cb430380890502047413983b505ca082c09a81c7039e271c5978b6505820f1c0aa853301a201ac0ba876b0f1e05dc0bf882707322dac3648f29035d073e0e38019023a0ed410582e501120a0401587270e620e6c2808165058e4de41d387fd0f2620cc03586af20ae25120e3c019023a0edc21d83b504160224140850116da2cec160932902aa01ac15787fc823b022401587270e6200641cd8501023a086c0e38b6d167623c43578bae838f14040e38201010600ac08e82a704360224140860700320e6c14b82c7165e2d1c5b283c702aa0b0c169853301a2082c9b88fa90fce1f84384882d03c61fb436481850ece4b820e3c11d0436022401587270e6200641cd86af128902de1fc82c7182d0226041802b0e62059484583cb010a097a015c16501064b3c00c839b0a02020c140802b01123ea438481c713b2271c4d589b9040602dc9bc41c781123ea4384802b050200641cd850101060a5c10080c5058e2cbc5a382d3023a086c9b887e70fc220b43f692e12166057613587671eaa04c63648b64823b09840b240c581062db459d8b55224602de16987fd0ff21f8c3f59371211e4b82044c02b050200641cd850104160f0409a8089016e0b1c59d8b5502aa05f416980ed10ee1c5c99440b7a30204d45978b4702aa0b4c48480ed16de2f8c602874512e9022610582e5050200641cd850113b2271c1d389ab137230ec9bc402b8032020c13983b51ff2037c1608afd0589006628080830032082c09a802b0112090449681b4811301149cd837080570b040b280830e6200ac113908b066202dc1e5827302ba01041a3402b8106181c2808019041604d401582c100d60804140808916ca2cbc29980d1078e05543b5817d02fe2d1c9008b6a81130a042808019041604d40158083058e0ea459d8397181e05549cd80ed0f162d5200cc02b058205940418fa90e12047416380190e621cb448e8b5501122cec0069285175d022611380b712560f2c02080888033140408e834f1f521c24015820122461ff43c982c7018a0b0404184ff003204c4022813b039e0a1a098c08300323ea403581310082134c0ba9071057e053c0aa82b8823b03147d482c10a020594041836f00820f3c00c81c70466134c08e8121057e0ccc72085f5168e0b4c59743cf82ca020c398872d123a2d1c1e58b2f2162228a1e5c227211609d4605436f818a0b04280804502760a1c99b808309fe00640e741c782ca020c1ab857705f903167d487090876059404184ff0756009c5b6827320620ccc13e891d1eaa422c2d681c71e521cac359872d16ca0a0459780c5055a17bc0b1821b0a622da2015c9c700560eac1d489dd1f5225e2015c501074e0b0403589c7069e080c4ec874301060f6c3fe879306de25e40ba813102760a1c27f81cf00563cb21d3c1650106) (ReplayFast.packedGroup 6 0x17ac05285bf018102de00c80b70306047205bc1a500ba03145b8801902ca020c05b85570a9e157413b829b14a2089c0f78b2f001a2d1c1da839f06f102de0d2805d018a2dc400c8083016e060c5b68f890bd6271c0c78b2f01be03a20c7c6930056069402e80c516e2059404181eb044e2d941568a350bde03441358273004e2d1c2758b6911ce0b4445792e121ca4ab43f941838d2605942cc86b081d300345a340b78032020c7c4830f034a017400c80831f12271c07c80c502ca2db42f581cd01d23232015c0c500ba00640d280830bfa180408e85eb016e00ac5b740b7834a01740628b7101060064396891d168e1aec2fe811d067210ec30086050e4e17b427f807b165e28d401390ad16d22dcc5b38655027613c40c48b6a8057031402e81a50056020c00c85fd0e5a24745b6802708fd00ae0d2805d0106059400c85fd0d263e244e38b710e5a24745a386bb16da1c9c1cd82bd001a00ac1138127046e140413684eb16d62da40c28f2d11ce2d9c168851515620dfa02ec05d0ea6020c129805d80ba020c0b281a5003204741b682270106049c02e816500323e2405b8549108e296a093c011031d03b62b7818281bf0ed4064c273051d017600c81650106236406480810672017400c81a50a0243847d487088193020419c805d02ca01ec0d280831fd62e140ff802701be080c1ed885d0e262cfc5ac815505a64ba406440df92ce199c5264081803205940418229023901768c081a502ca020c27f808101be3fac2fe874d151a15545c281ff12ce1cdc2e88a4d004e081402e40df803206940b2808311b21402040c0810ffa1f7400c81650106037c09381a911b2069414383ab02761954076830a83533a4c0414127a1fe0062076c01901060b4416981cf076a0cca06fc081018a080c3fe87930193055400c808321fe2e8483e8019034a020c38480db021201ac09d8174818b3ea400c408180f6006451580811f522cfa040d1810daa01ec0d28165010613fc1018127135600ac2fe874d151a15540ff87370ba2009c02ec6b303c1006609381a5056e082c00c86d5010100668c080c5056e069406f82590056090400c8339041614041b6813502aa0174391872d01920f045a38d1d05a6301c07640c98e5a069404186d11ff206f45b580c90a5e29aa062c2b7034a037c12c820b03fa090421d870900320ce40b2808309fe4aa416387fb110e06a402e85010d661cb429580c5050e08e4367822b08422aba0d4c1a5056e082c00c83390e124aa43fd888704b20b1c06f802b03522ebc49d800d175606c45aa4259834a0adc12c850083631b440d84259834a0adc105801906721c244e392a90ffa1f7406f89ab048210ec09a836d00ba2abc32581152492275c36889b8839f073c4dc4239834a0adc105808304e60ab4396805d0361037e0d282b70032059404183650de6089c52d823905560a4406f8afc847309d41398afd0b9d08a68c084ff0aaa2a343a685fd0d522f242ec8c0883ff460454685e509fe15542fe874d0e6e09cc4a9822b116101768c0808309fe01742fe874d0aaa1cda02ec081075e1b540d280190a02030409a81ff00ba0f041a4804480bb1b5405d805c83ff46040d28501026a020436a8019018210ec03d83af0106192c485811512420a1c0a3851b008a0f041398291015e46f4301936f163e2daa0d8c08301021b5402e81a5003203040b281b106da1cc41398227124e4c3c48f8c2d007e098a0d8c1a50102020c36a8273003203040ff82ab01be06c4802829083ff06940418165256a00620d8c1a50352069402b81350a0106a636a8c350c9e49cc16389da80bb069400c80c1010609cc0b28ff9055a07bc1138399052246f402e874f06d903068c086f30472026c9d4890a8103020c060812701020edc496827d0f1617f40638019008e005c4894081824e03040d2808101062d1c4dc82c7206a2d52093c1651e8a020a060c1a5018202040b2808304822d645d98273024e1c2493b81a9044e2cfa093c08304e606945b881651162086c1138b3f11e22932060d181010206940b2808309fe0304093824116b209cc0d487090bfa1d34546855511621cdc2f282588353020c13981a516e20cec0ff8feb1ff649dc5d8843b149a1cb410d9379026a05543fe87930fc620cc9b8806b05a20e640bb9271015e4d72093c07b034a05940418745170a049c0d48229076e06c2114d1810106036c0da8b4716aa28c40ff833b26f205543fe87930fc620cc757806b0dd21aaa0d4c65f0cb21b0a093c083170a01ec0d28019024e06a45a381cf858e2d520d4c273076e24b436390f70726181430081f10136178a093c1a501062e1428081351372271c1db83a90451030603d81a502ca020c5968b3f076e2e140d8802b135502060e78127010201ec515808100f606940418b85005626ac5978b3b0e8604d40d785a50a262e42040c1a501060d5c060813501022cbc59e836d0e8216942898b91206a0062040c1a506ae0dd40b28083044e40d4040857d02ca020c0d48baf058e3d144ed41a9826a1d0427585a5174a144c1638b9113a902060b28083044e04d40fd81a506ae08f427f829716de06a44e382c924ee2e8c3e9826b04ea1cc43d78081074605f41bd87ef0fe61f743cf830b0342194493341a982ca020c0f58b650a66089c09a83a306ea)) (q (ReplayFast.packedGroup 6 0x21f4400882d12f212c454780d109ae23e454b81cf013217bc30e8fe52416490412985b70b3e1684206913b012642bc40b881514f220842a586bd058102465038feb152e02343498f85202e1d5c54d80b9150502362c88a99140e006454b8f5b15060f0c3a18203012208f41ac84470ffa20043fc87930f821e143fb8a2712f201c404c84b1155a2a4c289815702ea13a454885270a3e2a6c0118a950d7203fc0468a6d019e43440018c7101f60abc01a818507a9023677b808d0862086c27c825b09b6183c14d40ff80e2244423881dd14da417c27e409992f22a5c3a18019151e073c59240919532289c5308a9715323d6c5418743140e23e400c8979031e0ce41b2881f14f21ff440087ff02aa1f8c416887d0122429418e83191526163c33d84b1151e073c90586c92482187459285b723ee15a413040919532281c54b8f5b150600640c78339103e200441687fd0f2629841b28a7902aa25e410183c311f20b4c16a8a7d012203fc548813b09d205d4549806f09622a3c068920b0d9249040f1809900a103fe363866102b9024654c8a971eb625e454d82410122281c7ad8a830406006449e8a8f09622ab4549851309d24094548851f152902465308a99031e2a5c7ad824115360d9453c82d314fa0b5c1688a071506006419c881f0ffe21f4400882d0ffa1e4c0aa87f912f2080c1e188f70baa174c048817500d601bc09c821b01fe04a4258842d085e2a4c20c84e9152210142ce412992f22a5c00c81288273281c7ad8a830032207c3fe87e302aa23e487a831f152619f4258908d194d02461698a7d05ae0b5454c8a071eb62a0c00c881f0ffa1f8c0aa88f902de04e409d8a91012243d418f84ef0cfa212c2a5409191f2006410d809114da09cc54540918e86033c868821f012203ea07fc31104f605dc0f782af171603fa0c7ca99152e25e45038f5b1506080c1e1874f11ee006426186ad177a20dc942868315262cdc53c8345103e1ff43fc87e3214a43d4168821b09d22a44210934b14fa0c4413d817703de0acc15780ff819e29b205cca9906ba1cec36a81bd017213ac54940b9840600644b68801105a1e1430588f709ae12c4547818f12f2073c92080d10d9203fc592809300de44ec3bb80b8837b0d7436a88f709d62a4c2588a8f241625e40c7c0871f0a083c4068bc5021a4c5c39280d781ae2e1a0c1c6730c361a842e8820a82bb0edc3464129951e1d0c905861d0d924904446856922aa407c8e8411d824247c2083c10f095233da082c031132d039e4b480f90ad50176180805c81bb26745d3406986363d9c034865f010e036a034c31b00d2037431f86c7245a1a2c176801f207a0a3a06ec08706363d9c06e874501b50376034831b0e16021c383810c81b73b6454e406980d20c6c31f82170dea1bac14482eb064a039c2478107085901a618d8feb0c7e085c06d81830dea1bac14480dd02ba06f419280e700d2020c2478105085901a61908289042e07bc094811d031e49c40348b86831f24140014183863618fc0c1811d0b9a0c8c041838b051d060e0c78183020a10ba06dc68b01b613520c7c31b1ece063c8a5836d0d8e1d144fb418f86363d9c19081831da2021c3308a9c83070c6c14640dd842e2ffc06e8182829b19841b940138c7e0edc176801303ae18fc1db82ed003e1c040a682e924320eec1df86f70dfe1bbc10b82391e0e07d40c785f7065a0b3436a824b214e171418942398c7e0edc176801f115e1c040a69219077e49b400c8238859b0b34043842e823f128c08f42398d6e08e2189c01906260d5c6798deb195e37dc6f781350c510c6e38086f70a690c4e1ab8a070ef233ca166c3b70c7e3ea49c442c5852e1f2c5e842c39bca0be4682403380661c3a160c03305990afe0198312857b00cc43d42b980661e9215bc03322410ac6019878283c700cc0f142af80661da2156c0330e410aae0198882853700cc3d541f58dee1bbc0524187807a00ec67b412b830e04ac0fa40619f860182141c2a505050a1e3b2832107b10a061b38268810312243928723010109f62b684028067006401942758c8e12e2136c5690972461a130c54b0be220543af91390b56207452c41938326011212fc2e722f20ba212cd23b090d094e1028ae6802f005c14a420b8c963eba0e1cb0d0416070a11cc49b04530444548420b9e8a2c320ffc87523b107de17c800483e705f41bf41e186420e1a0e7c979151e118454b41bda3021bf20d8d1810da506a68c08456834b46042d44145a30205120c7d18108d9060e8c0838e82cb460423b40e7a302039a0aed181118904768c0881a821346043de407da30201f2078d1810b8d03a68c0890a818b460476b40c1a302435205bd1810c5502968c08736810746040fb408181e211d44f6407b85e20c04685405d8606015a015ccf91a06312421b86e4804f0bac7dc401980ba00640d28165010600ac05b8b6f0102009c4e380db0ab60422013c05d034a02dc5b7808100f62cbc0418019014a037c5a382d3018a009c5468b6d146a0ce40158b7101824d2c9b88b690436429c15882ad16ca07cc13592e10fe620b4920840d0909030602e81a5016e2dbc03d8b2f0106006405280df168e0b4c0628b710d76009c5468b6d052e1f9c3f0882d0fda26b40ae837c814b069402e80b716de020406280830b32) (ReplayFast.packedGroup 6 0x167c0c88b2104a61fe401687cd1122013c03a90ca806f029c02984250086007405e86250032004c04485e700b602fc01b8a0d175e276c2308b950de246f4231884d1fd100de7ad80af008616048a981d7032614d40548509006e1c9c22c8184817f014c001823d084a02f400c8013017e37dc6fa8ac1195d02fe7ad808906ad029e04380538112006402987c5141a09a44058ad481131ab404483fb1559028608880f881131ab43e28053803205c413484671421008e0118037810e107a011c0030046021c01b823d003220ba01bcafd084a02840de805304ba00da029c0191be900de00c84de8047000c0118019014d008e00c808715fa028401b856f000608f40448023065e061c4b082191c16384c0ff87b0806f021c01b80530ba2000c11e806b015e2bf404e84250c4a116c05f861123b200644ec8b931eb621cc06881cd0ebe03ec3a08592817f109457e80a10ade000c11e80bf04ba063c0538931065e09b4432886f1dce1edc10c92a7000233ac9028cd8817f109405f4053884a021c01b856f000608f401180531cfa16246fb8e8b00ee46cc22680f680a72bf4050808b004615bc001823d04ba063c19780531a0a38bc6b88e1d0b864a9a029c0c71d7e36546a3858b00a5031e2c480c7025237440298cec818f367c66e8053807601da01bc003047a00dc212808715fa008c0508ebd1d06373c12e818f1c4a366c19780530532352c01d80ec806f109401f80370142021c0634037810e000c57e808b006e08f47408dcd1d7609742dc80a703be365a01bcafd011617442b78003047a18440e3825d051e0cbc01b92a70d361eb46c88e17048e372a01bcce91a8a335c01b8cfa838f000c11e89e5235e39ea05fc0191be202fc6f641af85fa06bc0e3424b8082012421742398d2622a211bc28d06e1085e3be8d41095e3ae2109c111008907c600c8c64839f12440eb889883673ea404641ad8e7a143c41d4193a1c6102a0c6c2f91891057e0b78d04802b18ec00a808721c61d520a4c0191c0904fe00c8012812715d42d34015802a486c00a8087052a0c9c0c74015802a010c0eb82f6802b00540a38015008601147e3847f0c4a1cd200ac8ab084a010c05e8f5b06da11fc31280e1215e005402287351f5219ac0498786802b051c4ab8014812741c40af81930ae6290a01bc5b903bd004e053824b012638c409f8581029200dc0d9831b246e1a4c00984bf1c521244716856f031a06b463584251c3213cc28e91d0835b024c718813f0b02052401b81b3063648dc34982df1be238b42b78cfd007606340538f951c323d442458d6a831b029c01b8cfd02de073a009c013029300dc0a48cfc802704fc0498e310b0200dc00981b2814f00dc0d980a7012638c409f8581006e33f4009814985f23772009c63f002619ba053c149014e098a0a4c0a7085a00dc67e80931c6204fc2c082130b36052417c8ddd036618fc46b832125120e1c2b282c501d206b20a4c269014f00dc67e813f047a021c212801d014e097410b40a7812638c409f84bf1c52386426c803719fa045c2628e2b092238b42c08d6b0d12158c2d7863f10321d6c186876310ca0fd4237854309ea13dc8e88e210d263a3c05381f1031a452c18d8f8c827f00dc11b8e0d05c610bc07084b924d1024e01b830919f900de716827f006e1a4c34c8e310996040c09f4037806e09fc12d8ddd0f8a048478c8b7e806f09fc0a487c51c62484c71585d104c2024c716856f17f608e4659803704c2487471642398f661ebc43c875f0a8e164c2d586d90dae08e212dc27f05f6096a0a4c289067a38b41448e310d3238bc13f8261012615bc0a484c1098e38a4715862d0cae22143af91d11c320aac2128c6a855738b41448e310d32024c717827f0292131c71584c11c5218b432b8f39111105260a4827e85131f1413fc261012649a47064261847a092e0018a7a8127092c7068bb5094a12547158e290126092c5da8e0d092a38a425291411c55096e3e28e308497092c635825b1c52124c24b8e2b07f638c212dc24b18d61244282424b9c5a095c1258e31094e125c7158e29091a3884716856f1366110465981990bc1092e248804903ad024e4ac8e211c5e16dc89684f524c6201c4098439012626cc65942398b0a161c15e4237842e33f210fc27d0d323e1a10bc3011be1082e51b8044836f19ac32a805681b32e1c06c41ada46e452c580831b04fd020e0d681b7010507be51a8a4912ce223452041ed8a6e13247ad90e303da0ce45df835683db12ec1678f030a120904046864b01020154105813503de289c331865b171e15c400e856503da0c42105c241011a0f0409a804480ab006451a8a4d00aa291a0f7ca2f06da03e2040c51f0101073e0018c6a837b00647164197860a0c1c02b416386061b3205ec0bd0045043647f84ee817b3fac0438f85202e083c3928727085a10bc406857f068229d440185570abe021c0868bc5008e02f421184fb02c5063e02380c700462f5a0c2c019011a07344f5889305262772005c77b0f1a067c005415d8aea178209cc7d10555049e0938236825316ec0ef40ff84ae112207cc01919e502e62dd82570979026612780f922d9024603881fb0ffa20043c9878503c6177456f408d811a065c7ad809901220c3a04cc01915060244926808d0e82281c1ae83df0ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c36d84eb0cf20d2c87384b1171a17bc14d86b301aa070c8fb924113a50356168801901aa0a7c8b8826b057e05dc1cc8b50805b080c06b8019106e2e7c36d835d238212c42508a250ff22e340168b0c826713ac007410f88c22cca06bc10f01ae000c45581078032041a087c0d7159a003c0388a2713a5035e2c880d7159a2e7c0078b9d09d62e6408784b11719043e39f8f8513a5035e3a98725173e1d24001800f09d62e645ce8acd128e12c45c6873f13a620341a6820f262e2f1406180d6820f08a40a38c4880ef043c0838e0e80bb26f4637402980ba00a474a405d80ba010471f824d00ee3ae493484912262269203bc0291d2a3b1471f830100ae0bfc09980148053021c00e814f00ee36a412e802880ef10947608ecf02623b14122807700ae38fc8d988650eb61efc09e40779d9e109476085891d8a00ec03b414f9d9e3ae40ac8217029d056675c8ecf029e124428289a4829f204471f407780ee38fa09ec5631d9904ce19c81630d5a268431286e3077249d2098c575137d04a604381a48107020c3ba411586ca20da088ca031619016e0408ace8053304c232804300b600a2082c77310a23f8a07ec251110103ee0e090c681ef3ea433540f1851e06fc14840ed860e3b82010c3af0041037625d80dc819b15d478440cb863648da063c03d020902fe2c0873281531d0c22340a783320452050c04708c501461f88050813706a47a1408f869e1a3a03bc25100ed02160fe85ca80eb08540b240558e362782013d00301fa077406680cb00620e0487c826f05b24032007c00f06720fb40078339004e20dc0d7402d8f9a27a2013c357001f00640138a4d005a023403a8a35206e1fe43e688010f3e1ff43ee83ad001e289c62e80bd0d2602141e080551486051c088851b0a2e3dc432a81a70616291c0ee80af05a22c7c681885b04d60e7414e8a2080ab00b40138075010a0f0400c8a4d011a28d481b8801105a1e141d6800f144e31744b386930b22292439d808f148223d40f78b2501a224f490592410d9202cc2ea840d1f2a10c450f823d0112262432584c51fbe0152042c027149a00b40468075146a0eb40298085011f00640138a4d005a023403a8a35206e20043fb879f075a003c5138c5d12ce112c2588aad148a144c099808f0a3e291c449817f1fc2026c05980cd07e5014e029808c813740dc40087f7112605fc7f08597016605641f9408f8a2600b40468027149a01d451a83ad001e289c62e801913a2409432a8a470a3e290a042c027149a00b40468075146a0eb40078a270b2207bc057837080eb3dbc0078a270b22009c5268a49005a0234863821118ba1cec1d88a31074a290c28f8a471e8228ac0478a4503da1022007c02d011a009c00784910159003e525802d011a009c52685911492238c00c8a431eb628d481b88010fee026c03a8a410962028429a85370e461c9c0f281e9001e117422f843108323f8c523850d087a08b423e84050fd2029c2d1842f010a2842053c019004e293451a90371496291433b87fd111e1ce2050c02d011a290c7ad8027149a28d41d6851f0c9e015204dc02d011a009c5268a431eb628d41d68019206e20343ae851f148d01d62258131146a009c52685911492239400c896711ea03442f7873b078640dc592920b126e0d6c12988010ff216842cf85d3016620b4228919b0eda1dbc3d486b50cea0a6a019ca270cd500b601690c5146900b60168967010e2822016d0e3004e2934102802d1496193c00c859114921cec1d58aeb0ff6221c52185150822291a016c027149a0eac00c874f21fe43f40c48a430a26291c32a81ac804f4e9c016802706be0dcc7d48509011a051c050402d804e00b42c8813f049223d2016c027274e0d5c075802d047a006437080871bee4d8c632402da02e009c9d3836d12ce009c52593a7146a1644524833900323ea404683dd0ff21f343fe87dd075200cc0168a430222194c273830b148a0b444738b4b212a2882019cfa9011a4e9c51a83a912ce1b842c88a49067200641ee87f90742291c3cc8a430a4e01d432e86650fd64e9c7d4808d02621d2451a83c311c6414c1d0870b209a06c45238a31045e05fc7f88f3104d60b4439783371442053c06782ae805b01d4332865d004e4e9c2c8852706da0c347d4808d146a259c525803314920ce400c83dd0ffe21f43fe888f0e9208f43a186ef013607d43488183065200b429c8a21049207a403084b28137259c9d38a350b22292447180190bda2fcc561802d144101d67d4808d274e28d42c885270752009c1b68a49067200641ee87f90fd61d2404d8faf07ca1c143868391148e1acc518817f070207cc13582d100ea0cdc0f38fbe80eb0a1c19782908067009c2c88a4b202e23d428484b11486139c52240279f52289c03a8a31004e02f41c84027811a31744b38075146219840a38111014e01141d48a35206628840678075146202343308147022201141d48a35206628845f28a110cbe19642c88a4911c602f41d08a4702fe0fa41b18a2b004e00cc078814f02b61e6c52240a780ea0edc51840758e8a02f403a80a70a4e2dec38240a7817a01d41f28a47011a289c62e8a43011a006409e88bb18be051c02b8a2b05e61d443cc8a3480eb0234330814702220e8c02287011559014e0a38212805b17c406787410d3e) (ReplayFast.packedGroup 6 0x13600c81d100b2013400181bd050a05c40c081e7008e22e404e806300ce027c624805719a2340c0188388813f02f40ca80130b222b4c21b816f020e17e43088d6e80cf08d40338f55046206dc0094063800610b202cc171037a000c03180590391018e25c9239062e01640c6404d800606f41428171017a0064026809f029a48bc25f84b900c648e401582f9062d05360e482571981027e02c8c4902b20be413a8c6280b3095c66084b924721f5a026c019037a013403b89af0779013600c8003037a0a1405e81a703ce011c04f81cf009a02345668059097e142c568851915ae431c0a640598392270401882190f6221d40a78d0500ae226c670404d837a00640018171030202f46808e3718da15d417c816f1bc213942fc8d6c804b0094026401d803a016203cc02500f107a6012870283cf0094111418f804a063a0efc01d1589076e01288f4839b009417241c7804a0cba072c01d01c9070e0128b30838300940e641bf803a2be20dec025273506de0128b42814f009405341b1803a2ca20d6c025158d06a600e8420834f00941f741a5803a1b020d0c01d17110606012916282ef00944af4171804a46f20b0c025131904a601289a6824f00944cd411f804a27ba075c02513b5036601289fe810f00944e34065804a275a00ec01d004b405c7ad880d144e0094043812900ca19aa012c8d30049030e093800c804b030c107802500ce0602061ca2702c2030c1338ad509da003a061c0c304ce289c5b183551f0a1c9498580d88187123c0618b6302c23fac043826515a605dc00680af176e03ac406851f023e2804263817082c3021c25140d9810e0cc419a8161024a03620a9c3c502a5064e0c480450292005405e8e97095a2044703418b85f2011202fc03101ea017c36541898032319a0c2c3591f91060e28d92d88303021c216417b82aa19ec14d8633063905de05e9294819b1ec443a87b5101e18447b080cd1b590596253800c82bf05bc0224159899e023a065c581019504c62bc8130825f04bc14882792371054e0be81e2829f05bc00741458c9a145209ec3c112fa0112093c13b001d04662f785f11635041e71f83091a0903f600781350119037e07e90ee81af057c63840d58ad23be42eb40b78f5a16e40ed40ad817a17ea047c6b7001902261398b1e81070c9c78f4079831e0a52037c24b016d017e00380b4809b21fc009402d80be020a013c6d5036d003604480bd001a2c3401382b5122617a2013c00d01122d9c0198205005a0ce400c83d7100220b40138b9f009a20e4335836d00322c3401980d7047a089c0f5800f1ae62e3427591f7248216445ce404d804e0034586803301ae3ea40268b3503d601bc0688b8c809b009c01680892565009e013802d067202245b38019006608141eb80d706ca003c59a8155009a3ea41db808d18762d42026c00d161a3a4c5ce803301122d9c05e8ba1009a420c06f885b171a02bc446404d805a035c1b28b35001e0ce40448b67003200cc10283d70ff21fac3fe87e3001a2c345a882d321664b849b88b9b0ece086c03c81271bb5009e016833901122d9c00c8033040a0f5c3fc87eb10021e140068b0d017a035c4a48e07009a2cd40478e931c0a2e7402985690e8618343088fa901be2e845a886bb0ba60b4c15b837d126a009a047c0d7005a0134044836c809b0d940478fa900a50036019808916ce00b419c80bd009a00341da818b015a20a41ca826b14fe43445ce40ad811201347d482b5003202f400683b51c0e035c0478e050ad200b41b28b350d262d9c019820506722e8489188010ffa1f8c06783c3047a0b440078f2902aa42949b8831d1c06078c110867b023245d2047c019107219ac704400d81122d9c0198205005a0ce40268fa91742448c3fc87eb0ffa1f8c3ee82b501ae08f400c8b510d76003416888af1e6243e40078b9b030201e45cf88390cd618dc12a84eb1c6a15d442192a680f32d44016833901ae0d9459a82e705d24d2c00f81250aba01e45cc8435088900360448b67006608140168339009a3ea45d091230ff21fac3fe87e3056a02f406b823d12920064006869306ca003c59a815505a60c746f292e11bc6161c33d85b90ad24232006c04d1f522e8435d808916ce00cc102802d0672448c3fc87cd056a033c4a48019173e20e4335800d04aa001459a82db001e13ac5cc8b4b04360a847a5829d093217cc209404d8066033c026806f805a0ce40448b67003200cc102808d07520f5c400879f078602f406b823d1292003c114814700a602b468283b716a205f40f181a102a6054405880b300d31d643d68a32809b00b419c808916ce00640198205011a0ea41eb8801019e0f0c05e80d7047a25243498365001e08a40a38b351a0a340c0aa81e3011e05f40bd817900de01b43ac876110ca1f1c2c9827121a100ce05e80d70032274c0e18087052e00cc7d4804d0452051c37d802a809b035c4e980331f5200b4043814500d200640448b670672003c7f58b9d103e1fe43e681c3017a08f45cf84eb1732041c114814706da34145a585751e46086c02682a0806700b406b808700660512044d0c5005a035c1b3808d274e02b2016c3ed001e2d9c10183c301ae00642c88b9d0e8600b459a834507be1ff440087f90fc60354044823d123103563e6882d02aa035c2c88b9d047a)) (q (ReplayFast.packedGroup 6 0x12e400c800901562a8c02fc4490025011e0238143028213242658327033202f487f8f57218e1c9c1b9823d052a0ed411980f10032462402f8008808f0c9c05e8561008d017e4b08cb102ba382a023cfa921fa19aa019c591006e02f40048013008e001c0c788ab21c63ea40ed80330116017c75186dd1c79022e2c880dd175d00ce2c880cd052613b40194047806e001c0c780b7008e02847b788ab21c612c424e8fe91dee0964393845d08b20394212851106e5013e184804e8113112464c405f817a1844004404f9c7a1d9431883d9017a00240038cb70026112411e84b9005f0e0c017404b9f52079a017c321011500260258c7100be384c00484251c39002602f8e131c76013c71f8699005e16240448491098238cc31684d9021a13bc0048415109102260278e3f0112059471b4089809631c40278e3f005e0104941907101d9013e02f804f1c25017e02f8e3f009631c40178003226a08f43e48e3280bf00f40258c710956017c6b88003047a38ec2c5821e80bf012c63880e1060637da025c04b196a10dc03580df1c763c543da877b00be004a027c7c5005d012e05b802f9c7600bc04a8c711a0a022478a402f812e341404a8c71005e38ec21b80df014a0c2418282c31c7e381c31f831b01961604337843f0d26124471985711f2a045c70e80a70c3e012c0278d71064207847e1809f01d1029e68283091c7e0c1470382c3063617fc71b8097033e001c65a40a5812a035a04bc0951a0a31c46fb816d001d02561618095084a3414001823d1c763874083803b0b1208e42c090d30a1248da04acd051c2612b4001823d24d102263da880f1c2630745374087847a20ba042c037003237aa03cc2fb1cad01de3a187a680c70044356405d801e01e402e8c1b00f204245b4405d811a021c02e8b6501a201e45b48157003a2afc03882010032000c5e7806318ca02143c0877f00ee1e4c1578c3f15be001c0ce8188810b021c00e8abf00e2006402e8b650402043c06c407784021e043bf8793055e066c56f4063803a06ea02ec087003a2afc0388019062a2db405e80630c0e0094001805c80c7021c03c8b69003a2afc2758b6f11560234556815700e2279c2188095001a06ec03b851f16e22dac7f188530f2602ba00ec01d16de01e40998b68803b1d3c00e854d0aae06c400888591e5a02340078b710c96164421d80a716d6018628f8aac803b01e45b4800f0212021c0308591001e2bec0678115011a2cbc04a800d00ee10ec120801d0a26018a00ec095001a01dc5b8808d026a01e40528aff0c9606a433181e5014e2dac296801d0622465c09e4077817a149c03b40638572147c2e44061a0fa2db403c8b69022a2cbc33f815b078e1d3c0438063081a23bc1398b47010a1f9c0448b6500c217bc920801110562dc421d809681130454597807916d2429c10d80ba810b2d1c3a7808700321e7c29a8513002622ac04681cd036a02140a94063822a2cbc213803706720254006840500c61f9c04490d916c9018e03c8b6921ea42949a5821b05a2018c5a34089810e034403c8b69001e0424046820120fa2db408a8b2f02b60f1c41681e30d9210c40444109a1fe040e274800c811304540be817f168e2dac0a5808881bb13b400640d98b222db205dc1af21e9029606c874f01762404052809501ba040c084878682071e5c10540dd81b202943568007017a0e1400c876481b3029405e8147037a03642028681037d03660a384cd085d029605e823e812b003c4bb80798b2212c40e0813e80ef2dec3624053802202f45dc401180a6036404a807700a602f43a280790e16196432f86611da2075c00880a5076e081c14840a581d200da03cc0bd01b2014c04a86611f521bbc0d285b100f21ada03bc01900ed014e05286611f521c0402940a5812a040c0d983a90a42003c27480a50e621c0432c8fa9036a2da406e84e10ae20d0a081c7011edd029638086ed01d202943a283e6814b1bb43a287010206197c05241039f5206d206cc6610205029678380a5079a09ec0d040cd953e0362013c491004d02e605e8122804b164401240b7864e06f201ac029192d002e01a800a815f07ec8f940a18142069a04fc60726a500e66a880391a05025e35d82ac812b198400640618d4e2abc05d868500c1022e17382e9003647a2031c27309c501660908082809b095c78a904101a900e601c801280470bd46854007800e07140dc8536800f006402681bd050a05c40c080bd000e069c0f3808b0046018c131814d058605c414281bd009a00640d381e70116008c031823d017a016404a8437254d02560d382850f6221d404a81e701161eb43e1827106ea1ec443a842d0c460f0436a840e80b3069c6708cfb1a06312405c8012804708f405e829700b2008c04b8c4919c2340c05b8f14812f10dc01d82190f5a1ec43e18875108202566d88db523b236ca011cdb71a0a389421b803b2469001e00c804d037a05c405e802300b2098c04f82c3052e02bc14281bd009a08f400c89610516061c5fb8dad18d233dc70882190b721eb43e1826f000e025c04a88fd07fe05ac0b380cd0561027e0de8019009a08f40b8864724723cd44e74023809a05c40c08339013e008c0a6c93f1571008e0118262813f00640de804d047a02764b08a8080cf258470940638672008a02cc25d03f1) (ReplayFast.packedGroup 6 0x940358087017a140c6a0806524d23ca424883b301ee07a201dc5950052140c035803b060a4a9c3da87af101e1d7c0c9861301a24a0412e8d83095a09f2028c50312c200a467b83051bf500ae01581210056020c021c0bd00520a52015c0290a06065c00a83eb155649a2014c0290056010c3e792551389010e014802b008601ac0b18087000e0064014802b027e140c02180bd00120aec22480458c3238f2021c043017a41c409084cb1e32240c322864121c60b82015c02b000e0112008c0bf002210fa022c029005601140288019017a140c00487d70026112430b8c9880a302f406583b32296001c1c1404f861207da022c02b000e006405e8503001233040278089002500ae01b80298a0601140208051008e00a4934849125060bba014c0bd00ba0114028805b008e114c0708029000e140c01587d900be0bec6668eb724ce184c42f405f800a1a64728402988e600a2015c02b05f6333475b839d1b1d016e023850300ab258450c40518a06258402281c700ba01ac04382f1008a058c89a8051017a0152028c5031bae1f246ef4045808a001c05e804500ba165402d8503142608643d7875f12c21654281894d0df2184c068928104ba320a022c05d00d6021c022845500a1017600c850300d6016c0209071092249a402e8e150606021c07080b71ad202ac3a58cb080bb140c02d804120e212449348121017a002490c91d706ea36b402e8f19196101762ba850324ce3d7c8a2405b8a0625840228007017a00242818e1100be32c2022c50312c2011202ac503010a0bc47298cbb1ca21a7c309809280a301ec0424045810a0c0467b402f80fe1b8c09081de8057394465d839d1aed009617f80c2804702f4017402180420c1438a40218046011200ec4b90019003e0af8188801b3d6c00e88ab00c62b5c068805d001e00740068161011a00840578ef721b210c420b8aad020a2b3c03b8ad080430174007820300320584010808d120e03447eb88010e8600940158f3d016202cc028806d026a1e9c0bc806880a301740078203003a00640b080d11fae20043c287430202077403387a68057150400e402580ba003c101801d00320084068854100a900860318638801b018c31c806315ae023400e80bd00060584068805d001e080c00c8fd710021e7c067874f001a14d4289851f15a2068c0b48596801b006406881610006017400782031fae1fe43e68f6b04d620043cf800d244a060a00ec161003a009429480210a460344007805d15aa28ec3fd888700c6003456881ab0289009692a801d80c62b5c007805d15aa02340688a3b0ffe21f4163874309da003401280af159617bc06c801d15a213ac02d402589623092010cad5001e018c2768ada803b1fec44387f907861ae4045893a80073d6c0108003003a2aa2010c019004a02340108b15001e438c2768b0c804b008458a8063001e0ea41a78095103e20044168785040613ac0128129164612c458d8461111a113c9208b33241602c40598050804b003c275899f09da2c345878081162100860128053162e01840158095024e0b1c10283ab1fae20043cf90ff001e02340108b1080c30184015c00f024e02541a781910ffa1f8c3c98b0d09d204ec102802500a6000c5548693022a01c45918ae907561954015815502921c640ba8243063d01c60018aa9022a1d3c0938095069e06443ff887d100220b43fe87e30ff22c3409d82c7004a014c3a183c3177e12c420480cd0c96159c05280e90d6600ac48d8aef1636046430e92410d9205ec14d858d1e1900ae1d581d5008a144c87e8146804b049c0318025161a0e6c04a8743058e2bac3fd8887162e00ac1da8af30d7619547bc851321f900ae031802500062aa45868b170caa01c438f8205012a0b1c3a7811507362b9419d83d307821d0c57587fb110e145458887fd0f2602f4088814701f21a8c007815509d205d47958b0f00d6029c0154071828e044402b40258736018c04a8b17024e43fc0468061162214643a1801915d620043cf808d01fa068a001c23d1eb6000c007801901ba025402e8127040a2aa4054807110021e140878aa9024e01c402e8019030a0d6403183c3162e023458583ad096206240128b0f000e055c61f80ef0121037604a805d024e08145548019001e02a403888010f0a043c58584b111562c3c2758b1481b317bc41140d79d9e1b94760405182a20142061c3010089022e34a829a810f035c0f840778a3e040a033c9af21fe21c2032cd410f92355a031c7491f523d6c284883f0aa614f428981e500ce018c00885810e0219b431f8f9900ed018e2848fa9028e154c289883f1eb6018c05e808d0032017400680c3001e0194043805308f601da032c01900ca0d3c3cc408780260e6c2898c4901ea05cc96c90630359019e21780638aa63ea4284814700c60fec21284330032030c25b40638aa63d6c7d48509028e02f4031800304ba08f400c80c300ce004c0438cf708023342031c06306ae035a03bc00d001e023409b801900ba06d4276808b01d62d7c03b40d78a7e0212061c527018503462c88ad2802f164400b40cd8b22141a05dc591038502be2c881b6814f164446140a58b224d7a050c59102ed027e2c8820c812f164408f40958b222c4a045c591175d011e05b8047028e132c04580e1085d022e05e84cb0922))) (q (q (ReplayFast.packedGroup 5 0x48743d7875f0f6221d43d6811304d600a400882630ade02f400182f90016008c62480270c263c2c31a811b18a646241ba82dd061a459c8d8801a801708f40008c3d243a1ebc3af80290022002c009800104c602f48b386fb1e06354407380a1013e13ac04b40138ade1b9405e802b1a8d002e05e8009193203fc009400380060f2411e8001187a48743d888750f6a1dec131821b001e002c0118c631882453401c913d0b6616d4151869d0d2e04e2005c23d000230f490e87af0ebe003c00589f50d261bec0e985931bb2184c72b400b847a000461e921d0f5e1d7c3da800f001600b40b780a0805b003c689802b8c2647e42a28668801732b46788de102de12a40054029817a001c0008c3d243a1ec443a800f009e11a43b280570c260bec64d80930c9e176a013c00f0002315417c8c768047003c0008c58803f003c00088a0803b003c0008189060a0bd4625401b801e000462882f918e9003e0078001004e003c015801d0032006c019401d8046003e00f802b000209a41318ad9017a00b4014801d00b2003a016c03d006d00a611b801f000209a456c8263003b0f8c1f083b10551006e01480070036007200fc01f005200bc1b440238046007200fc02d000209a413180bd00760164007801ba472006c00f802b0642452c05e828f01920e349a9823b01d2012c104400f805604c40198001032e062400780990b8100ee11b802d805600041348263005a00f4003803a807b0784190863f0b020c6c06592390cde1a94074801b1242072a016c02b000209a413183210092048408e9071005a29a406d403b8056000413482630c8e0c8405e812f05220e0c13b82a5245a0b9c2a881251db20f4444a807d09a2097a01bc0bd0b020d9c1b08037246e452c26283768073033c06980b4806f434c0298352805b19c42ac90b104760cac016402f86420072015c001085d009601280298002009e405800c804b09a4000c001016e010a000c0010052005600c812a800300a4281806b005600040209071008e02f424884cb010e49a417f8dfb1d2e0a540a48613005e0342000c0290002005418280250032340a012c001005600a400a8305017a00e411b91530a06034401b825d0ade00640048cd11a024a0480e86de800300a4281800102920c144b08d3e80030144014802500d6021c05e8503007600fc3098001007a472493487af0ebe164c06a8693004d0006028802b017a00a4012806b010e00ec01f85030c260344056812d024a0974021859519aa34ec940886510de21a43ad8ee70f6e21d42b182191a6a0004112813f061a47648a58d3706f2026c52e808e807f00ac021803f0052) (ReplayFast.packedGroup 4 0x8f40008013018e48743d887d50f6a203c00183d30ade02f400780050856188c14b82cb0592184c4a6802314de328a009c00300022b641318013000e0f8402480e3018a02f405c83b1052201bc41e82828027000c0008281047a00a44fa90c70005002600b80b7001e000409587870042007406380152392004c3d792690c261d7c248804d0b261b54349866a8007002405b80030021005617a818a8027003c72683051a2500460078014801308dc001c009047a000c02380190017003c02a4009800608f400c8005801e0272001c00700061efc02480470002098c2b780bd047a003c00282fb001231cc0ec862f006a3244910861302361eb43d887af0522004408988750ebe3c2c645918906ea0b74186916723620fda004c003000a0bec3df8049008e000413180bd00220024005800104c615bc05e80d722ce1bec78180ba80173c543d7875f0f6221d42b78613021647e2002c0bd0006011c00280490002098c008800a800b003c0028001043a07640518c7a802302f414882a50b7a0304031885a801708f405e8003008e002478a87af0ebe1ed43b887ad0eb600c40078005000215bc34c8073013e164c37d861300f100260078009057603fc09f4003800e08f4014800104c602f4148800314b608ac153807506d9000e11e8001187a)) (q (ReplayFast.packedGroup 2 0x16007800116920012001c001000609a2002c00f0fad000e002804700060064003c00f00890016001800f00321f5a001c0bd047a000c0028009017a004414a80fb031d001600180bd00260014023800707a615bc11e800f00023114005921d08561ec431187d5052e0b2c164861306d603cc20d4005800e) (ReplayFast.packedGroup 1 0x94001800d000e003c000824f04a200140238406800f00240078001000a011c10e8257000d0026001800c800b00141278251003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27193 : (runProg 6 (evenMask 217) (s27193,get4 s27193 0) p27193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4904 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6395 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7515 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z179,Z3832,Z179,Z179⟩,⟨Z1065,Z5137,Z1065,Z1065⟩,⟨Z2122,Z6819,Z2122,Z2122⟩,⟨(R u127 Z3045 127),(R Z7660 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z378,Z4202,Z378,Z378⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5458,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2329,(R Z7091 u88 88),Z2329,Z2329⟩,Z3222⟩,⟨⟨(R u15 Z630 15),Z4765,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,Z5740,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R Z7340 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R (R Z4957 u38 38) u76 76) u102 102),Z935,Z935⟩,⟨Z1808,Z6579,Z1808,Z1808⟩,⟨Z2885,(R (R Z7539 u88 88) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z5176,Z1154,Z1154⟩,⟨Z2145,(R Z6894 u104 104),Z2145,Z2145⟩,⟨Z3093,Z7722,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4434 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨(R u112 Z2377 112),Z7116,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3247 63)⟩,⟨⟨Z692,Z4808,Z692,Z692⟩,⟨Z1504,(R (R Z5801 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2658,(R Z7385 u116 116),Z2658,Z2658⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z972 18),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1918 u102 102),Z6718,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),Z7567,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4006,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1199,Z5260,Z1199,Z1199⟩,⟨Z2171,(R Z6975 u104 104),Z2171,Z2171⟩,⟨(R u127 Z3151 127),Z7796,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,Z4548,Z492,Z492⟩,⟨(R u26 Z1398 26),Z5635,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2510 49),Z7135,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z715,Z4846,Z715,Z715⟩,⟨(R Z1549 u90 90),Z5831,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2732 113),Z7443,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5064 u38 38) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2040,(R Z6776 u116 116),Z2040,Z2040⟩,⟨Z3003,(R Z7617 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5431,Z1274,Z1274⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7068 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3199⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,Z5705,Z1425,Z1425⟩,⟨(R u113 Z2537 113),(R Z7304 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3321⟩,⟨⟨(R u15 Z737 15),Z4882,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1644,(R Z6091 u116 116),Z1644,Z1644⟩,⟨(R u86 Z2783 86),(R Z7497 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R Z4914 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1754 100),Z6415,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2855,(R Z7521 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z188 u76 76),Z3849,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1112 86),Z5145,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,Z6855,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4234,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5463,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2342 u111 111),Z7096,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3226⟩,⟨⟨(R u79 Z646 79),Z4771,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5751,Z1482,Z1482⟩,⟨(R u49 Z2597 49),(R Z7355 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z949,(R Z4980 u76 76),Z949,Z949⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6599,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7546 u88 88) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R (R Z5213 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u44 Z2149 44),(R Z6929 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3119 u116 116),(R (R Z7751 u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨(R u112 Z2387 112),Z7120,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u127 Z3252 127)⟩,⟨⟨Z697,Z4827,Z697,Z697⟩,⟨(R u26 Z1512 26),(R (R Z5806 u38 38) u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2670 u36 36),Z7397,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R (R Z5026 u38 38) u76 76) u102 102),Z979,Z979⟩,⟨Z1923,(R Z6734 u88 88),Z1923,Z1923⟩,⟨Z2961,Z7578,Z2961,Z2961⟩⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,⟨(R Z1203 u22 22),Z5267,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2181,(R Z6998 u116 116),Z2181,Z2181⟩,⟨(R u127 Z3162 127),Z7838,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4595 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1402,Z5656,Z1402,Z1402⟩,⟨(R u49 Z2518 49),Z7144,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z719,Z4852,Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5851,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z7451,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5090,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z6796 u88 88),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R Z3013 u90 90),Z7634,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z349,(R Z4114 u76 76),Z349,Z349⟩,⟨(R Z1283 u90 90),Z5437,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2246 44),Z7074,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3203⟩,⟨⟨(R u44 Z569 44),(R Z4744 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5719 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7310 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3327⟩,⟨⟨(R u79 Z744 79),Z4887,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,Z6147,Z1655,Z1655⟩,⟨(R u86 Z2797 86),(R Z7501 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1787 u36 36),Z6495,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2871,(R (R Z7528 u88 88) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5158 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R Z7685 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4334 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1350,(R (R Z5476 u38 38) u102 102),Z1350,Z1350⟩,⟨(R Z2347 u111 111),(R Z7104 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),Z4782,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5791 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2610 49),Z7362,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3690,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z960,(R (R (R Z4993 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨Z1871,(R Z6663 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2926 49),(R (R Z7551 u88 88) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨(R Z1180 u88 88),Z5236,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,(R Z6949 u88 88),Z2153,Z2153⟩,⟨(R (R Z3123 u108 108) u116 116),Z7758,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨Z706,Z4835,Z706,Z706⟩,⟨(R u86 Z1528 86),(R (R Z5815 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2700,(R Z7403 u88 88),Z2700,Z2700⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z983 18),(R Z5031 u76 76),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2002,Z6739,Z2002,Z2002⟩,⟨(R u26 Z2980 26),(R Z7594 u116 116),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z5280 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2185 u108 108),(R Z7054 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z4610 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1407 26),(R (R Z5673 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),(R Z7156 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z723,Z4858,Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6007,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z7472 u104 104),Z2753,Z2753⟩,Z3543⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨(R (R Z1048 u17 17) u22 22),Z5097,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2107,(R Z6804 u88 88),Z2107,Z2107⟩,⟨(R Z3017 u90 90),Z7642,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z359,Z4142,Z359,Z359⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5443,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7082 u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,Z3211⟩,⟨⟨(R u44 Z581 44),Z4753,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1445 u76 76),(R (R Z5724 u38 38) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2546 49),(R Z7318 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨(R u79 Z749 79),Z4892,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6166,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7505 u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4936 u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u100 Z1797 100),(R Z6557 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2881,(R (R Z7532 u88 88) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z212 1),Z3873,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1130,(R (R Z5163 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u44 Z2140 44),(R Z6887 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),Z7696,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4366,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1362,Z5486,Z1362,Z1362⟩,⟨Z2358,Z7108,Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨Z671,Z4802,Z671,Z671⟩,⟨Z1499,(R (R Z5796 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z7374 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,(R Z5006 u76 76),Z967,Z967⟩,⟨(R Z1896 u38 38),(R Z6703 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7563 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3990,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1189,Z5245,Z1189,Z1189⟩,⟨Z2167,Z6959,Z2167,Z2167⟩,⟨(R u63 Z3127 63),Z7768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4536,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,(R (R Z5620 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7130 u104 104),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z711,(R (R Z4840 u38 38) u102 102),Z711,Z711⟩,⟨(R u86 Z1540 86),Z5825,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2707 49),(R Z7410 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z5054 u76 76),Z989,Z989⟩,⟨(R (R Z2024 u104 104) u111 111),Z6746,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2992,Z7604,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1241 26),Z5295,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u44 Z2191 44),(R Z7061 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3189⟩,⟨⟨(R u15 Z530 15),Z4686,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1411,(R (R Z5679 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2531 113),Z7162,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3317⟩,⟨⟨(R u15 Z730 15),(R (R Z4873 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1628,Z6031,Z1628,Z1628⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7492 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u86 Z1057 86),(R (R Z5118 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2113,(R Z6815 u116 116),Z2113,Z2113⟩,⟨(R u63 Z3025 63),Z7651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z372,(R (R Z4155 u38 38) u102 102),Z372,Z372⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5453,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2316,(R Z7086 u88 88),Z2316,Z2316⟩,Z3217⟩,⟨⟨(R u15 Z619 15),(R (R Z4759 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1465,Z5732,Z1465,Z1465⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7329 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3375⟩,⟨⟨Z758,Z4897,Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6363 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7511 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4906 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R Z6399 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7516 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3841,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1075,(R (R Z5139 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2125,(R Z6822 u104 104),Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7665,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z379,Z4210,Z379,Z379⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5459,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2330,(R (R Z7092 u88 88) u116 116),Z2330,Z2330⟩,Z3223⟩,⟨⟨(R u15 Z632 15),Z4766,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1478,Z5741,Z1478,Z1478⟩,⟨(R (R Z2593 u82 82) u116 116),Z7343,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u17 17),(R Z4963 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1817,Z6587,Z1817,Z1817⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7543 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,Z5177,Z1155,Z1155⟩,⟨Z2146,Z6899,Z2146,Z2146⟩,⟨Z3101,(R Z7730 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨(R u112 Z2378 112),Z7117,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3248 127)⟩,⟨⟨Z694,Z4810,Z694,Z694⟩,⟨(R u26 Z1506 26),(R (R Z5802 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2665,(R Z7392 u116 116),Z2665,Z2665⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z973 18),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1919 u102 102),Z6719,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7571 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4008,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1200,Z5262,Z1200,Z1200⟩,⟨Z2172,Z6981,Z2172,Z2172⟩,⟨(R u127 Z3152 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z503,Z4550,Z503,Z503⟩,⟨Z1399,Z5640,Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z7136,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z716,Z4847,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5837,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),Z7445,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5070,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6793 u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3005,(R Z7630 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,Z5432,Z1277,Z1277⟩,⟨(R (R Z2240 u108 108) u111 111),Z7070,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3200⟩,⟨⟨(R u79 Z556 79),(R Z4739 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,Z5706,Z1427,Z1427⟩,⟨(R u113 Z2538 113),(R Z7307 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3324⟩,⟨⟨(R u15 Z741 15),Z4883,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1645,Z6123,Z1645,Z1645⟩,⟨(R u86 Z2788 86),(R (R Z7498 u88 88) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4918 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1763 u102 102),(R Z6439 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2859,(R Z7523 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R u86 Z1122 86),Z5146,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2133,Z6862,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R Z7671 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4242,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1311 26),(R (R Z5473 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2343 u111 111),Z7097,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3227⟩,⟨⟨(R u79 Z647 79),Z4773,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5752,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z7359 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z950,(R (R (R Z4982 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6619 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7548 u88 88) u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5216,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2150 44),Z6936,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),(R Z7752 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4472,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R u112 Z2390 112),(R Z7121 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3253 127)⟩,⟨⟨Z702,(R (R Z4829 u38 38) u102 102),Z702,Z702⟩,⟨(R u26 Z1513 26),(R (R Z5808 u38 38) u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2671 u36 36),(R Z7399 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3726,Z88,Z88⟩,⟨Z980,(R (R (R Z5027 u38 38) u76 76) u102 102),Z980,Z980⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨Z2965,(R Z7581 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z302 15),Z4026,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1204 u22 22),(R (R Z5277 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2182,Z6999,Z2182,Z2182⟩,⟨(R u127 Z3163 127),Z7839,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4596 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1404,Z5660,Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7150,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z720,Z4853,Z720,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5860,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z7453,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3797,Z141,Z141⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨Z2083,(R (R Z6799 u88 88) u104 104),Z2083,Z2083⟩,⟨(R Z3014 u90 90),Z7635,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z353,(R Z4118 u76 76),Z353,Z353⟩,⟨(R Z1285 u90 90),Z5438,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2252 44),(R Z7075 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3208⟩,⟨⟨Z576,(R Z4748 u76 76),Z576,Z576⟩,⟨(R Z1442 u90 90),(R (R Z5720 u38 38) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2543 49),(R (R Z7313 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3345⟩,⟨⟨(R u79 Z745 79),Z4888,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z6155,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2800 u102 102),(R Z7502 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),Z6539,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2872,(R Z7529 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5159 u38 38) u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2137 44),(R Z6881 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3071,(R Z7686 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4336 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1355,(R (R Z5478 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2348,Z7105,Z2348,Z2348⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z658 79),Z4783,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5793 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z7363 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z4999 u76 76),Z961,Z961⟩,⟨(R Z1892 u38 38),Z6667,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),(R Z7555 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,Z3943,Z258,Z258⟩,⟨Z1181,(R (R Z5238 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2154,(R (R Z6952 u88 88) u104 104),Z2154,Z2154⟩,⟨Z3124,Z7765,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4518 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7127,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨Z707,Z4836,Z707,Z707⟩,⟨Z1530,(R (R Z5816 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2701 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z984 18),(R Z5035 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2003,Z6740,Z2003,Z2003⟩,⟨(R u26 Z2981 26),Z7595,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z314 15),Z4042,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1236 26),(R (R Z5282 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2186 u108 108),Z7057,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3175⟩,⟨⟨(R u15 Z517 15),(R (R Z4614 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1408 26),(R (R Z5675 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2528 113),(R Z7157 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z4869 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,(R Z6019 u116 116),Z1606,Z1606⟩,⟨Z2755,(R Z7489 u88 88),Z2755,Z2755⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3811,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),Z5099,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R Z6805 u88 88),Z2108,Z2108⟩,⟨Z3018,(R Z7645 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z365,Z4146,Z365,Z365⟩,⟨(R u26 Z1292 26),(R (R Z5445 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7083 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3212⟩,⟨⟨(R u44 Z585 44),Z4755,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5726,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),(R Z7319 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R u79 Z751 79),Z4893,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6339 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7508 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z4953 u76 76),Z917,Z917⟩,⟨(R u100 Z1798 100),(R Z6559 u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2882,(R (R Z7536 u88 88) u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1136,(R (R Z5164 u38 38) u102 102),Z1136,Z1136⟩,⟨Z2141,Z6888,Z2141,Z2141⟩,⟨(R u44 Z3087 44),(R (R Z7715 u104 104) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4367,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,Z5487,Z1363,Z1363⟩,⟨Z2367,(R Z7111 u104 104),Z2367,Z2367⟩,(R u63 Z3238 63)⟩,⟨⟨Z676,(R (R Z4804 u38 38) u102 102),Z676,Z676⟩,⟨Z1500,(R (R Z5797 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2636 113),Z7375,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3697,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z969,(R Z5009 u76 76),Z969,Z969⟩,⟨Z1911,(R Z6707 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3992,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,(R (R Z5249 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2168,Z6961,Z2168,Z2168⟩,⟨(R u63 Z3128 63),(R Z7769 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4542,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1395 26),(R (R Z5622 u38 38) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7131,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,(R u63 Z3266 63)⟩,⟨⟨Z712,Z4842,Z712,Z712⟩,⟨(R u86 Z1541 86),Z5826,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2719 49),Z7412,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z5055 u76 76),Z995,Z995⟩,⟨(R (R Z2025 u104 104) u111 111),Z6747,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2994,Z7611,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z334 79),(R Z4050 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1242 26),Z5297,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2192 44),(R Z7065 u116 116),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3194⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5690,Z1412,Z1412⟩,⟨(R u113 Z2533 113),(R Z7170 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3318⟩,⟨⟨(R u15 Z731 15),(R (R Z4874 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,Z6063,Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7493 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3564⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨(R u86 Z1058 86),Z5127,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2115,Z6816,Z2115,Z2115⟩,⟨(R u63 Z3031 63),Z7652,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z374,Z4182,Z374,Z374⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5455 u38 38) u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2318,(R Z7087 u88 88),Z2318,Z2318⟩,Z3218⟩,⟨⟨(R u15 Z620 15),Z4761,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1468,Z5735,Z1468,Z1468⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7331,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3378⟩,⟨⟨(R u15 Z759 15),Z4901,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6373 u88 88) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7512 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4910 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1752 100),Z6403,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u127 Z2850 127),(R (R Z7519 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3843,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1110 86),Z5141,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2128,(R Z6826 u116 116),Z2128,Z2128⟩,⟨(R u127 Z3050 127),Z7666,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z380,(R (R Z4218 u38 38) u102 102),Z380,Z380⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5461,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2331,(R Z7093 u88 88),Z2331,Z2331⟩,Z3224⟩,⟨⟨(R u15 Z634 15),Z4767,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z5744,Z1479,Z1479⟩,⟨(R u49 Z2595 49),(R Z7350 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u17 17),(R Z4964 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u100 Z1848 100),(R Z6591 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7544 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5191,Z1167,Z1167⟩,⟨(R u44 Z2147 44),Z6900,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3110,(R Z7731 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),Z4458,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5500,Z1371,Z1371⟩,⟨Z2380,Z7118,Z2380,Z2380⟩,(R u127 Z3249 127)⟩,⟨⟨Z695,Z4811,Z695,Z695⟩,⟨(R u26 Z1507 26),(R (R Z5804 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2668 u36 36),(R Z7395 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z974 18),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1920 u102 102),Z6721,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7575 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4014 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1201,Z5265,Z1201,Z1201⟩,⟨Z2179,Z6993,Z2179,Z2179⟩,⟨(R u127 Z3153 127),(R Z7832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4590 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1400,Z5650,Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z7137,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z717,Z4848,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5840,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7446 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5072,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6794 u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3008,(R Z7631 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5434 u38 38) u102 102),Z1280,Z1280⟩,⟨(R Z2241 u111 111),Z7071,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3201⟩,⟨⟨(R u79 Z557 79),(R Z4740 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R (R Z5717 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2540 113),(R Z7308 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3325⟩,⟨⟨(R u79 Z742 79),Z4884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z6131,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2792 86),(R Z7499 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3637,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z792 79),(R Z4922 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z6446,Z1765,Z1765⟩,⟨Z2860,(R (R Z7524 u88 88) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5147,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2134,(R (R Z6866 u104 104) u116 116),Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R Z7672 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4250,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5474 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2344 u111 111),Z7098,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3228⟩,⟨⟨(R u79 Z648 79),(R (R Z4775 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R (R Z5789 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2608 49),Z7360,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z951,(R Z4988 u76 76),Z951,Z951⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6623,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2920 49),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨(R Z1177 u88 88),Z5219,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2151 44),(R Z6946 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7755,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4478 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5589 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2399 u102 102),Z7122,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3254 127)⟩,⟨⟨Z703,Z4831,Z703,Z703⟩,⟨Z1516,(R (R Z5809 u38 38) u102 102),Z1516,Z1516⟩,⟨(R Z2672 u36 36),(R Z7401 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3727,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z981 18),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1978,Z6737,Z1978,Z1978⟩,⟨Z2977,Z7586,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z305 15),Z4030,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1205 u22 22),(R (R Z5278 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2183 u108 108),Z7000,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3164 127),Z7842,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4598 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1405 26),Z5661,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2525 113),Z7151,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z721,Z4856,Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5872,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z7461 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨Z146,Z3799,Z146,Z146⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5093 u38 38) u102 102),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2104,(R Z6802 u88 88),Z2104,Z2104⟩,⟨(R Z3015 u90 90),(R Z7636 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z356,Z4122,Z356,Z356⟩,⟨(R Z1286 u90 90),Z5440,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2258 44),Z7080,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3209⟩,⟨⟨Z579,(R Z4749 u76 76),Z579,Z579⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5722 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),(R Z7316 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3351⟩,⟨⟨(R u79 Z747 79),Z4889,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1657 u88 88),(R Z6159 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,(R Z7503 u88 88),Z2806,Z2806⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4932 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),Z6547,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2875,(R Z7530 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5160 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2138 44),(R Z6882 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3073,Z7687,Z3073,Z3073⟩⟩,⟨⟨Z406,Z4360,Z406,Z406⟩,⟨Z1356,(R (R Z5479 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2354,Z7106,Z2354,Z2354⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z660 79),Z4800,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R (R Z5794 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2633 113),Z7368,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,(R (R (R Z5003 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨(R Z1893 u38 38),(R Z6691 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7556 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3974 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1187,Z5239,Z1187,Z1187⟩,⟨Z2156,(R Z6957 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3125 63),(R Z7766 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4520 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R (R Z5618 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z7128,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,(R u127 Z3261 127)⟩,⟨⟨Z708,Z4837,Z708,Z708⟩,⟨(R u86 Z1534 86),Z5817,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2705 49),(R (R Z7408 u88 88) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3495⟩⟩,⟨⟨⟨Z113,Z3739,Z113,Z113⟩,⟨(R u18 Z985 18),(R Z5039 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2015,Z6742,Z2015,Z2015⟩,⟨(R u26 Z2984 26),Z7596,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1238 26),(R (R Z5283 u38 38) u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2188 u108 108),Z7058,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3177⟩,⟨⟨(R u15 Z518 15),(R (R Z4618 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1409 26),(R (R Z5677 u38 38) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),Z7159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z4870 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1624,Z6023,Z1624,Z1624⟩,⟨Z2764,(R Z7490 u88 88),Z2764,Z2764⟩,Z3547⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3813,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1052 86),Z5100,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2110,Z6809,Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z7646,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z366,Z4147,Z366,Z366⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5447,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2295,(R Z7084 u88 88),Z2295,Z2295⟩,Z3214⟩,⟨⟨Z586,Z4756,Z586,Z586⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7321,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3372⟩,⟨⟨(R u79 Z754 79),Z4895,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7509 u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z4954 u76 76),Z922,Z922⟩,⟨(R u100 Z1799 100),Z6563,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2883,(R Z7537 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1150,Z5172,Z1150,Z1150⟩,⟨Z2142,Z6889,Z2142,Z2142⟩,⟨(R u44 Z3088 44),(R Z7716 u104 104),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5491,Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u48 48),Z7112,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u63 Z3239 63)⟩,⟨⟨Z677,Z4806,Z677,Z677⟩,⟨(R u26 Z1501 26),(R (R Z5799 u38 38) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2645 u116 116),(R (R Z7380 u104 104) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3455⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3699,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z970,(R Z5010 u76 76),Z970,Z970⟩,⟨Z1912,Z6713,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3998,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1191,Z5255,Z1191,Z1191⟩,⟨Z2169,Z6969,Z2169,Z2169⟩,⟨(R u63 Z3136 63),Z7774,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4543,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1396 26),(R (R Z5623 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z7133,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z713,Z4843,Z713,Z713⟩,⟨Z1542,Z5827,Z1542,Z1542⟩,⟨(R u113 Z2727 113),Z7423,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6765 u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2997,(R Z7614 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),(R Z4070 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1261 u17 17),Z5300,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7066,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3195⟩,⟨⟨(R u79 Z550 79),(R Z4734 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,Z5699,Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R Z7171 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3319⟩,⟨⟨(R u15 Z732 15),(R (R Z4875 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,Z6067,Z1630,Z1630⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7494 u88 88) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3829,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1063,(R (R Z5129 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2116,Z6817,Z2116,Z2116⟩,⟨(R u63 Z3036 63),Z7658,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z376,Z4186,Z376,Z376⟩,⟨(R u26 Z1298 26),Z5456,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2319,(R (R Z7088 u88 88) u104 104),Z2319,Z2319⟩,Z3220⟩,⟨⟨(R u15 Z621 15),Z4762,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,Z5736,Z1469,Z1469⟩,⟨(R u113 Z2572 113),Z7332,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3380⟩,⟨⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6375 u88 88) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7513 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1753 100),Z6407,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u127 Z2852 127),(R Z7520 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3847,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1111 86),Z5142,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2130,(R Z6836 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R Z7669 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R (R Z4219 u38 38) u102 102),Z390,Z390⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5462,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2340,(R Z7094 u88 88),Z2340,Z2340⟩,Z3225⟩,⟨⟨(R u79 Z645 79),Z4769,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z5750,Z1480,Z1480⟩,⟨(R u49 Z2596 49),Z7352,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R Z4965 u76 76),Z948,Z948⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6595,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7545 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z5211,Z1168,Z1168⟩,⟨(R u44 Z2148 44),Z6922,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7745 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4466,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u112 Z2386 112),Z7119,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u127 Z3250 127)⟩,⟨⟨Z696,Z4812,Z696,Z696⟩,⟨Z1510,(R (R Z5805 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2669,(R Z7396 u116 116),Z2669,Z2669⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,(R (R (R Z5024 u38 38) u76 76) u102 102),Z977,Z977⟩,⟨(R Z1922 u102 102),Z6730,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),Z7577,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4018,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1202,Z5266,Z1202,Z1202⟩,⟨Z2180,(R Z6994 u104 104),Z2180,Z2180⟩,⟨(R u127 Z3154 127),(R Z7837 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4594 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1401,(R (R Z5654 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z7143,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z718,(R (R Z4850 u38 38) u102 102),Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5850,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7450 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5089,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6795 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3012,Z7632,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2245 44),Z7072,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3202⟩,⟨⟨Z567,(R (R (R Z4742 u38 38) u76 76) u102 102),Z567,Z567⟩,⟨Z1438,(R (R Z5718 u38 38) u102 102),Z1438,Z1438⟩,⟨Z2541,(R Z7309 u88 88),Z2541,Z2541⟩,Z3326⟩,⟨⟨(R u79 Z743 79),Z4886,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z6135,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u86 Z2794 86),(R Z7500 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4926 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1786 u36 36),Z6451,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2865,(R Z7527 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5157 u38 38) u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2135,(R Z6867 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z7677,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4328,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1349,(R (R Z5475 u38 38) u102 102),Z1349,Z1349⟩,⟨(R Z2345 u111 111),(R Z7100 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3229⟩,⟨⟨(R u79 Z656 79),Z4781,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5790 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2609 49),Z7361,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z4989 u76 76),Z952,Z952⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6659,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R (R Z7550 u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1179 u88 88),Z5220,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2152 44),(R Z6947 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7757,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨Z1388,(R (R Z5599 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7125 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3256 127)⟩,⟨⟨Z704,Z4833,Z704,Z704⟩,⟨(R u26 Z1519 26),(R (R Z5814 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2673 u36 36),(R Z7402 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z982 18),(R Z5030 u76 76),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2001,Z6738,Z2001,Z2001⟩,⟨(R u26 Z2978 26),Z7587,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4038,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1208 u22 22),(R (R Z5279 u38 38) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2184 u108 108),Z7036,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7852 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R (R Z4602 u38 38) u102 102),Z512,Z512⟩,⟨(R u26 Z1406 26),Z5662,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z722,Z4857,Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5973 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,Z7466,Z2750,Z2750⟩,Z3540⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,⟨(R (R Z1046 u17 17) u22 22),Z5095,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2105,(R (R Z6803 u88 88) u116 116),Z2105,Z2105⟩,⟨(R Z3016 u90 90),(R Z7640 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z357,Z4138,Z357,Z357⟩,⟨Z1287,Z5442,Z1287,Z1287⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z7081,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3210⟩,⟨⟨(R u44 Z580 44),(R Z4750 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5723 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7317 u88 88) u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3352⟩,⟨⟨(R u79 Z748 79),Z4891,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7504 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4934 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),Z6555,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2878,(R Z7531 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z211 1),Z3868,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R (R Z5162 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2139 44),Z6883,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3079 44),Z7695,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,(R (R Z5480 u38 38) u102 102),Z1361,Z1361⟩,⟨Z2355,Z7107,Z2355,Z2355⟩,(R u63 Z3235 63)⟩,⟨⟨Z669,Z4801,Z669,Z669⟩,⟨Z1497,(R (R Z5795 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R Z7370 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3694,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z966,(R Z5005 u76 76),Z966,Z966⟩,⟨(R Z1894 u38 38),Z6695,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2935,(R Z7562 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3982,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1188,Z5244,Z1188,Z1188⟩,⟨Z2161,(R Z6958 u88 88),Z2161,Z2161⟩,⟨(R u63 Z3126 63),(R Z7767 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z472,Z4534,Z472,Z472⟩,⟨Z1393,(R (R Z5619 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z7129,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z709,Z4838,Z709,Z709⟩,⟨(R u86 Z1535 86),Z5818,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2706 49),(R Z7409 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z986 18),(R Z5044 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2016,(R Z6745 u116 116),Z2016,Z2016⟩,⟨Z2986,Z7603,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1239 26),(R (R Z5284 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2189,Z7060,Z2189,Z2189⟩,Z3183⟩,⟨⟨(R u15 Z519 15),Z4630,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1410 26),(R (R Z5678 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),Z7161,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z4871 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1627,Z6027,Z1627,Z1627⟩,⟨(R Z2775 u22 22),(R Z7491 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3553⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3817,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u86 Z1053 86),Z5101,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2112,Z6812,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z7649 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z369,(R (R Z4154 u38 38) u102 102),Z369,Z369⟩,⟨(R u26 Z1294 26),Z5449,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,(R Z7085 u88 88),Z2300,Z2300⟩,Z3216⟩,⟨⟨Z618,Z4757,Z618,Z618⟩,⟨Z1464,Z5730,Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z7322,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3373⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4896,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6361 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7510 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z4955 u76 76),Z934,Z934⟩,⟨(R u100 Z1800 100),Z6567,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2884,(R Z7538 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,Z5175,Z1153,Z1153⟩,⟨Z2144,Z6891,Z2144,Z2144⟩,⟨(R u44 Z3091 44),(R Z7717 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4426,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5493,Z1366,Z1366⟩,⟨(R u112 Z2375 112),(R Z7115 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u63 Z3242 63)⟩,⟨⟨Z689,Z4807,Z689,Z689⟩,⟨Z1503,(R (R Z5800 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2652,(R Z7381 u104 104),Z2652,Z2652⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z971 18),(R Z5011 u76 76),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1913,(R Z6717 u88 88),Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R Z7566 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4002,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1192,(R (R Z5259 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2170,Z6970,Z2170,Z2170⟩,⟨(R u63 Z3140 63),(R Z7780 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z481,Z4544,Z481,Z481⟩,⟨(R u26 Z1397 26),(R (R Z5624 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2509 49),(R Z7134 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z714,Z4844,Z714,Z714⟩,⟨(R u86 Z1546 86),Z5830,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2731 113),Z7426,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5062,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6767,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3002,(R (R Z7615 u104 104) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R Z4074 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,Z5310,Z1273,Z1273⟩,⟨(R (R Z2237 u108 108) u111 111),Z7067,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3197⟩,⟨⟨(R u79 Z551 79),(R Z4736 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,Z5700,Z1414,Z1414⟩,⟨(R u113 Z2536 113),Z7172,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3320⟩,⟨⟨(R u15 Z734 15),Z4881,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,Z6079,Z1631,Z1631⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7495 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3830,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1064,Z5135,Z1064,Z1064⟩,⟨Z2121,Z6818,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,Z4194,Z377,Z377⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5457,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2326,(R Z7089 u88 88),Z2326,Z2326⟩,Z3221⟩,⟨⟨(R u15 Z622 15),Z4763,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z7333,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3392⟩,⟨⟨(R u15 Z761 15),Z4903,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6391 u88 88) u116 116),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z7514 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27193 ok27193)
