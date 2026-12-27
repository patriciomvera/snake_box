import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1044912086343385100) (lf 90117)) (node (lf 10773348921001831055364) (lf 113262784675918) (lf 8560118005998136262698) (lf 10773348921001831055364)) (node (lf 8634058124478226456770) (lf 1135019268364009548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355080093924) (lf 1004410480183771174) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033271307) (lf 3359103) (lf 76973599457292) (lf 5033271307)) (node (lf 1581201) (lf 963869285968166928) (lf 8560280143281303289912) (lf 1581201)) (node (lf 7583932433) (lf 1116998268757999680) (lf 7583932433) (lf 7583932433)) (node (lf 13724936101522781798484) (lf 972885278027612228) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720655664502898824) (lf 1080953531236483100) (lf 1044946171204288532) (lf 720655664502898824)) (node (lf 1531963) (lf 98966516170780) (lf 972886378411655238) (lf 1531963)) (node (lf 8120967257) (lf 630578720997998600) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658288700) (lf 127550597431391) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 138550546030716) (lf 990907372917112868) (lf 51129237020685)) (node (lf 581699) (lf 918836583665713192) (lf 581699) (lf 581699)) (node (lf 942181) (lf 105012756578316) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 765686711228645384) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3342675) (lf 6936723446222775697420) (lf 1204359)) (node (lf 31338833174565) (lf 117660831187030) (lf 828760195756130354) (lf 31338833174565)) (node (lf 6241755205) (lf 1117024661063794800) (lf 6241755205) (lf 6241755205)) (node (lf 68727060930667) (lf 1004410480452206634) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143965709) (lf 136350381572163) (lf 945847186716147732) (lf 42333143965709)) (node (lf 133603213631667) (lf 864770299735310352) (lf 8117477222917199183932) (lf 133603213631667)) (node (lf 133605092909203) (lf 9298140910026889052236) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 972886377539240006) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243039678052057092) (lf 112161125400616) (lf 801731996492808228) (lf 1243039678052057092)) (node (lf 9224227824150619963546) (lf 864776896805077020) (lf 972892976018292818) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1004410478170505224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 630578721870413832) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939724) (lf 1116992774085738550) (lf 8117333095634495160358) (lf 8117414157133615939724)) (node (lf 125357547602052) (lf 1080976068271767592) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892515) (lf 111063492804628) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 7748479262460251439112) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 828739304498331660) (lf 4630618117)) (node (lf 10994736881380318601250) (lf 1135039058432458864) (lf 7305757431078695960632) (lf 10994736881380318601250)) (node (lf 112713499443340) (lf 1135007169977778230) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194343) (lf 105015306780722) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 918841536031588368) (lf 846777889042399252) (lf 112710479126669)) (node (lf 30239992635415) (lf 9298086833846011674640) (lf 7748524331441874059332) (lf 30239992635415)) (node (lf 64327672078421) (lf 9150666037728258162766) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775456441) (lf 1044957722653294666) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376969) (lf 819750800632234030) (lf 93465736462372) (lf 12416376969)) (node (lf 12953559221) (lf 1116978477548601372) (lf 12953559221) (lf 12953559221)) (node (lf 53332555767885) (lf 1044957718224109576) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 74774575480840) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 1135009371618508858) (lf 8560118003799113007142) (lf 1269911)) (node (lf 581701) (lf 131948912312360) (lf 581701) (lf 581701)) (node (lf 7852564517) (lf 105014769303588) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 8117459179931387346952) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 8117459182130410602508) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 837748699420753936) (lf 7969885253729721565240) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 1080966172667281466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 1004411581171810364) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 783715955829489692) (lf 1044938474622779412) (lf 13892722831)) (node (lf 35737953558569) (lf 819740897712603164) (lf 8117540277710028996676) (lf 35737953558569)) (node (lf 119311441649815) (lf 1135024762163822678) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 990910671653404760) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 107214598996022) (lf 945859281344233508) (lf 6107389979)) (node (lf 1564859) (lf 112162266251304) (lf 1564859) (lf 1564859)) (node (lf 121510666272924) (lf 860288693293219852) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162371) (lf 6936723444023752441864) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 112161125466188) (lf 909818391442309158) (lf 1319069)) (node (lf 729097) (lf 918834391621926966) (lf 729097) (lf 729097)) (node (lf 16577781959) (lf 118753631862820) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 990866692060708872) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3244363) (lf 765688905285795852) (lf 90119)) (node (lf 56628003282983) (lf 1135020368882270286) (lf 7969876238833885413418) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 1080977172347093070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976939) (lf 1004418176765280294) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3473791) (lf 103358119837716) (lf 10403029131)) (node (lf 131954281660560) (lf 1135006071808557072) (lf 1044936276405190712) (lf 131954281660560)) (node (lf 7584096273) (lf 9298276011418640646208) (lf 7584096273) (lf 7584096273)) (node (lf 8121147447) (lf 1044942878508122180) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 1044950569250865172) (lf 5570207763)) (node (lf 67623924883483) (lf 7600878299267658596380) (lf 1044943972449714246) (lf 67623924883483)) (node (lf 51133398278219) (lf 122604673466376) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946140) (lf 127558315049064) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280084) (lf 864791194952532022) (lf 1044953867785797668) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 1116994970222805032) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 76973599350796) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 7231952413996934955016) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3391835) (lf 747674511742386188) (lf 1335435)) (node (lf 57728185999399) (lf 119859854442586) (lf 846774594265645106) (lf 57728185999399)) (node (lf 6241755149) (lf 8855301946572114755638) (lf 6241755149) (lf 6241755149)) (node (lf 13429734148749317144652) (lf 1004423674591936554) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461066) (lf 89619861667856) (lf 91266713174036) (lf 9887797112474236461066)) (node (lf 8929061900174174208146) (lf 7600977371862391160848) (lf 7969939299124273365052) (lf 8929061900174174208146)) (node (lf 1089990970752647314) (lf 9150666036628746534988) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 1044943978019749958) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175943) (lf 117660831105064) (lf 891803990382395428) (lf 3691175943)) (node (lf 68723839311931) (lf 7600977378459460927516) (lf 1044950570056351826) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 909832137216704520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 765686706262409224) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 918841538850160698) (lf 6789203551122010554406) (lf 270351)) (node (lf 6912925767) (lf 113256140750888) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 118760074313748) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 846751503984590856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 7748479264659274694668) (lf 9463472261)) (node (lf 12550758539) (lf 810733704497561616) (lf 8117414170323392626744) (lf 12550758539)) (node (lf 1695823) (lf 864793388674187322) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1004410481391730744) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472325) (lf 981874338628845584) (lf 945857082320945172) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 1134986279256752144) (lf 891820485607211076) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 119853210615892) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315186392) (lf 111058459811914) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563942537) (lf 927848737299611694) (lf 846777889042399268) (lf 14563942537)) (node (lf 16980123837) (lf 9298140883638609985564) (lf 16980123837) (lf 16980123837)) (node (lf 53332555702301) (lf 74774575833096) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 846751500763168776) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 927848738507571264) (lf 7453331373773036159014) (lf 1237135)) (node (lf 860231) (lf 1135039055815114792) (lf 860231) (lf 860231)) (node (lf 1892455) (lf 107764957872164) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 7748542312855034740744) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 909804097791148044) (lf 13356032135)) (node (lf 11745452175) (lf 79170474672144) (lf 891813889074315320) (lf 11745452175)) (node (lf 5302231057) (lf 918839882737614912) (lf 5302231057) (lf 5302231057)) (node (lf 16577880243) (lf 1044940129527726140) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 909834881834975252) (lf 7600842263877932630150)) (node (lf 1405158271937331240) (lf 85767544438812) (lf 8560280149878373056580) (lf 1405158271937331240)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 118754504335448) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 112162266964044) (lf 103361341259812) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 119858847760424) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138553297830044) (lf 891817738975625228) (lf 138553297830044) (lf 138553297830044)) (node (lf 3252619) (lf 7969741112153366380552) (lf 3252619) (lf 3252619))) (node (node (lf 1581217) (lf 981896882039767116) (lf 972868786762481702) (lf 1581217)) (node (lf 50033081294923) (lf 864793395116638266) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 127556167467044) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 74774576201736) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 945832893064970252) (lf 548883)) (node (lf 56628003266567) (lf 10939531348) (lf 945849387484594218) (lf 56628003266567)) (node (lf 7315497035) (lf 131953475846228) (lf 7315497035) (lf 7315497035)) (node (lf 7449960491) (lf 1044926379995160614) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 89620667195420) (lf 118753161674772) (lf 13624270987)) (node (lf 11289668611578869858322) (lf 9150404794865009737744) (lf 7748515319844572790844) (lf 11289668611578869858322)) (node (lf 63228026216531) (lf 112156629172300) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 107759388057668) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 13087703080) (lf 118754504278036) (lf 14161207443)) (node (lf 103916399648923) (lf 9297978754052024352796) (lf 972888577434910794) (lf 103916399648923)) (node (lf 138003542139091) (lf 860278797419986952) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468700348) (lf 630578717038575624) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719730843) (lf 927848737836482614) (lf 127550597431332) (lf 121508719730843)) (node (lf 5704884293) (lf 105558753935400) (lf 5704884293) (lf 5704884293)) (node (lf 1892581) (lf 105014769303572) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7969822176946659196936) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3293533) (lf 801717707270930444) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 131952334995552) (lf 891810590539431986) (lf 57727112224777)) (node (lf 59928551661581) (lf 927841585239539766) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 1004410480989077554) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 98966986424336) (lf 909820588183601172) (lf 9731940491)) (node (lf 103366442524850) (lf 8855355968876922372112) (lf 8117540273311982485564) (lf 103366442524850)) (node (lf 48933972369429) (lf 1080977167783460942) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 122608834936902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237127) (lf 131952334995496) (lf 91266713174052) (lf 1237127)) (node (lf 1423205656064114716) (lf 8855355975473992138780) (lf 1044953868591235160) (lf 1423205656064114716)) (node (lf 68725987057755) (lf 945830694914506760) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 882780298318872584) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 107214866645050) (lf 8117369124431514189862) (lf 188431)) (node (lf 127008023109831) (lf 6443139112) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 127556167467028) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 7748515291257270468616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 7305793435686459179020) (lf 2617319431)) (node (lf 1400973) (lf 7526974222785304559632) (lf 7305793459875714990136) (lf 1400973)) (node (lf 131405532717255) (lf 918836585008037946) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 972882535221231672) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 101162317971476) (lf 3154255887)) (node (lf 135802102669479) (lf 8855419019271705673744) (lf 8117477227315245695044) (lf 135802102669479)) (node (lf 64327135043605) (lf 136347495694420) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302006923448) (lf 1004423677276291154) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118757994446984) (lf 981891932828155950) (lf 972878680487821348) (lf 118757994446984)) (node (lf 16980091037) (lf 9150666010240467468316) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556701) (lf 105012755857420) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 945830694041714696) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 105564055797824) (lf 846767996659007526) (lf 1826959)) (node (lf 7047012361) (lf 1135006073821823022) (lf 7047012361) (lf 7047012361)) (node (lf 6912794663) (lf 108858027065380) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 8560235080896750436360) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3539321) (lf 945832895347048460) (lf 22541129293829)) (node (lf 96218744414351) (lf 1134986279256391696) (lf 909828287583830072) (lf 96218744414351)) (node (lf 7584096335) (lf 9298077853035035983936) (lf 7584096335) (lf 7584096335)) (node (lf 1126035163082014898) (lf 891820484734795844) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 2214731789) (lf 927848736091652124) (lf 1044942872669356052) (lf 2214731789)) (node (lf 12416639157) (lf 1116978477548240924) (lf 1044942873474957380) (lf 12416639157)) (node (lf 1777753) (lf 105012488036360) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 1044956072647655516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 12080930900) (lf 972885277557686308) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 837769590141796392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778327) (lf 945832893937762316) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 747672312719130632) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 1080976073842098252) (lf 1044926380263669798) (lf 352291)) (node (lf 99739700883462732043010058) (lf 918839889180065856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161833) (lf 14966161444) (lf 7584161833) (lf 7584161833)) (node (lf 3522881) (lf 828739301008375820) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 76973061996556) (lf 1204357)) (node (lf 1035927981531652258) (lf 138549404860500) (lf 93466273873962) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 1135026964945403994) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 91267250511910) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 112161125400643) (lf 7784923156) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 9297996761853464100880) (lf 882808888305942588) (lf 133602945179827)) (node (lf 102158438020455122562727954) (lf 963882476886474828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 122608700784708) (lf 16577880279) (lf 16577880279))) (node (node (lf 945853788618670227) (lf 107214866432040) (lf 127550597431316) (lf 945853788618670227)) (node (lf 138001260109979) (lf 8855274910680699322396) (lf 1044946171472969802) (lf 138001260109979)) (node (lf 138003542139035) (lf 860288693024784392) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 7231754255613330292744) (lf 974959) (lf 974959))) (node (node (lf 121508719730829) (lf 100066497658934) (lf 6936741474914936373286) (lf 121508719730829)) (node (lf 125907840311429) (lf 1116998268757737512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 107764957872148) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 828737106011947016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 7748461250260765179916) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 138549404860512) (lf 990889782341763122) (lf 10920940896786378424328)) (node (lf 121509793849485) (lf 963870382258569270) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 1004423675128807474) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321394720901) (lf 878304191582781456) (lf 93466273333268) (lf 86321394720901)) (node (lf 12617973941) (lf 8043708236831480463376) (lf 990895279899902012) (lf 12617973941)) (node (lf 64327135158341) (lf 981897974907617358) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643491687329514818043960) (lf 972888576562495562) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 138546787147816) (lf 909820588183601188) (lf 14429642899)) (node (lf 139100906021045) (lf 927827291588378652) (lf 120954064568412) (lf 139100906021045)) (node (lf 51133398294557) (lf 990866691188293640) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 972852292208459784) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 107214866743354) (lf 7231952430489609371686) (lf 1319063)) (node (lf 963883583311200390) (lf 117654187327528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 7248535572) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 882780301003620360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8560172032700990390284) (lf 9597689991)) (node (lf 1433647) (lf 8855139796094808195088) (lf 8117450199120411656248) (lf 1433647)) (node (lf 1071978770998051014) (lf 927843784262795322) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 101162318291000) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 909830483788398612) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1134986279256850448) (lf 7969939303522319876164) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 981902372954128470) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 115461539594322) (lf 8389615675) (lf 8389615675))) (node (node (lf 118759605141640) (lf 1080971124630487086) (lf 101162854842404) (lf 118759605141640)) (node (lf 516155) (lf 95663954444328) (lf 516155) (lf 516155)) (node (lf 121510733389981) (lf 860278797688422412) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018097) (lf 74774038741000) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 1116998271643877440) (lf 7969876236634862157862) (lf 6509830173)) (node (lf 7047159877) (lf 963865984212058158) (lf 7047159877) (lf 7047159877)) (node (lf 15638257863) (lf 122609103093796) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 8560262102494514708488) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9731907717) (lf 3391869) (lf 990868891083964428) (lf 9731907717)) (node (lf 1433745) (lf 864790094165835792) (lf 8117540271112959230008) (lf 1433745)) (node (lf 925773) (lf 1116998268757901376) (lf 925773) (lf 925773)) (node (lf 112434676557187077582389332) (lf 1004413780731969604) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 972886377069330452) (lf 9731956873)) (node (lf 12953526453) (lf 819754098697355292) (lf 8560235114981610897478) (lf 12953526453)) (node (lf 8120901719) (lf 120959097626716) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 120953527591004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944730714125) (lf 119859855130714) (lf 972886377069330468) (lf 15944730714125)) (node (lf 17248559289) (lf 100062001020968) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 7748398197666958622728) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 113262784577614) (lf 7231952432688632627242) (lf 1466531)) (node (lf 129206509478091) (lf 112162266316876) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803301) (lf 1004400584578973734) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 909804095509004300) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 76973061865484) (lf 155653)) (node (lf 1315106069256880132) (lf 1080977173353726030) (lf 828755797709619242) (lf 1315106069256880132)) (node (lf 8043708269824413548682) (lf 113261777944654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 1004411579695415334) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 2885902347) (lf 3383707) (lf 91262015537172) (lf 2885902347)) (node (lf 1974465) (lf 98965710962704) (lf 990893080339775544) (lf 1974465)) (node (lf 925793) (lf 1135012667535917120) (lf 925793) (lf 925793)) (node (lf 13724936103172250566740) (lf 1004421477313478724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 1080971123422527516) (lf 111058459639828) (lf 1204243)) (node (lf 33539064487979) (lf 98966516269084) (lf 972886378948526150) (lf 33539064487979)) (node (lf 16711885015) (lf 1004379691844468744) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 127558314983528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 138550545711171) (lf 1044950569250865188) (lf 51131384569877)) (node (lf 614467) (lf 981886979388424232) (lf 614467) (lf 614467)) (node (lf 876647) (lf 76973062479884) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 7231925392399170682888) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3408215) (lf 7231871351402665394188) (lf 1335431)) (node (lf 22542605918217) (lf 1080981571400237142) (lf 8117414167024857743410) (lf 22542605918217)) (node (lf 7315497029) (lf 7527136373262611120182) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 1004411579963850794) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 972868784883023892) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 8855301925681393827856) (lf 8560199080687033729084) (lf 6863008549520194945170)) (node (lf 1089990970954113218) (lf 1080976068271931468) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 1004421477447696454) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 112163272884264) (lf 828753594659684388) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 8855301932278463594524) (lf 8560280157574954451026) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 630578722407284744) (lf 2105583) (lf 2105583))) (node (node (lf 990895282651873420) (lf 1135007172595253302) (lf 8560054953404329705510) (lf 990895282651873420)) (node (lf 1026932878448541828) (lf 1117004865827602472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 111057050353684) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 7969840191345168711688) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 828739305035202572) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 1135039060579942512) (lf 7453331383668640809016) (lf 10994736874783047434250)) (node (lf 120960038027404) (lf 9150666024534118629430) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194319) (lf 97864320278578) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758505101) (lf 927848735286345744) (lf 882806686598234132) (lf 13758505101)) (node (lf 65424633258023) (lf 981863889644453904) (lf 7969885260326791331908) (lf 65424633258023)) (node (lf 51133264076821) (lf 981902372551442516) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956185305) (lf 111063493083210) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860617) (lf 837765199141748782) (lf 93466273333284) (lf 14563860617)) (node (lf 106115557138589) (lf 1134992876326518812) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725987057749) (lf 105012488142856) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 747672307484622856) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 828753598149492774) (lf 1269903)) (node (lf 7047012421) (lf 136347495694376) (lf 7047012421) (lf 7047012421)) (node (lf 6778560549) (lf 105015306240036) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 8560181037701221892104) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 7969903243938975268876) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 864770297587630096) (lf 8117459206319666413624) (lf 11142328850567594852366)) (node (lf 647245) (lf 1135009369001033786) (lf 647245) (lf 647245)) (node (lf 8255332403) (lf 945860937725395004) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 98966986522652) (lf 103361341259796) (lf 13892706443)) (node (lf 66524816023607) (lf 837755296490520604) (lf 8560262135479863541828) (lf 66524816023607)) (node (lf 135804116164807) (lf 1080983764853325914) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 1044953873624399960) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 102266662314042) (lf 972880879511109668) (lf 10537361555)) (node (lf 1564855) (lf 113261777895464) (lf 1564855) (lf 1564855)) (node (lf 138553297944732) (lf 882810539720867852) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 112163272949836) (lf 8560235097389424853030) (lf 10805813393)) (node (lf 860169) (lf 100067638411318) (lf 860169) (lf 860169)) (node (lf 16577781927) (lf 122610042732580) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 990866692597579784) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 828739301008506892) (lf 155655)) (node (lf 56628540153895) (lf 117660831105108) (lf 8560172049193664806954) (lf 56628540153895)) (node (lf 1679437) (lf 117659824472148) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 1004421475300212774) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3506559) (lf 107756703219732) (lf 11476770955)) (node (lf 1466419) (lf 7084369458605781860368) (lf 101162855268408) (lf 1466419)) (node (lf 12396716473472877428752) (lf 927853679867445324) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7986896951) (lf 1044942872669577284) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422740499) (lf 95668450738216) (lf 115456506216468) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 819740899725983772) (lf 1044943972986585158) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 105012487553032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 12818743404) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 85837127663781805736280076) (lf 918834390481076278) (lf 118755041148964) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 1135009369000722472) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 12818087956) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 7305739390291907379208) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3490139) (lf 6936741460621285212172) (lf 1597579)) (node (lf 57727112241161) (lf 1080983770423492698) (lf 7969876243231931924530) (lf 57727112241161)) (node (lf 7315496973) (lf 9298023804341949300790) (lf 7315496973) (lf 7315496973)) (node (lf 13429788193594314408012) (lf 105014769909802) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474035109892) (lf 107212047712272) (lf 91267250044948) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 918813494458548240) (lf 8117513251714218213436) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 9298239989218691383372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 1044943972181205062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 119857706909736) (lf 972868784883023908) (lf 5838659591)) (node (lf 68723570860061) (lf 918820091528314908) (lf 115456506429522) (lf 68723570860061)) (node (lf 1810525) (lf 909801897895477256) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 801715503818244104) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 927843788759089210) (lf 6936777503711955402790) (lf 778273)) (node (lf 5839052807) (lf 1080977167783411752) (lf 5839052807) (lf 5839052807)) (node (lf 1990819) (lf 118753631862804) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 846751504521461768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3539303) (lf 8560136003903971360780) (lf 13221568645)) (node (lf 15772115115) (lf 6715317483540607893520) (lf 8560136028093227171896) (lf 15772115115)) (node (lf 5302214727) (lf 864793389479493690) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 891817741928415288) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758603405) (lf 981891930814890000) (lf 972878680487821332) (lf 13758603405)) (node (lf 93696104730989123407757334) (lf 8043744265628499492880) (lf 891820486144081988) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 1080983764853276756) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315186360) (lf 972892981051457618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14564139169) (lf 95668451049518) (lf 882806686598234148) (lf 14564139169)) (node (lf 12685058205) (lf 1080949679992864796) (lf 12685058205) (lf 12685058205)) (node (lf 68725987057693) (lf 105012488208392) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 882780298319003656) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 105564055699520) (lf 7969840207837843128358) (lf 1564823)) (node (lf 581641) (lf 1135043453861691432) (lf 581641) (lf 581641)) (node (lf 7047274567) (lf 107758515421220) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 909801898767892488) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 909804098328018956) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 79171279978512) (lf 7748542339243313807416) (lf 16040452267)) (node (lf 794703) (lf 918839883542921280) (lf 794703) (lf 794703)) (node (lf 16846315731) (lf 105015977803836) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 918823944650850332) (lf 945863679390810132) (lf 1187857)) (node (lf 11511308769138242404392) (lf 981870486713860124) (lf 990899677409542212) (lf 11511308769138242404392)) (node (lf 9076798002144061571222) (lf 1117024657037197408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 122610042896472) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 112163273736268) (lf 103361878130724) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 12080381992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826911) (lf 891789698409218060) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8117315064743311228936) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 112161125564492) (lf 8560280133385698639910) (lf 1335331)) (node (lf 50033081278475) (lf 918836590645182522) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274537) (lf 127550328922148) (lf 7047274537) (lf 7047274537)) (node (lf 3440961) (lf 76968230027276) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 972854491231846412) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 13087014996) (lf 945849388021465130) (lf 56628540137479)) (node (lf 5167996941) (lf 138550545711188) (lf 5167996941) (lf 5167996941)) (node (lf 7181262891) (lf 1044957720237375526) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 10939293736) (lf 120952453365780) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 7084387473004291375120) (lf 7969876248729490063420) (lf 11289920813158002606098)) (node (lf 102158438020456222141603906) (lf 1080976068271833164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 122608700719172) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 100066497314856) (lf 118755041148948) (lf 12013756563)) (node (lf 138001394393267) (lf 7527109337371195686940) (lf 972888577971781706) (lf 138001394393267)) (node (lf 121510733439131) (lf 1004393985495842824) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 6124949611188743929864) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 100066497560630) (lf 127551134302244) (lf 103914654638221)) (node (lf 55531042086981) (lf 981890277923356712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 105015306240020) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 8117396129536604045320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3318163) (lf 6936804511016068513804) (lf 1089541)) (node (lf 57728185999369) (lf 131954482479200) (lf 909824989048946738) (lf 57728185999369)) (node (lf 59929625468941) (lf 9298086854736732602422) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 1004411580500721714) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 819744752043212816) (lf 945849385739436052) (lf 10537246859)) (node (lf 103366442524850) (lf 9298077826646756917264) (lf 8560262131081817030716) (lf 103366442524850)) (node (lf 51132995625029) (lf 1135020364117213262) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943320) (lf 108859436556358) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1499287) (lf 131954482479144) (lf 91267250044964) (lf 1499287)) (node (lf 106115557187765) (lf 9150503880653881835548) (lf 118755041312856) (lf 106115557187765)) (node (lf 53332555816989) (lf 972882532000006152) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 891787497707831304) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 981886984287633466) (lf 801732000385220646) (lf 778263)) (node (lf 118211393151111) (lf 131948912214056) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 127550328922132) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 7969876220142187741192) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 7453367388276404027404) (lf 4764803079)) (node (lf 12684976269) (lf 702640712344371216) (lf 7453367412465659838520) (lf 12684976269)) (node (lf 113813078204559) (lf 8855355991966666555450) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 1044940129259290680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 101162854842388) (lf 5301739535)) (node (lf 135801968418983) (lf 9298140877041540218896) (lf 8560199085085080240196) (lf 135801968418983)) (node (lf 1761367) (lf 138546787385428) (lf 1761367) (lf 1761367)) (node (lf 1153058409375531192) (lf 1044950575089516626) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118759605141654) (lf 95668451147822) (lf 990893079265738788) (lf 118759605141654)) (node (lf 9298023808194401697948) (lf 9298239962830412316700) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725718491165) (lf 76972189450252) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 972852292208590856) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 107215269396544) (lf 846767997195878438) (lf 8191210140627507527822)) (node (lf 729157) (lf 819750796135940142) (lf 729157) (lf 729157)) (node (lf 108203214782563847118569510) (lf 122608834625572) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309875) (lf 945830695786921992) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 972854492574449676) (lf 2751602697)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 7969939296925250109496) (lf 131403384938639)) (node (lf 6510206993) (lf 927847082797678656) (lf 6510206993) (lf 6510206993)) (node (lf 68727597867123) (lf 1004411581708681284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 89620667334684) (lf 107759387836436) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 1134992876326158364) (lf 107759925035076) (lf 136901614297269)) (node (lf 5973401685) (lf 105012756471820) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1044956066809110620) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 13087703124) (lf 1044942872669356068) (lf 14698373275)) (node (lf 12953559225) (lf 864791188308672552) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 972882532268441612) (lf 778319) (lf 778319)) (node (lf 3457287) (lf 6789167505832317108232) (lf 3457287) (lf 3457287))) (node (node (lf 417827) (lf 1117004870861127756) (lf 1044926380800540710) (lf 417827)) (node (lf 99740291179273090748661770) (lf 105565196550208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032745) (lf 12818743332) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 846753699786293260) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 76973598867468) (lf 1335429)) (node (lf 1035923583015338118) (lf 138551552344148) (lf 6936804531906789441586) (lf 1035923583015338118)) (node (lf 59929625469003) (lf 131953475846240) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 860288695306485802) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 13086916643) (lf 765703198936973332) (lf 1155085)) (node (lf 102816485367955) (lf 7527136352371890192400) (lf 882808888842813500) (lf 102816485367955)) (node (lf 102158438020456222074355730) (lf 9150548943038434689100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891726479364) (lf 105564055535656) (lf 127551134302228) (lf 1243008891726479364)) (node (lf 7010609527555859234970) (lf 9150422815860589019164) (lf 111058459918410) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 860290892048072712) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 7748263089678137262088) (lf 974943) (lf 974943))) (node (node (lf 846764701413228684) (lf 107214598307894) (lf 7231889380094826070054) (lf 846764701413228684)) (node (lf 125358017388738) (lf 1135012667535654952) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925351) (lf 107758515421204) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 7231970428395444469768) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 7969822179145682452492) (lf 4630585349)) (node (lf 1400875) (lf 138551552344160) (lf 1044932977870307378) (lf 1400875)) (node (lf 121509793800333) (lf 981884780768084022) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1044932977064927282) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 882803388063301652) (lf 9731940485)) (node (lf 1499191) (lf 927820694518611984) (lf 1044938474891575356) (lf 1499191)) (node (lf 46734814781461) (lf 1080977167783559246) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 1004421477716131914) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 138551552344104) (lf 945849385739436068) (lf 12282159239)) (node (lf 12685107357) (lf 8855364982673246896156) (lf 127551134335080) (lf 12685107357)) (node (lf 68725718605901) (lf 1004423672310235144) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 990866690986377224) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 1080966176089964602) (lf 7305739406784581795878) (lf 1319055)) (node (lf 1035941177349128326) (lf 1117010363385823272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 12818743316) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 882780301540491272) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 882782500026875916) (lf 10134560903)) (node (lf 25841409253391) (lf 9297861653864642740240) (lf 8560172056890246201400) (lf 25841409253391)) (node (lf 999912930287337614) (lf 102261024522298) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 105015709433912) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 89620666974236) (lf 945859281344233492) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 9150666003643397701648) (lf 8117513256112264724548) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 8855419057754612645974) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255332411) (lf 115455969452114) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 882808885621522468) (lf 1269787)) (node (lf 516151) (lf 100067638165544) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 1004393985764278284) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 74774575611912) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346513) (lf 1135012670153392192) (lf 8560172046994641551398) (lf 4362346513)) (node (lf 5973254153) (lf 981880382721572910) (lf 5973254153) (lf 5973254153)) (node (lf 15638257831) (lf 115461539381284) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 972852293551194120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 990868891620835340) (lf 79174032212100)) (node (lf 1974447) (lf 918833289694380048) (lf 8560262128882793775160) (lf 1974447)) (node (lf 630801) (lf 1135012667535818816) (lf 630801) (lf 630801)) (node (lf 13724936103172250681444) (lf 945863686705791044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 1044943972181000212) (lf 88520417976457)) (node (lf 16711622837) (lf 837768497206870044) (lf 945864781184254022) (lf 16711622837)) (node (lf 6510288981) (lf 127556167467103) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 122610311331932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888187405) (lf 12080930912) (lf 1044943972181000228) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 1080963973643681832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510321753) (lf 1004423672578670604) (lf 6510321753) (lf 6510321753)) (node (lf 3195149) (lf 7969759126551875895304) (lf 3195149) (lf 3195149))) (node (node (lf 1315073083908046852) (lf 963883583041880142) (lf 7748461266753439596586) (lf 1315073083908046852)) (node (lf 113813212455051) (lf 963882482523619404) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 1004403883113906214) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 945832893064839180) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 76973598736396) (lf 286725)) (node (lf 1368103) (lf 1117005970372755534) (lf 8560136020396645777450) (lf 1368103)) (node (lf 8634004080183119200394) (lf 963883582035247182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880548) (lf 909832139229970470) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5033517067) (lf 3408255) (lf 93461307228180) (lf 5033517067)) (node (lf 1974417) (lf 1080962876280012816) (lf 990893080876646456) (lf 1974417)) (node (lf 794641) (lf 9150666030031676768320) (lf 794641) (lf 794641)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1116982328255512604) (lf 972892974139195412) (lf 1543675923)) (node (lf 32439015923739) (lf 1135006072613863452) (lf 8560280150977884684358) (lf 32439015923739)) (node (lf 16644776150) (lf 105012487421960) (lf 16644776150) (lf 16644776150)) (node (lf 139105067049149) (lf 127556167565416) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 138551552802940) (lf 115455969345572) (lf 51131384569869)) (node (lf 680003) (lf 102261024309288) (lf 680003) (lf 680003)) (node (lf 942183) (lf 122604942622732) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 801715508247674888) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7748380185467472363532) (lf 1597575)) (node (lf 57727112241189) (lf 1135024766928781398) (lf 8560136024794692288562) (lf 57727112241189)) (node (lf 5167947789) (lf 864791189650931766) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630630988) (lf 972882534281707562) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000833945388945089052676) (lf 702640711203520528) (lf 990883183660941332) (lf 81000833945388945089052676)) (node (lf 8929061901273753084066) (lf 9150449830861283524624) (lf 909830486070214716) (lf 8929061901273753084066)) (node (lf 981902380672499858) (lf 1117004865827766348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 1243039678521843716) (lf 113262784528424) (lf 846767993437601828) (lf 1243039678521843716)) (node (lf 1548349) (lf 9150449837458353291292) (lf 990907374527807570) (lf 1548349)) (node (lf 9224371956933029675162) (lf 891787499385962504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 74769206771720) (lf 2105567) (lf 2105567))) (node (node (lf 990895282853224588) (lf 864793393975787578) (lf 765703203366191142) (lf 990895282853224588)) (node (lf 1630279) (lf 1135019264605519912) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 115461539381268) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 8117414143935113560072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 7231970430594467725324) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 1135043456478969976) (lf 7748479288848530505784) (lf 10994736881380117200906)) (node (lf 990904631520952460) (lf 9298239977124063477814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 882810542673657912) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 107212048072720) (lf 891813885987192852) (lf 10537246853)) (node (lf 65424633258007) (lf 79171280338960) (lf 8117459212916736180292) (lf 65424633258007)) (node (lf 64327403610181) (lf 117654187327572) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956185273) (lf 111057922941002) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139159) (lf 864786796906020910) (lf 846774590507466788) (lf 14564139159)) (node (lf 139101174472885) (lf 981870487116922908) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555767837) (lf 74774039224328) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 765686706262540296) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 918839888039215168) (lf 828753598686363686) (lf 1564827)) (node (lf 4765294601) (lf 138546787385384) (lf 4765294601) (lf 4765294601)) (node (lf 15638241477) (lf 105015708942372) (lf 15638241477) (lf 15638241477)) (node (lf 3440943) (lf 891787500258377736) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 8117477196528920117260) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 918813493921382416) (lf 8560181064089500958776) (lf 11142328850567594819598)) (node (lf 6510207053) (lf 9298239979323086733370) (lf 6510207053) (lf 6510207053)) (node (lf 7718199347) (lf 972882535489667132) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 103361878130708) (lf 13892706439)) (node (lf 66524279136297) (lf 864776894657396764) (lf 972885278900027460) (lf 66524279136297)) (node (lf 118211661586583) (lf 1117012562409160794) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1044953867785855064) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 107214867431482) (lf 990895278289027108) (lf 10537361547)) (node (lf 1564847) (lf 12080283688) (lf 1564847) (lf 1564847)) (node (lf 1135028616763637916) (lf 882782499154460684) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 963882483530252364) (lf 945847188998209574) (lf 12953329821)) (node (lf 7047159817) (lf 100067638509622) (lf 7047159817) (lf 7047159817)) (node (lf 15503777959) (lf 120959097602084) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 1044909887589253128) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 846753699786424332) (lf 155659)) (node (lf 30239724199943) (lf 119857706909780) (lf 882798992701292586) (lf 30239724199943)) (node (lf 5167996997) (lf 119858847760468) (lf 5167996997) (lf 5167996997)) (node (lf 7315742795) (lf 990896932522786854) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3539327) (lf 111055640756244) (lf 13624254603)) (node (lf 32439284424723) (lf 7600878292670588829712) (lf 7305793462074738245692) (lf 32439284424723)) (node (lf 1728595) (lf 8855365009061525962828) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1044957722250641476) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570453523) (lf 12080930856) (lf 990910671452045332) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 819740900531290140) (lf 108859436662854) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 74773166325768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 7785513055) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186381) (lf 918841538581725238) (lf 1044956066809085988) (lf 103914386186381)) (node (lf 1728707) (lf 918839882200645672) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 6375637012) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 7453313342881852227592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3244381) (lf 7748398199865981878284) (lf 1335443)) (node (lf 31338833158153) (lf 1135026963804553306) (lf 882803390747803698) (lf 31338833158153)) (node (lf 59929625468997) (lf 918834385984782390) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 882810542271004722) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797112474236461060) (lf 783715955024183312) (lf 828755793682972692) (lf 9887797112474236461060)) (node (lf 103916265447603) (lf 8043699229632225706000) (lf 8560235109484052758588) (lf 103916265447603)) (node (lf 48933972369477) (lf 981897974504915022) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305946681) (lf 1044957722384859206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 10939531304) (lf 990883183660941348) (lf 5838921751)) (node (lf 68723839311901) (lf 8043699236229295472668) (lf 8560280160873489334360) (lf 68723839311901)) (node (lf 53332555817045) (lf 1004413776705437704) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 828737101985120264) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 927848738104918074) (lf 7231925408891845099558) (lf 221207)) (node (lf 56630687883271) (lf 117653516222504) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 120952655151124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 7305793433487435923464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 846753703007846412) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 6862891436130552741904) (lf 846777892263657528) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 8855301948771138011194) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 1004411580903374904) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7526974222789667537028) (lf 89619862126608) (lf 990893079265738772) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 963849491537641488) (lf 7748542345840383574084) (lf 101717107957927)) (node (lf 51132995510293) (lf 1135026961187029076) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 972892974609006674) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139145) (lf 107214061338670) (lf 891813885987192868) (lf 14564139145)) (node (lf 16980091061) (lf 1116978477548699676) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 74774576095240) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 891787497707962376) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 963875884313002048) (lf 8117414160427787976742) (lf 1826967)) (node (lf 7047159879) (lf 837768498414829614) (lf 7047159879) (lf 7047159879)) (node (lf 7047274535) (lf 122608700391460) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 909801899304763400) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8560235083095773691916) (lf 1122313)) (node (lf 11745419407) (lf 1080943082922639376) (lf 7969903268128231079992) (lf 11745419407)) (node (lf 925775) (lf 8855355995265201438784) (lf 925775) (lf 925775)) (node (lf 16846315699) (lf 105015977869372) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 918841536836894748) (lf 972885277557686292) (lf 18143082815497)) (node (lf 1405189058262908968) (lf 85768349745180) (lf 990899677946413124) (lf 1405189058262908968)) (node (lf 9076798002144061472918) (lf 1135039055815114848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 118760074543192) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 113261778591822) (lf 891820483057057828) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 131953475846184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 8560036922513145774088) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 112163273048140) (lf 990883184735125542) (lf 303139)) (node (lf 58829979607051) (lf 102266661666874) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121098345) (lf 12818677796) (lf 8121098345) (lf 8121098345)) (node (lf 3473729) (lf 747674506507747340) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 990868890009763852) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 131954482479188) (lf 990885384295252010) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 117659824554070) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 105014501408806) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 95668450910254) (lf 127550328438804) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 7527109330774125920272) (lf 8117450201319434911804) (lf 11289920815357025861650)) (node (lf 102157552558725185994768402) (lf 1117004865827668044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 107764958265412) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 107214597963816) (lf 1044956066809085972) (lf 14161240211)) (node (lf 102816351084699) (lf 837755298235498524) (lf 990902975944425546) (lf 102816351084699)) (node (lf 138003542139083) (lf 860280996443275272) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 6789032397843495747592) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 107214598209590) (lf 7785512996) (lf 121506840682637)) (node (lf 46734412128261) (lf 105559559241768) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 105015708942356) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 8560117987306438590472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3375457) (lf 7231952416195958210572) (lf 872488965)) (node (lf 10920940888539839889416) (lf 136350381572192) (lf 945853786067976242) (lf 10920940888539839889416)) (node (lf 121509793849541) (lf 100062001266742) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 972882534818578482) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093899) (lf 878301992559493136) (lf 990885382684229652) (lf 112710479093899)) (node (lf 12349513906) (lf 927820693713305616) (lf 972880881390387260) (lf 12349513906)) (node (lf 64327672045651) (lf 963883576398102606) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 122608835002438) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1761431) (lf 136350381572136) (lf 828755793682972708) (lf 1761431)) (node (lf 12685107381) (lf 9298077833243826683932) (lf 1044956067077619804) (lf 12685107381)) (node (lf 51133398294605) (lf 972852292678778888) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 909801896485748744) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 981891933633462330) (lf 801732000922091558) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 136347495596072) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 127558314950676) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 8117450172732132589576) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 7969876222341210996748) (lf 4765048839)) (node (lf 1548429) (lf 8043483056850111528976) (lf 7748515317645549535288) (lf 1548429)) (node (lf 131405532717199) (lf 9150503897146556252218) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 1044936275599810616) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 1116999919636250640) (lf 882808885621522452) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 1080943082923098128) (lf 909834884116725828) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1117024657037197396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1044950569250971730) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059720) (lf 107214061436974) (lf 1044936275599491108) (lf 118759605059720)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983244) (lf 105012755988492) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050865) (lf 990866690986508296) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 1080969474624847936) (lf 7305793449980110340134) (lf 2214830097)) (node (lf 860229) (lf 8855256906177794457646) (lf 860229) (lf 860229)) (node (lf 16040927463) (lf 111063492804644) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 945830696323792904) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 972854493111320588) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 783705505637187600) (lf 8560235107285029503032) (lf 8781505959233624260750)) (node (lf 7583948817) (lf 8855365002464456196160) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867109) (lf 909834889686761540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724190736521) (lf 107212853379100) (lf 107759924707348) (lf 79724190736521)) (node (lf 12953526455) (lf 7527055294175667142684) (lf 7748542346939895201862) (lf 12953526455)) (node (lf 6510288983) (lf 107764958093380) (lf 6510288983) (lf 6510288983)) (node (lf 68727732019261) (lf 1044957723861254236) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 117659825102934) (lf 107759387836452) (lf 8043618171440365453450)) (node (lf 12953559201) (lf 918834384642424872) (lf 12953559201) (lf 12953559201)) (node (lf 1827035) (lf 1004421473555382284) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 6936741458422261956616) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 1135019267223158860) (lf 91267250618406) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 105565196648512) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820840) (lf 860280998456541222) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 882782497342128140) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 6567788564747913576460) (lf 1597573)) (node (lf 1035927981061849222) (lf 981902379597906006) (lf 7231952437086679138354) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 136351522422880) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 882810541734133802) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 10939433027) (lf 846767993437601812) (lf 15944059559947)) (node (lf 133603213615283) (lf 7600923328666862616592) (lf 8560181066288524214332) (lf 133603213615283)) (node (lf 133605361377491) (lf 981896875395989580) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 909835982755938374) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 105557613084712) (lf 7785512980) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 7527136358968959959068) (lf 8117540285406610391122) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 8117197971152999383048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084556) (lf 1080963977066709046) (lf 7453250308979743342630) (lf 990879889489084556)) (node (lf 112163408068740) (lf 112155823800360) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990887) (lf 108858027065364) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7305757404690416893960) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8117396131735627300876) (lf 1409392645)) (node (lf 32438747488267) (lf 1117024659922944112) (lf 97864320385074) (lf 32438747488267)) (node (lf 120960038027460) (lf 1080963973644025910) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787525) (lf 878307490117713936) (lf 945853783786012692) (lf 112709673787525)) (node (lf 31339772796967) (lf 8855364976076177129488) (lf 1044938475428446268) (lf 31339772796967)) (node (lf 64327135158293) (lf 1117005965339394126) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 1004423676739420234) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 98967724777518) (lf 990885382684229668) (lf 14429642887)) (node (lf 16980091067) (lf 981870486714220572) (lf 16980091067) (lf 16980091067)) (node (lf 51133398229021) (lf 1044940126038065160) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 1044909887320129544) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 1080971125435793466) (lf 7969822193439333613606) (lf 1564833)) (node (lf 1035945575395639430) (lf 119853210615848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 7785406484) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 7748524298456525225992) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 882782500563746828) (lf 11208302727)) (node (lf 61026049810471) (lf 98965710503952) (lf 882806689282687032) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 1135009369000935482) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 882810542942093372) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 85766403588124) (lf 972880879511109652) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 9298239956233342550032) (lf 8560235113882099269700) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1080981565830070358) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 115461539659858) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 891816085010481188) (lf 3959660571)) (node (lf 516143) (lf 102266661453864) (lf 516143) (lf 516143)) (node (lf 139103053652125) (lf 860280996711710732) (lf 139103053652125) (lf 139103053652125)) (node (lf 17248952513) (lf 6272640657369000624136) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830161) (lf 927853686511222860) (lf 882796794214907942) (lf 6509830161)) (node (lf 7046995977) (lf 837769598329110582) (lf 7046995977) (lf 7046995977)) (node (lf 16040911047) (lf 115455096930340) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 972852294088065032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1044912086612508684) (lf 1138699)) (node (lf 16174817455) (lf 927840488949137424) (lf 972878681830260792) (lf 16174817455)) (node (lf 7584096333) (lf 981890278326222912) (lf 7584096333) (lf 7584096333)) (node (lf 13724936103172250681428) (lf 945863680263340100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731940489) (lf 89620667432988) (lf 108859436351508) (lf 9731940489)) (node (lf 16711688377) (lf 864790094971142172) (lf 8117540278809540624454) (lf 16711688377)) (node (lf 66526963769429) (lf 12818677855) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329235005) (lf 120954064461916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477269) (lf 13087703136) (lf 108859436351524) (lf 33537319477269)) (node (lf 1597507) (lf 1135007169977434152) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 1044912086343999500) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 8117333079141820743688) (lf 3244301) (lf 3244301))) (node (node (lf 1315106069458231330) (lf 981897981551394894) (lf 7969822195638356869162) (lf 1315106069458231330)) (node (lf 129207314784459) (lf 981896881033134156) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 882810541465698342) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 972854491231715340) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 747674506507878412) (lf 548869)) (node (lf 30239724216359) (lf 1135020366734786638) (lf 846770195682263082) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 113261778042958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 945860936248999974) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3441023) (lf 101158828146708) (lf 9597722763)) (node (lf 16174817425) (lf 1116991673299042320) (lf 1044936275868319800) (lf 16174817425)) (node (lf 925713) (lf 9298239982621621616704) (lf 925713) (lf 925713)) (node (lf 8121147479) (lf 1004423676336767044) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 990907372917112852) (lf 3422724115)) (node (lf 67623924949035) (lf 7084369465202851627036) (lf 990900777458040902) (lf 67623924949035)) (node (lf 1794139) (lf 74773166194696) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 127551134302303) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 837769597188259894) (lf 115456506216484) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 1080966172666970152) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 105012756643852) (lf 843811) (lf 843811)) (node (lf 3408145) (lf 6936804508817045258248) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3359067) (lf 8560036924712169029644) (lf 1204363)) (node (lf 31338833174537) (lf 119857706958938) (lf 846774593728774194) (lf 31338833174537)) (node (lf 7315628109) (lf 864791190456238134) (lf 7315628109) (lf 7315628109)) (node (lf 13429788193594314408036) (lf 990896932791222314) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797105876965343236) (lf 878287698908119056) (lf 1044926379994693652) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 9298023783451228373008) (lf 909830486607085628) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 1135019264605683788) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295481) (lf 1004423676470984774) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 10939433000) (lf 882796790993436708) (lf 1237015)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 1044950569519480914) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 747672307484491784) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 918836589504331834) (lf 765703203903062054) (lf 270359)) (node (lf 5839118407) (lf 113255335444520) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 115455096930324) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 8560136001704948105224) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 7305757406889440149516) (lf 4630814725)) (node (lf 12550791339) (lf 702640709391581200) (lf 7969840217733447778360) (lf 12550791339)) (node (lf 120960037978252) (lf 7527136375461634375738) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040943823) (lf 882806688410271800) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 963877532305375248) (lf 909828284765110292) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 1080943082922999824) (lf 8560181070686570725444) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1117010363385823316) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 122609103372362) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458889) (lf 918841538044854318) (lf 97864319909924) (lf 12416458889)) (node (lf 12953559197) (lf 9150566931048665137180) (lf 12953559197) (lf 12953559197)) (node (lf 68725987057741) (lf 122604674187272) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 828737101985251336) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 927847087293972544) (lf 7231970444888118886438) (lf 1826971)) (node (lf 729159) (lf 1117024657037197352) (lf 729159) (lf 729159)) (node (lf 15571132612) (lf 105015977410596) (lf 15571132612) (lf 15571132612)) (node (lf 3457327) (lf 891787500795248648) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 8560199054298754662412) (lf 13355901063)) (node (lf 11745452199) (lf 927820693310341136) (lf 891813888537444408) (lf 11745452199)) (node (lf 7583948877) (lf 9298276008120105762874) (lf 7583948877) (lf 7583948877)) (node (lf 16577880275) (lf 990896933999181884) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 891820483057057812) (lf 13892968591)) (node (lf 66524816023593) (lf 918820090991149084) (lf 972885279436898372) (lf 66524816023593)) (node (lf 9076798002144061571270) (lf 1135026961187078234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 118760074477656) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 105565197197376) (lf 1044938474622779428) (lf 12550643867)) (node (lf 1581121) (lf 117659824472104) (lf 1581121) (lf 1581121)) (node (lf 1135028616763637916) (lf 1004410478438940684) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 7748380183268449107976) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 981896879892283468) (lf 8560262118987189125158) (lf 1319057)) (node (lf 1663051) (lf 1135007173736103990) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 122610311200804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 1044909888126124040) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 882782497342259212) (lf 286739)) (node (lf 56628540203047) (lf 119859854393428) (lf 8560235099588448108586) (lf 56628540203047)) (node (lf 6241755211) (lf 12080382036) (lf 6241755211) (lf 6241755211)) (node (lf 7315742763) (lf 1044940128051331110) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 89619861889040) (lf 115454224138260) (lf 11476787339)) (node (lf 63225878470707) (lf 819734303461523472) (lf 7453367414664683094076) (lf 63225878470707)) (node (lf 50033618231379) (lf 981896874993287244) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 107764958199876) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 12080144424) (lf 1044953867785797652) (lf 12013723795)) (node (lf 103916399648939) (lf 9150404801462079504412) (lf 945866980207509578) (lf 103916399648939)) (node (lf 121510733439179) (lf 122604673597448) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104999932092) (lf 630578715964833800) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506572230797) (lf 927841589735833654) (lf 120954064437284) (lf 121506572230797)) (node (lf 1613893) (lf 927847081589604392) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 105014500835348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7748461248061741924360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3277149) (lf 765688910251900940) (lf 1597587)) (node (lf 57728185999397) (lf 1135026965952036954) (lf 882803391284674610) (lf 57728185999397)) (node (lf 51132458639373) (lf 9150503894947532996662) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 882803389875388466) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 846770192460890132) (lf 86321394720907)) (node (lf 103366442524850) (lf 918813495263854608) (lf 945859283626115132) (lf 103366442524850)) (node (lf 64327403610195) (lf 113256140800078) (lf 64327403610195) (lf 64327403610195)) (node (lf 70926621024313) (lf 108858899685446) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237139) (lf 13087014952) (lf 1044926379994693668) (lf 1237139)) (node (lf 1423205656265465914) (lf 918820092333621276) (lf 990910673062690904) (lf 1423205656265465914)) (node (lf 53332555817037) (lf 945860934235734024) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 846751500763037704) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 102265520816186) (lf 7453286337776762372134) (lf 221199)) (node (lf 98531217821735768159698950) (lf 119852807913512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 122610311200788) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3178861) (lf 846753703544717324) (lf 1105927)) (node (lf 1548459) (lf 7084252365015470014480) (lf 846777892800528440) (lf 1548459)) (node (lf 61028197556295) (lf 9150449853951027707962) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 945860937456959544) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 107212048171024) (lf 1044936275599491092) (lf 1171471)) (node (lf 101717107957911) (lf 981863890047156240) (lf 7969903274725300846660) (lf 101717107957911)) (node (lf 64327672045589) (lf 131948912312404) (lf 64327672045589) (lf 64327672045589)) (node (lf 1121531562716496056) (lf 990907373118521426) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101165808402568) (lf 981880387217866798) (lf 945857082320945188) (lf 101165808402568)) (node (lf 139100905971869) (lf 1134992876326617116) (lf 139100905971869) (lf 139100905971869)) (node (lf 51132995575837) (lf 122604674252808) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 909801896485879816) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 981890282822516800) (lf 8560136018197622521894) (lf 1564815)) (node (lf 5973270537) (lf 864790096179101742) (lf 5973270537) (lf 5973270537)) (node (lf 7986798631) (lf 108864469516324) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 8117513223126915891208) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541129293831) (lf 3506553) (lf 945832894810177548) (lf 22541129293831)) (node (lf 16040452263) (lf 1116971880478474256) (lf 909828287046959160) (lf 16040452263)) (node (lf 647185) (lf 9150503900445091135552) (lf 647185) (lf 647185)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 927831143905607708) (lf 990899676335603732) (lf 1140957193)) (node (lf 106115288719541) (lf 1080949679992406044) (lf 1044942872938086468) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1135043453861691488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 118755041206360) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 113262785364046) (lf 945863679390810148) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 138550545711144) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778331) (lf 945860934504169484) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 747672312182259720) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1080976071694614604) (lf 990883185271996454) (lf 319523)) (node (lf 99740291233317385855918146) (lf 1135009372759359546) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 7248535588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 765688905285664780) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1044912086343516172) (lf 1138821)) (node (lf 819750800901554310) (lf 136350381572180) (lf 1044928579823796266) (lf 819750800901554310)) (node (lf 59928551710789) (lf 119858847809626) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 105014501474342) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 105564055560256) (lf 7248052244) (lf 13624500363)) (node (lf 102816619602099) (lf 837748701971038224) (lf 8560172059089269456956) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 1135019264605585484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 107759924928580) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 102265520603176) (lf 120954064437268) (lf 14161436819)) (node (lf 138001260109995) (lf 837755299040804892) (lf 990902976481296458) (lf 138001260109995)) (node (lf 121510733373595) (lf 801715506838388744) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 6936606350433440595976) (lf 1007727) (lf 1007727))) (node (node (lf 121508719763613) (lf 981884785264377910) (lf 6789167522324991524902) (lf 121508719763613)) (node (lf 97926681115943859833552900) (lf 1080969471201902632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 105015977410580) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 828737105475076104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 7305739392490930634764) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 136352529055840) (lf 972875383832248370) (lf 10920940896786378440712)) (node (lf 112713566560397) (lf 1116992771199762486) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 972875382422962226) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758472331) (lf 837759150552727568) (lf 93465736462356) (lf 13758472331)) (node (lf 12617949362) (lf 7896134284241535614992) (lf 8560280145480326545468) (lf 12617949362)) (node (lf 51132995624981) (lf 8855401038958056620110) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 945866978798223434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 138549404860456) (lf 846770192460890148) (lf 12282159251)) (node (lf 103916399665309) (lf 927827290783072284) (lf 1044956067614490716) (lf 103916399665309)) (node (lf 68725718605909) (lf 1004421473286946824) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 945830694041583624) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 102265520914490) (lf 6936804525309719674918) (lf 1319067)) (node (lf 1035945575865442498) (lf 138546787287080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 12818677780) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 8560172030501967134728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79187223900077411688054791) (lf 3342701) (lf 8117450174931155845132) (lf 79187223900077411688054791)) (node (lf 12617859212) (lf 702640713149677584) (lf 7969876246530466807864) (lf 12617859212)) (node (lf 131405532684431) (lf 9298077849736501100602) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952553) (lf 105015709368376) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239495) (lf 1134996725959720976) (lf 891816085010481172) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 1116971880478933008) (lf 909834884653596740) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 1135043453861691476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 1044957723190165586) (lf 8389615707) (lf 8389615707))) (node (node (lf 972878685320429704) (lf 1080959579020197934) (lf 101162317971492) (lf 972878685320429704)) (node (lf 532543) (lf 864786790262095912) (lf 532543) (lf 532543)) (node (lf 139103053766861) (lf 122604942032908) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050817) (lf 1044909887320260616) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 1080971125838446656) (lf 7748515307749944885286) (lf 4362346525)) (node (lf 565257) (lf 95663954755630) (lf 565257) (lf 565257)) (node (lf 16577798375) (lf 111057050353700) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 8117540244724680163336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907719) (lf 3375485) (lf 8560280119092047478796) (lf 9731907719)) (node (lf 1581231) (lf 783705506442493968) (lf 945857084602859576) (lf 1581231)) (node (lf 794701) (lf 105559559405632) (lf 794701) (lf 794701)) (node (lf 68727597867093) (lf 909834883244310596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 963859940924637212) (lf 945864778902454292) (lf 9731956877)) (node (lf 16711622839) (lf 783712102706954268) (lf 909835984165224518) (lf 16711622839)) (node (lf 66526963769431) (lf 118760074371160) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889558125) (lf 120959097733212) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 117660831875158) (lf 107759924707364) (lf 1286173)) (node (lf 12953526433) (lf 100061195714600) (lf 12953526433) (lf 12953526433)) (node (lf 1827031) (lf 990896930777956364) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 7231889363602151653384) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 1135019269370642508) (lf 801734199945347114) (lf 1400995)) (node (lf 120410416455883) (lf 1135012671294242880) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 860285396503117862) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 891789696731086860) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 6789149493632830849036) (lf 1138823)) (node (lf 8486322024707295297670) (lf 117658683703382) (lf 7969822200036403380274) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 138550545711200) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126030764498567338) (lf 882798991828877354) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 42333143932939) (lf 10939531331) (lf 882796790993436692) (lf 42333143932939)) (node (lf 102816619585683) (lf 864770298930003984) (lf 891816087560699964) (lf 102816619585683)) (node (lf 120410953375891) (lf 8855419052257054507084) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 1004418178912763974) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678521843730) (lf 107215269134376) (lf 765703198936973348) (lf 1243039678521843730)) (node (lf 9224227824150620029082) (lf 864776895999770652) (lf 8560262143176444936274) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 882780300131205128) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 8559919828922833928200) (lf 2105595) (lf 2105595))) (node (node (lf 990895282853224602) (lf 1080971125167358006) (lf 7748398214159633039398) (lf 990895282853224602)) (node (lf 1026932878448541828) (lf 112156629106728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 122608834625556) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 7453331357280361742344) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 8560117989505461846028) (lf 2483134469)) (node (lf 58827831894059) (lf 1117024662070427760) (lf 7231970454783723536440) (lf 58827831894059)) (node (lf 990904631520952460) (lf 1116992771199860790) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 97864320016434) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537279629) (lf 918823943845543952) (lf 97864319909908) (lf 10537279629)) (node (lf 31339772796951) (lf 9150512881256066826256) (lf 103361878523964) (lf 31339772796951)) (node (lf 51133264076869) (lf 1135020364117311566) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456473) (lf 1044946171204460618) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429905047) (lf 107214464729134) (lf 1044928579017981988) (lf 14429905047)) (node (lf 139100906021021) (lf 85768350105628) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605853) (lf 1044909887320743944) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 74774038609928) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 1116994973108994106) (lf 8117396146029278461990) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1135026961187029032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 105014500835364) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 7969885227341442498568) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 7969885229540465754124) (lf 13355786375)) (node (lf 61026049810447) (lf 819734300642836496) (lf 882806689819557944) (lf 61026049810447)) (node (lf 1071978770998018190) (lf 981886979791339578) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 882808887433527356) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 107212853018652) (lf 990895278289027092) (lf 11745239183)) (node (lf 1515577) (lf 98966515810332) (lf 945863681672626244) (lf 1515577)) (node (lf 135804250415303) (lf 1117010363385905238) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 115456506323026) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 100067639058486) (lf 909830483788398628) (lf 6107144219)) (node (lf 1581247) (lf 105565196386344) (lf 1581247) (lf 1581247)) (node (lf 138553297944780) (lf 860285394758287372) (lf 138553297944780) (lf 138553297944780)) (node (lf 1157563659344281792) (lf 6789149491433807593480) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6510092321) (lf 112155823800355) (lf 8560181054193896308774) (lf 6510092321)) (node (lf 860249) (lf 864791196093382710) (lf 860249) (lf 860249)) (node (lf 16040911015) (lf 118760074313764) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 8560280116893024223240) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 1044912087149379596) (lf 2885787659)) (node (lf 16174669969) (lf 98965710864400) (lf 972878682367131704) (lf 16174669969)) (node (lf 6510190609) (lf 1080969471202164800) (lf 6510190609) (lf 6510190609)) (node (lf 13724918087124272316500) (lf 1004418178778546244) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805715085) (lf 107212853477404) (lf 972888576092618772) (lf 10805715085)) (node (lf 1116998273120780468) (lf 918833290499686428) (lf 8560262136579375169606) (lf 1116998273120780468)) (node (lf 8120901717) (lf 860264503768612872) (lf 8120901717) (lf 8120901717)) (node (lf 68726792364093) (lf 122610311397468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 131953476264048) (lf 945866977925742628) (lf 33537050976269)) (node (lf 565315) (lf 864793387331960872) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1044957718492545036) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 8560054936911655288840) (lf 3260685) (lf 3260685))) (node (node (lf 10773348921001831055364) (lf 113260637192270) (lf 8117396148228301717546) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 112162266415180) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 882796792805621798) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162439) (lf 990868890009632780) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4aa03c1e1029d3156372831e966731bc599832718a91ede3aa87b6a80b1d5c1bd5403871a129a3bbc8330eed500609982daa7ff4b2c22592d6a7fb07d42ed8218868b0d7c0f4834506f51dc606882648b9f173c33082c30b1e08543b8884886430d8419053fb86c21b9419053f982ce0682832c1f100fe091220ad065082a415c20b9078882b41949fc841520b54fe620d9065a0d241942169052a7ef4d9c3bc53f58e521c7c36853ef826a13aa9afc3830c264d7c9f7441d883a106497553f380824fb29f8c1b7038205429f7c1f1010a09129f6c5bb072d1fee41987faa7d7042402184bd27024fa69bb8120a7cf20cc3c853e58cae195439d53e38ffa1e4e3f28792a7c34f8426784b71fa94f867e784bd1fc54f7e2cd859d0de14f762c985950de14d462f29350a7b713f42be53d98c6a0d740688262a7af1d141b653d580fe0e729e9c5b90df618b29e8c5bd0c1e07c403f93af04864d9c3d153cfa76a1d4c39d53cd871215e42bb83bea7971b04362873aa793021412147cd90e61f329e3c1e7278b038408053c3a78608b41139126a78746e4111914a82b305642e085bd25e505668ba85b922ed05560aa81b902b14f0608b84aa85930d6c164485186ae214210dc1f500d209bc10d53bf811a100a9dec16902ca100a9ddc7e70f83220c3e053b9837a073c08053b7906e1e5e43d8796a76b1b8436f85aca76307d410d4405811a10129a8c1f526a14eb6371855b0e194e360af850ca4ff18d4103826488bb15e4073845ca4e70234203521f8fde20ee41e883a9ca30d6c170885183be0dc240ec6dd02c20c2a3dbc63f0e7506963378117054d068e0d181b703491ebe2c788510c5908062db82008eeb079c080476f8f4a171e43a877483ff16bc0ff927b0b8a454492b81ed008e080c0ff927b0b8a495c93e842303fe49ec93f87ab0ede1fec2e2925706fe454402385af0b8e0e5a3b5c4110c591b4e372873a8d9f1b4c39086ce8ed31d5438441ff83fe0f8c7c84763a7421e9a2e3c4d121951636118934a8b171e9c3b4877d0739161637c84330c590e7601a842b01de029a0ffd27f0b32165c2ca85911ca207fc00f802700fa0e742c285890b1a197432f9273243e454493e858b24da025c04691fd207600fc9cb87a30ec61ebc3db82450ed60c048de82ab044a0aec10a805524c20ef427284e305b5162e0ff927d24fe0e7432e92730b16162403e80270b5e165c2ca84a90a0e104432883f526b618a21ced27d22a207fc2f485c7103a0e729c5c62924f3163c428c84f10e6210240ec60d08224e2a1cec1ff24fe49b4046903b007e0e748de876b0f6e1d8c3d193968ed707fc936809723fa183c0f6807d003e16642c8824304b2086a1cec1ff011a40ec01f809723fa183c2f485c703da007c00b85af0b2e16442e6822526961e8c3b188410b1e0e0493083bb07f60e720ffd27f0b5e16642cb8593273a45440f683d524ae012c93e80312196010c9d68851237a17340ff87a30f521d8c3b5884110c64ecc93c881d070618342c74851a4fe4e742cc859722a20f5492b804b00624eb4865804324fa07b42d785930b2221449c6821b23fa096430782030f461ea43b1876b0f6e218c12193b3010a49e440ed26d086a20729d6c65d0cbe49cc08b921e90a34544865804324fe07b42d782010f521dac43187a70ed221441ea925724fa4ec420593b3275a49e29d9c6f9099e1a029d8c59707aa495c025839c903b207420341fd83da07f29d7c1ed007e080a9d6c43524da19449d5c60d0c514ea63078628a74f1bec2bf53a583c2054a9d1c7f7274321a442841ff83de16bc8a8822503fd4e7e1e19256a73b017c1e49260a7371bec340538d8b321644112938ca6f7213c314481d903a133c25e92790a1e49ca40ec81d10c64dec34086f924f14e663b588630d014e5e0f69380a72b1a8409f82d8a7270f5493d5391878249829c7c1ed04054e368de826704354e2e93e85c524f616bc2c8807d070619449c5862926b60fca9c5c02b003e112422583bb24c14e2600f801700f54e1e2df804509a20e5a1d1c43b07454e1633686ef05514e0e25e810902454e062e08202a6ff1a8409f84eaa6fb07640da857d0f3a220c41a537b8a0e143c93983850cba042424c537982464dde3d4878f90b21e3a402c80510e61de21cfc04d073d4dce0c08433015918be35f86c30e7518ae1c593728aff18bc2bf862aa6eb183420d862ca6e7187404b840488bb192c22e4711870e0e72387c70f0e3e1c429b8c06700614d8e003800126c51ec62bc845c8ee31dc43d848039066200a9b7c62926db193c2ff536b90e620129b4c38707451ffe3b187fea6cf21cc3db4005800a00043078242a6cb04d40e9484d8ed620723b2c76510991f463b587d090031d9440053638c1a0fca9b0c38707414d7e1f9935d901a1ef29adc80510e6213a406c76f10191f3e43987ae8f731f3c43487b88f1321743c45359827204f40185357827604dc0185355826204bc01853538dc605a4292535180d208729a7c57507ee11721b7c35706dd09a6047826904994d360b28169080d4d2e0f681fea693123c4f25347890611b4645534588ee11ec2318abaa687018403281d2a67f013499f5341a6824d0c01a80391fd54d0e9a08f25007e3c3a9a0c037007a010c788533f886e0e8a99ec1df06d9) (ReplayFast.packedGroup 6 0x51fe0af853f28fb1b5c2864c219842120c60e547b87ee149aa3cc5bd28ef517c3b1862ca8eb0fdc22e547387ee51c60b986ef0a4d51be0eb946d8e9e0dbaa35c75106dd51a60aa946782660bfaa32c255088d217e3f8885ea8c7016c03d423987be0f8411c54418c7a0992a1fc5db281d50f62ec8600a84721343fc450b8dae142aa04c1c902ad50064318836a7e703040ce53ed888e11041fb8562a7d7210c41a405b80b2016c0e953db80261e729ebc1b5108d4f26321845ea767190c32c483d8dae20f29c6cf25097a3d6a9c0c1170cde0aa29bec7010b721c0a139c36504e54dce2b6937ca6bf1a1ca1f533d86c650022e7c1ef0b9d39468eb9422911b1d249ed488b807a4dca444c5b92765221e2e0939a8b0b16e42c248858aea5102441c56f2879107620f841c910310c49f947b78dc21eda43dc08526bd1dc61ae877090f30d94a04487586ae4f5a439c1ed27d521a61bf93ec90bb184c9e4483d8ade4e32419c043270108060f6820090571d44728429183e60a420fdc1ed03f50dc61ab837084c70d74131424183e20902122c1f10489090e0f8824285970d6c165421583de0852132c35d04c909861ae826087e70e0c1f942c786b60b1a14ac1f305291fce1ab933c86db0d5c1b6436b86ae0daa1b4c35706d10e5e1bf8396892f0e1424b43af87020eba249c3850925126e1c2849a892b0e1424a450d8ade14323f8c7f30fe11f863f987e08f971fcc3e541b5907a06d23ccc83d0f311f9641e882a8f1720f43c547ad8fca1eb23c1c7e50f051f563f287d4802720cc0094831906620c240ac83310291e064198780903f20cc40f405790ba015a42dc85d10b51f1e42e87c68f6b21743da486390f621e2414c87b10511f7643d87dc9087220c421476d91061db2413c883104d1f6e44187da90b32164431482f90b220ba3f1c8590fc51f6642c87d8905b21a4416480990d220223bec8690ef9204643a88108f4321cc3d0476190e61d8240bc873102d1c76444871c9097223438e4849910a1c72423c88b0e392116443871c9087220438e45d39096174a2c7c8450b1d2106421858e8f4321042c7479f9092163a3cec8470b1d06d63d081b48ee71e7c0da476d8f3a06d202bc77300ad004e3b680128ecf1d9c00947618ec2004aa30c447080d080e0f685b904050c2e1ac830a861b0d64186450b8ade142a26ac57109a9135e2b884d6a68f11e49a343f187060fc21fac38307e90fbe1c183ee89330e1424c457d8ada15f2a26c1df289950e61b0943887430e1c1d0540586be5012a07c1f5281d0e8e1c383a2a7df15dc9f7541583ee505262ac36118a90d1617c834490a31d4442853bd87164ef29dfc38b277d4f0633793c0a4e70e2c939538786fe4e1aa2fc5bd275d4e160fc9384903b0d6440e4405871610121cfc387073d51762e29360a6a7156c9a9427586ca09d2230c57908c14cfe1c5933e8a4315d4290439b870e0e6a204c38b0811100e1c5840288030e2c200445b8af2116a22cc57908b1117e2bc845e85af0d8c16b42db86c60b6a16ec36305b9128e1c684a286470d84191431d86c20c7218dc361063508760fa821c843307d410c421f83ea087a134c1f704d10a8e0fc82a2854f07e415344ab871a12aa252c38d0949085e0fa8216877b0e241de44ef8aee13ba276c57709d913ae2bb84ea85ab0d8c16a42d986c60b62155c1f905550a960fc82a4855307e4154424d83ee09321dfc389077d0eee1c483ba876f0e241db43b987120ee2203c38b080d12a61c684a889cf15dc27344e98aee13a21bdc35f06f5516e321934e8a5315d429445258aea1492291c5750a45149e2ba8526a69b0e2c9a654538712514aa27c2f7289d50361c6940ca6ff15dc9bf41a583f206929cac363272951668a584d122b1086e2f2821aa8af428c855886da3d2131c8ee47b390da1eca412c83d10491f5e43687d6a3cb059c0cd50a1a14247923c8c8330f220492a2ad3e710c909ce39d827303a5514e03485e5077d1b7e0fc86e50dbe0aaaa28c59f004a4ec2a27c3630d2e04cc16c544d8ada1d442be51d7a3ae12bc26484c521d5512e1939448a3af475c25e84b921d9475e88284d125b1129e1c684a6a147475c8ec84d12145475e26484c5213d4286a2590a109a2475aa25c4bd0972427aa24c545282d511e0eb8327288b05740c45443897a4b6a96ec4d1097a4b72a20c17101b6074aa1fc7490ae250f424788271052220c43d883510464f6c0d384d48f371fcc3cd541783be505aa1ec1610dba123c285543b83ce053aa1cc6e506390e8602583a0a86f15dc28254358bb61802a19d2e3221e133499654318c8218fc2d6542f86c604cc16a542b907221ae436886a923315b40ec85450af9237e46f891f125e50ac48c542d9f4e3c7c0bf8f3ca8570c9ca0b5427a84e50ac0c181851e1d50ae79d817f1e3950a62ed85fca84f3cbc78b81811f49509620b843120d5508e87a92e709624b7aa10d11725da12ec992541f8e421ca438444a78cde129aa0ec1650166066aa0dc7550e15479685591e509764772a0cd0e5255e12ec94d44a7822e129aa0bc56d0ea215f490f836ea82b0e2c30e85ac874701341d1431f86c20c7aa09c1b70382053a3dfc7e50f7d50460df81cd029d503e02e821ca81b15d42bb84a2a817178c2ef873aa813091c18e429383e6)) (q (ReplayFast.packedGroup 6 0x563607e8d0587ae34126a5cd110446352c6a880fd1a09352e68880472aa207bc6a58d6f1b0e562eac488329a973444111958b01fa352aac5cd110446011caa8938f01fa562469755859ac656146cc5589897a04249f4558780a201d2ac2ce8f2b0a095472e55858086554473d938f0f5221649cd8e94ab07094470e539b897a19749cd5581850a17faabfc6a50c01022e1b08365011555ee1eb8d4a9a3b0f54aa88e7b070a34442e6822503de0d841b183651a3a0a8c15280271b32196c2d18043049a080470e87a30f42183c7474d1d9a2208940fe8d6306ca0d7c3d487a510b21d941f18d1d2af6193c07e8288aaf73a3c68885cd044a17d474a95511cf61aac32e8e45055a3974abd8d98aafb0d941af8288aaf712f444355798c1e161270bc1fd1a471d8c3144d119a46344439c87271c2e19641b2835f2aef030c144458b80fe162a3dcc3030f7134466888e172a3e1ce4393836506be4ee432c8288aaeb08642c882172ae700549b05571821204826fbc6ff1bed55be1818e1c9a4734446c78d22aadb168c126556b8212554476e5569820e04246e195511bb5381e03f80811c3a555473a4d239a22381c69155678eca17d261bc2e1186d52ae28784a29d531b2c744c6ab150d37f6a5585f49a7b0d841b18365042e0084155859d0431348e6fe8d231d123aa4a8f83c51a79022e045824c9cdf01fc0534d239cde348ca8f8d1c9a4737f41e1951f1a4539be6fe83d107ba39baaaac36106ca54ae30e80970499381e688836306ca381c2c88218a6eb10443144e179b1e344270ad3e70245383e30983f29c0f381c688409f8f461eac3b093e7013e048a706c81f0f55381e1b1836526d2005410b4e0580261eaa6fec36306ca1794034821e9b1f0d8c1b293fc9a2334446c74df78b7a4e3c3b193749beb007c0664dbf872e54943fe4d598f461eac3d3936b0f024e841f980a708ea18a2688cdf71c2e13446fe8d111c2a37d42c984cf1c1a54ac3d587812aaa383c3d393a1097a381c6df85c10ca218a4205842b0822356470295618a1e49ca688cdf71c2e13446fe839b1bee385c2688dfd074234442678e0d07463564a9587ab0f025582ab2c4d92ac7017c1de43f5810a184c1fa5561886a381470a955f81020e7262ec327065a31726fbcdf71b7e010c9f4952b9b7e010ca95938f1b7d55763288628aab70d2c0cd55598b3a1802aaac5c52aaa0e8c21a8d591c2a3814a908081073a34426fbc109020e381caa88df6aaaf010c090555589a237f4aa9c5c5073555461b083632a9f045c33782aaaa9b012c9b4554b84aa0ae2a9ec5c5073d37d6307953d1be955269d08626aa8f07ecaa2cafd014d1ee60008003048a1ee414a552f8cbe041ca9782e32a870484a2a867eaa830c9c5f7553f80fe02aaa9ec36106ca181c306824d012e3812a9dc60f20c92bf63be87a695f72bf457d8329160954e62c185f4aa6f010c9bbc12126ee4d2aa9ac4d92a6717641de553190b21ea2a97c2930fa64f9c090552d89e20542a95c5c11c2d54a6090878f0f524e3aa93c67f10cf219ca92c7ad271d52f607594bcaa472d941708bf2aa4317141d0551f86c60d94a8ec05d042d546e1ac86d91085537e0dd81c329bd2adea8d848508d62adaa8dcacd08de32d2334c66d0cd11c0e36c8702aa33010c0fd55178ec254563c68120aa27538c2045511838214a2a87c13502a15436048808708811dbe3b7934aa6e3074c08893708a4b05cc3778524a9b31d0ca6c40dd81b60374018550b82ca058ca84c07900ee00c2a83c15d2a0b1b641855503867a4feaa80c69f05b953fe347812d059553f62a5818aa9f7152c5db54f98a7e14e46694cc18906330259dc48308d62ceaa7bc5ed178153d695b904b03024382a79c5ed179553c609f84eea9df1a1c35b531582c6066a968c415083a4b4421893148223045408881d2a9db151c2a4852f169153ae2a385490a822d0aa74c167066e066aa73c36102ce074aa72c167064133062358cc0a9c7192c073845ea96f1f743f4546b867e52da62ac1df28d52afe36e948e8fbf1f7c56b846f19791f7e242846b157d18160b38c548c07180c2c8860483131f7c0c453858e524e1416c54e185aa1a6c15454df8196066aa6ec13f09d9536e09a84eca9b315f4a008700a9af0e341c58522a9ab059c0cf54d187ee5342a69c16d03a5534638f8723299f149ca66c1c30f611f7e3cc87dea997070c29354af86c252baa64d2b521ba134494954c780961c42a3dc6e328f553168e8822322d1530e0998152a98305cc18f54bf86de062c3cc87eea97b193c14454bb826a13baa4dc15d293552e60b181650061526e195949aa96f059c9fd54b58e421ca438654b38c5a4fe63c188568343032c9fc81a10e1a0594370824d04ad52c634c873aa95f1ba418f86698cd21ceaa56c63d04c552ae3b287a4a9534d3423054a7901a1e72a52c0410155528e30d824ca9431bb4190549f8f464e3aa4ec15d064e062aa42c32d2909526e36c830ca6cb15dc9b254998e8a0dbc381949790c61fa2a4ac04d0e2114360e4814e87d31b741f4850ca9274d5c16d54918dde14a2610c0bb016200c260ec13305b12a1e60e8c21090a2a1aa47c1610a1952360dd81c902a1522e2ed948980ba4ec2610c2851841521e2ed93b0a90b1d141b7548382d2149aa40c5e50779) (ReplayFast.packedGroup 6 0x16440198017002a042404f865d07c621cc7ac8f110b96208440b879310c23d6432e93830d0222240bb86f30ad23d522e5c385092e12642698507077a101c7a68f4f0b960204306841f13be0eac9ed4d938de605dc2b34d6fa73605fc43293e727052fe6166821c813f027c1f18f22813f027c1f18fe8813f04242c985af0b2200cc00b801507c63d6ca2f87a30f561e9c40b93e72742048c0bb81811fc6027c7c2808b0a0e101c2b38fcd0de6183420f862c813f04247ad945f0f564f9c09181811fc605fc7d581770f46205c0f6838517f20ab47cc822f013e0d342b38507092a134c1d583bd1f8d2fe62158bf89a97107c1f9409f813e2e7257cc591002a352c57c933b232641fc6afc10900662f3a57cc5930b2200cc00a8d5f23223f9483e81ed15f219740848033002e005424b849909a6141c1de840726124c6402980811add357e2d785911abd361e0f68af89adf07b408483852a2d357e4398f570cba04246af84971042205c3c9886127061a0444481770de615a48c64d5f90e6134c1de83cb22f535763c981209a97446488d90951e7a40046a58d5189a60ef41e590fa9a971974a2f87a30f56205c3c08497001a0e725e7d3e928bd2be670688328fc704d427447d18d4253c23ddc03f00723c623c8c24902de0c6a331c0430606041c12287bb26ce1f443d182950b024e3a198c5c3008e4d2a176c5c3008e4e3a041c08305da0cc2330c2930f9a1e8a198c2551ac50bb604187f704aa354440f8d5f06620bb46c3433189a2361a197c1d7297d0bb60238d1103de20cc08393e881170434332849881071fdc0418e5d008e170c9c787ab0ff639ac6b78d9709a239b2041c7f7103e06f40e280831ac6357c6a8819b008e170c9c787a30f561eb49f382b701150a4668881ef06c20d94148408b820e0dfc57c808b065e0c0c1768d5c865f34441b08ed285db34440f7836106ca0d7c1478327179e0a46107820d0f3e1d84303807d0499022e083811a81071fdc40f808b010505f615e82ec810736640218e2d19ea3a3c2de938f0f461eac3d487a726ce1f349f393a12b061f8c0838d110606183c04182910482081c3c84083820e34441aa83030c1e09041228295065e0cc4148862704ba096c04186610cc61d3c0be82c127ad022e15b808a97bb003414a479186c20d7c6a5811a81170d845ee87911b262fb4181808a8f23170c023836106be2fb45f98327271e1e443d54bdd97ba364c2688e409b87173468ec6510be92f765ee808b09a234726d0c7ab27ce046a68ec2511c55022e2e180471b2255540458da11b6e181c20b938f0f4e4e849e98dba97bb34441b0836306ca2f72438c7f110e11fde40f8dc31b92355468e82b71b161fdc2688df28fef371c6e48d1106c20d8c1b287f71b822f761818bcd979a398c5ee47f79b8e041c3fb4ed386ca2f34731c20716b9386e21c95608fab0a543ea879e9bb71d2c1b847f7aaaa022c6ea8ded0c0e105c2dd87f69adf108c4344d1d84aa355257cc36106c60d7c5ee8bdf064e2be25d6c4d90779207e5d6881f1be51fde022836106be0e5c3fe87f70f264e84091862d065a31261958c48903f2eb46f68bad2aa2376c68e8d551b92386c6c5836106c60aac0818021103e4e6c6b7481f897219741bf886110ca216440b849709a6398c40f8dec9cc734440f786070b36163c1de85d11b9d386e6f68e1b2ad2362a70dcd8b0b4655446ed84b90cba207c4328e1b0d01207e32e881e9c371bec6b7c2551b8d207e3fd881f08164e1a40fc4bb103e1fec24c93870a0e105c9398dd49a5f1cbc393870a9a3b2eb46e485bb1bd92eb65d685c31a0b16f47474bad9a3a56145d68d051b0e561468e8bad1a0a354402395511ade34440f7958a9a0b011caa88d1103de34146978ed32b163c12697c0472aa234bc3528ed91c3655ac73195289c3755442688d1103de20cc3d488590cfe197470d4ed99a2207bc76c93870ffa1eb44194ed9808e55441b2835f1cc60e5c3fb93a105120944785864f275238aa731c4bb1db934beaa88d2f0976134476e4e1b88463b62697c0471a5e386c731934b0f564f9c3fd938726ee05dc09253a386960ae29bbc40b06c20d8c72b954b0545398e70d804706c20d8cab5934b0f564f9c3fd8123072e05dc2058e571b4a0aaa72bc019004e033270dc0471a220d941af82210512395c128864f1c36108c3078db1872e4e8c3144d2f808e34bcab595289a5f55441b083631b62196c32e82ab0032040c01080471a2204843c7807b0f5234bc111934a9b63011caa8836306be0bfc15688731cc63b6444395310405352e1968b7e9a0b0d841b18db11a9636549bb82ab00320084aac814d1a0955660e581bd00f605429bbcd4b1b2a369436383d31b5136962ca95589a9755446d280471a22088412a8d9726961ea442c8dbb097219744438db6975b56145d6958d1aa12eb66888bad044203acac280472aa24d2c3d593e70eee561c6a5957b26ee12ec07e8d2ea6ef55ac688804704424ddaabdd55109a203f4ab88d2e9a973444023822126961eac9f395511ade042425d8120975b561402395511a962eb46b78d512b12361a5d6c0472aa256345d6957b2b120f5c6974badab1a011caa88bad1c9e562472d4badaaa2011c0e58735029a13ac5d68eed1d965626ac4934a975b131c5d684f51761))) (q (q (ReplayFast.packedGroup 6 0x332c247811d1d8207440df8e3d089611c42398ead158e3bd69f081009c7b15e46bfc4831961332e1d68ed71e1232b425e8db4995b15e42ba8cad19921cdc3928659199532ce1d68ed71e123c0c08e8ec10e5a1c942ba8ef50e1212d428486f919990eb66da811d1d8215dc2ba84a5281a00842ce8595279a3ab41d6844b1e123c0c08e8ec10e5a1c942bc830f1afe0e8c77a8709099e1be465943ad8aea15dc2528021281a16749e68ead0b2a00649b48f091b6a0e1c9e08e3d020e197c0f98f030b720474760860d07062adc405880d101221643ce8889075a3bd421d8d7f010200f43b353e18aee15e46cb4ccb88e2332a9c6c6cb286d04762bb8575023a3b5c2bc938d0812009c252538d823a3b5c2d1940c823b15d42bc811d1afe4efc781840b087210dc77a8e8d0b7612cc6da8109008a0e5c6aecd5d0ff94de62ba8b43199a14cc669411d823a36d27f1c5750af23f3604b861d081104767818fcd023a3a3478484bd1fc64dbe21a84029fc73c2404d872d0e4a06fc0e38ef5033a1c2437c8b42823b00f40848385097604744404fcd9e12060477a8177097a3f8c0c08ef502ee15d42b081811dea102c21a8fcd1d193f8e2ba86f30ac5100e2ba85790806100400b859326d13f362bb8575008a16fc9c387fd0ff21e4c42c81210d02040c084865b09563b5a7c0c5770aea35b27a7d4550d013cd606c94ac996f0b6c152411da7c6047255bccb70af215dc55b4cb7850a32da795c3d71d193ca6084865d27b53b662688f08996f3b642bc8577196e11ac66e4ed9890615dc2bc8cb508da337270ac74f06d536c6a4b87009adb0e349e04d5b9ada514c6ad4d9780be0ee26afcb431ab314c459e4d498dde05cc19048658b7636c2420c06929011dce2b685430cee2234a1586b68da71d64368458f8eaa1b4a108c5db17f1015e0258033091a485c20588410b1e3d6c02b93e1086a3fa47e685bd28be04ae040860d1ab1015e025858f1eb6210408492170066015c7e684351fd23f8c0c0886480af02042c7804b00663d6c02b85810b12485c205812b1fd108262ec83ba80af012c2c788410212485c205803304123f3404080571f5605fc05581230f1e1dfa02bc04b0b1e015c6af412b9ab2517a02bc04b0b1e08247e68d491a9a3d6c42080331fd216f4309808103da04241c2945f10ca4f443d1817b02f2205c3b087a10422125c09580d7075a015c3b942118c264d9c3b087a104222172104c04b0b1e3d6c0f688410212485c2058033002a0e1421a8fe91fc616f46cb8fab1c2a1de43c093670f564d2c1278f810c1e01fc12187a104b208242e48ed89c2b0604a9f8d5f849e3e02432d37928bd163e42084bd0cba042490b804b070a357c2e48e151eb216e443284971036213440b880910c222247aa84351e9e1834187858f089607bc7a685e51e85219625e865d0212012c019801509a63cac430886526d64f9c9c181811eaa10d47944f2b89a6012c0198015111204847aa878d086a4dac794cf4f061e112422583b91e9938560f680332b15357e420804b0066357c7ac81ed2b1535be429857e9abf16e442092170816012c01980151abe35bc70a8f55086a3d3c0408f29061e203c9b58783109e029c24386289c2b12f408481810b0a385442a4f298892112c1dd8f4c9adf00cc420804b1abe183c7a285b91ade093c7a44d5f897a357a420d2170816022c0258015070a3c947a081ed0b8219747958f3d1e5210d479f8f350c1a210479d830f0892112c1dd8f329e774dac427936e908318342e485d910823ccc404844b061d3ca60258f2b1e7a3d0432e8f25242e102c045804d070a3cec25a8f3f0df24e343078f29049e1c3ca1381a316854e3637c85c103da1ebc2c285c910a62164abf86789e57012c79f804b1e82485c0258f250cba17040f6840b070a19449c68f2b0c1a3cd421a8f3b26eb1be49ba857ea71b17042c193779e1e4dd642b93198f5a517a90bc08b073544663ac86c922031cc432c4f2ba4f23c3a782c17f270539b637185209b2f05fc9bc938e906707b4419439d8c3a101a045c04d0096005c00a85910b5e164c1cc85c501160e7425e8d971cda3fa49c68f2328be1e9c9d08f050b123c3e215955c9e0b517c3d393a10f46205c084809f1f9a101c283849b09a60ef476ec3c91f8d3b669d88f709da7099c9d84e6d802a005c1ce84bd07c6365a735c42b01de02b26cbc5912676464c83f8d971fcd398e040841f014d365ea2f87ab27ce1e8c0f6810900660e146cb91f300a21d8403f92170066093c95e817f0235365e00a93b104b2099c9e89216873b164c6cb91192236425479e900128be1e8c3d587812abe440420385072002205c32e8591073935463ac873a873b0e740068d510935365e2c883e31e7e3c947a08f0f28be1e9c3d293a10eca398c3288d969cc7089479393b104b2099c9e88f289b2f16bc2158d969c1b052c0a281d29b2f15fc31486772a71352e2af81690ad12be62af856913bf05a429445cb88260fca04fc60d0ca24dd2045c0330032005c57c809f07c6022a187c0810c1a352a045c5950b2616bc79f8f251e823c3c32e945f0f461eac3d49367102e1e0442c86810cfe221c37986f90d563cbc79d8f2d061e3cac0458507080e159c79a81770102107c055430f855a0aa4180830f2a763ca204fc5930b5e) (ReplayFast.packedGroup 6 0x45caaf2c7430a8615f2af1c54b065a487aaf0c1390951577e0e082dcabbb011c1cb55db88da31caaecc11303a5575e37f86fb250957560b9816b0951574e09f82daaba313fc33b86bcaa9355243d34005909e215c9b387ad000a4d2aad5c1132b55573e0eb95cd865a21d2ae5c8290fd12bf601f8afd1cdd572601f80a915fb2bf49a555c78d8e180aae2c72b0e461c2aae1c4d11b7d57066048a8508e6306a614c2e518512dee5cb82e316f556fe032821cab7b452c1eb8f46ab770bf430155b988761c42adbd38105b9567eacf9175084a4062adac5570e1156cead983e107a63d2aad9cf5307ae45c2ad8c069276131d663a846b18fd0db61b695af90e21aea3b9c6890ee556b603384e1077956ae18882a8ab4f452cad38f46ab5305340a084eca2fb3d6c1e2917cab4f0f148a655a5806e3d2a90fd44d243e1fca9f5c6dd27d502b634486ba815302b400080a8ab47017c10455a1887210123fac7f50d75567e211842b201d1066979931b08324202acec1e30335566e02f83baab33197c08382948247048cacbc00d01552fe62ca8591059a2fe401082aaa97f00e4a5f43f3897a0fca70bc5bd1c2d2f3e01f8bce8257104409555958c2a5182a81c1db2a05027e2de809eab0f089cac347738e7e1dca735c0351cd53c3e2d88f0ea9fb0764a7e54c385e2530a9afc4f726bd20b60ec882c9b7f170c6df53cd8a664f32ac9c03f26955646021934a8b1f0d842c74f05807a3c12ac7c5b1013d53e629994f887d305841f4488d8ada223293fc35d24fd32b62a78cac8f77011c3dd55078656541aa42c1d7290951ee2ab947a91030dfc440485d83e221723f9c7510fe5563607093c8868b1d5c1a253538aea4d4aac5c96d08d625eaac4d5892b1627041938906ab170ca419688e6ab1326944ed832b11d156161e483d522d9560e899908309a2449a795c4bd1e5555fe03f860f048555ee2878406a9bb1a84a6e556b8baa175c39d417d844205f2769c5db1da555362e2954c8ee713f43b94ab9957212142378cb895732b3c2358ab8aac3167c2cb85faa5f34be41f183c91f794be697c83cb1fa1557603383b89f7f3efc1eb83cb25853efe7df83c11f652af60e081b903392aee55e8abb08de121c65d4abb957a2aec2368ad4aab318542044abd890a120c2358abcaa731564254553180c6074a554d34515522abc2378c8a955312142358aa8956354c4242848308ee2ac2a98d53115aa11e45575531890e11ec651552d88de31caa94c46f1861540e1b493bb0ee13f0ea8195291f860f247db5529aa52540e1eb9502aa533f0c7d6552387820f54985550387c60f2c9634fc387aa0f047e154f187ba0f148ef54d39a2208941108e52a97f088c3b7c76f00e952b633482a8a52b15e407081d2905b14cc2be481b905a206a20dc41b085a105c950441ba52a106c947549d8ada15c466f54978c3a025c2ae855b080d520632385aca8ab025428b84069b7f011c6df54538e461cac38454378ea61b22442c1e7110a5424a06c57529a54fa60f180c127894f8e0f2837aa79b057c9bbc1d903153d3e0eb949c9e57010c1f94e618cbe0a4a711c5331585382617a81529abf357c59f4cb19962333c2398ac697c7548c5f14e0386e60bfa6fdc2472a050eb61e483ac9ab703bc22586511579344eab983b8875b0eb4689458d80721632659c2cd05fd07360df81cd2a590eb66598d5b27c20eb412a8e6099674f841d68e611ba616dc758824f1c46183c9bb43ada7c237ec6ad8dd3075a16742f485b7196537ee9f08e031bf301749e04cb39afe32cc021817f1a8336849c74cb38aee15d408181090956382233fc5f30cfd0eb61d68dd30bd235fc6a08df91f0238247a78dfb008608bc2db934b0f564f9c9e68cb30bd23caa9e6c109096204829c6c4bd0cfd35061d68e0300ba0734399828b1a820b6410e4d41875a380ca0794891ba635042db82591c0601741338e23271a356c9e0c04901fa01ea9c6c04300fe4e3c3d193670f9a090c2c4938c9e9f0eb47a74df98aee15e46fc53af821212f4090538d85760b34719810705253d3e701805d17f137e671994531bf138262bb85791c12514c74f4f2b8e4a1ccc9c64d1387c6344a726c5770af20eda689c5770af2349ca298d129bf715dc2bc8e4d28a637ea6adc5770af2356a784c04d26c13c0e1e683c31d053bd629f8ed78a963322760c32504ad3ab6225884f1d1b4dac187458d8b6e1632709c3df0239382e0ef875106e2487ca264db5879204726bfc11d1a830f246cf93e107c63422659c5770af2382ca298ea2995b15d429c854519392ade2db93ae8d671acc3fac86b1089124621c93be87e719747a7938287d71d9c404830e875b017c9e6411d875a3a3439b87250aee15d432c8cb3195a0fac08e8ed7094a5034010859d279a0f04756411d9e060eb4746811d1d82105c55b84911afe35041f987f510d201146da43f39e060eb474685bb023a3b0420b860d070615dc2bc936b07e6112c756945300be384c9e681ef1db317243d04d7f875a3caa1f5ccb3023a3b042bc83eb1afe32ba659c3ad1d1a3b646da43ad99660eb471ec72d0e4a15d421d855f0ac2332e0cc870a875b1cdc3928659075a3b5c55b8ccb091e047476081d1037e15e471e8caf199e112c23a8ead1dea2b1271ec7370e4a19641d68ed7156e)) (q (ReplayFast.packedGroup 6 0x131c256910aa3974acc8e5822522c550b6a1690a099474d1c2318ca2a85b50b41ea96a52d4d32ee1e083d52539118e9a3847708c632eab56c05d2cf95aae29e854919915aa604a851d02e92bde585820715ed5a9e99484bb22355a9625c84d12d4a0894884542da14245bca16822525ba4bc2b3bd6a52cee4262b52c4b909a2423ab51d2bd23a608948b55689a5e208948ee542da116427c11290f0a047408c807822520b1463e99b918f044a47ba5bbc2e316ed509ea13942d030a08c4b45542dacde50b4b49817f212a088c8534b8382be05745c14c27984e30fe17082e7187d31461938c509ed73dacb448231044647aa2efc5df04315a868db8f870446452262ccb39064e31625c3cb87172d47a685191e896eb2e8c5c682e316e95a7eb5091572d3e3d62b50d6a12d3e08847b756a19f2e088c8e1569f845a089c8985053882210ac2119052a0c710ac2089062a7ef4f549fb957ea25344a48f8919104463f92894d1291eb208947b75129846244a2b4ecf9107c649ea613cc8105ca309ab4dcb9516f20b8c5e1569983be07645724cd58be617c466a4e0f810a383ab4bc4b109864c92883c4c9098212bc883569589923cc27b5cf6b1eaa08947ef5693a02e088c8134aeb8a5a2baab48c22d04464712b47c22722655a3678982251e3d5a2e80b822b200d5a268c6822b22595a1e8c09093097a463ab36d0a1044659b2b42d355287544a6898822b2321432602880532251247e86190d30972432246fc8df125e077c48f568385720b3415b512fa25e59ec7ab8f4304523d1ab3dd67b045e08847b6567bacf63e52897d6830466089c116912ead075a04891822b22a95a06118822323813f2e20684231f9516d62dd85b5232159fe2db85bd0b864bbab3ec5df276159ee1128f5eacf359e426884bb24ed59e692f84bd24a94f6e02a81ef010a4f6a7d8cfb11e623cdc25c8f409f633ec426884bb1fa93ec67dd84bd1f6159de25d9186aceb3dfc1128f5cace72164b38c65d0d0159beb378fa71e9208947b0566facde459c1159124acdf088c11891ceacdb4284115919325ba42528b7d16f211612f48bb566b85ce0db25c3cb87064e2bbaa5fc051297d46f67c89151044646f2a5dd4bb0a0959a6a4a8fc2ac9b0c9cb26566796f62f1ab32cb9515da0c9c5c249efacca11dc24189eeaccb27ac23c8a3097772eec27c85011771598e32392732c455986b30847709062e82b30cbc108f22e7a654c5f30be232a2b2fd0f107ae3cf2b2ed65d045608c488f565da27e088c8d15641ac823ddc1ea8f7eac830f8cb20565bacb63e9c1ea8f9aacb70f8c1eb9296ac4f07e4b1356358cde58d2aa3c07f2a8d59660218f30acaf16f49a554b38c1e01fca5980a6acab16ec0ac5653864e26e2b28c4b91b7d58feb1f8479090631aab27c533191d59360ae832eac97053c0aa81350a0959261ea83c924a121c63a5887106e1591e08884a4abb7441c25c90ee98eb31d424195daac3f1a1cb0f56458d120b1ab21cca30722333ab20c3d7241558fe636847718fd58f639187310d95217e3a7865310be51b2631c1b90392040258bcc6306520cb458b4c6398c60c9c5a74cc181861102633ccc119d611b465e4b1b98ce0ca41968b1a98cf2d541938c66abd757ac15c52d186a24eb230bca4d154d023e39c87370c2e0934643808f03a506b60d6830a883b19dc27e854329b1105620a92d1083a10cc21792d4ac7711ac53e487190e21ae23eec7dd2a0d2a4e9c087d0949f015410a4a4d949a293c1958a92ac531d2cb14563980920332424c53510912936194832d149958de19a8320ac4f589c0185635822e12a2af5c3352bd54fae14b93eb063d58ce34482e306d92a261a695c494932a241968a4880d70ecc0354ac188d62b02b18d52d154158be7a983cb22f158b600d8029019937d600a8df49c2f183c70b561dac3a11ac23b89dcabe31cac39895f0ac57424401f8ffcac531cfc641539fa4c24e7c93d56278e721cdc08795d8990f024c6434c4b9642312c1958c8296270ca458956258c464ce21dfc5dd077d588e070845aac431d243a58c7e86db1d2c1b64c878c2e0932626c5dd076d19362c8864c9647321c591832b18994bf697e932d07a23f5a326c5930c99587e3448c38ac3b27b42318a00ac37154c29f8c9cac334c141e292e88113022404381d2ac2f005400b80e894cf29ac2358a66ac2b018c1dd56138a922e725ddcbc309ea2eeaad4d59b2b51584634395feac1f16ac25453eb83820b6262fc56d27d620b236bc6d718bd2ff62a3853117f914961c68525145d4ede2a593b729f958360ee8772ac1707e416e56098baa17fab03c02307750a66178829890eb075c196887510e257e2a60c59d0b461932424c57307d21b74424429d853a5302b02d51b0fcd580e16c82d702764ec2b00c1f503f20b5aa15d42b0d7157fea8d86d9065621dc3804849905221220c4d507065605740c455fd8fde1e64a2355fb8baa17eaa40c649290157e639f86770d6d1c4e27584e7027a0eea35ec2e301590a6614c8c1c8d731af438986b8abef0ca436c95f58cee1c02af9c1d9149d578627695e109cd57c629481c109dd57bea7891daaa47548c97883c92595520e2ad9482abdb009c01080e889ab04fc16e412d825a13529dbd3b70af957ae15582b4abd3017c22d55e78782) (q (ReplayFast.packedGroup 6 0x205c430848b0332366c9cd8e5e891702342c995a11c3639f4939851704a620843c98cf5092a122c06687ff83ce4a5224ac5990b2e4d54245cd9b00664eba129c65d0ade15c424d81091b3500264348e911b9616bc24a8e71078e0f2c7408d1f10361e8c3d587a70ffe1e0440a93a1001235942458487275215fc70f86fb04a6397a245c5730ae215b4245864f01fa180c2818acc80130f2c68f85730ae200fc6c48e6f014e387c00483af0ba237fc02e8ed29b1315cc2b884870c524ea42c18e1f075e013c02a8ed31bfd206e6e588331b3515562b785710cba12d42aa881b092515562b7856d0df212d42aa449590d2372c6c48e7d1b3612f46c384949d1b02340184d8990d236246cd4e2f890e4ea26c4c8691b9620cc4348e911b123a04264856f0ada1eac71788311dfa3a12717c8691b96010c7488d891d0213242c883e11a3e558cad18cf50b2a164c2d787a30f561ea43d3936b0f0221649d08dbd1cee114c70d8d651d1a1bec72f8e972a4e1ab45e78e47020e38bc15695ab028e4d9274bc8691d2216bc2c48629090e39bc1278e1e9d1b1a042c494769b1316542c88ede90d30f5c1e983c11b123a5c4348de11d1a4e1c6d54e8d8ffa1eb44198daa90d316542c88e8d1a1a349402388691a623b7e26c83bd1d670084a0148698ade15c44344e8d9d663b7c6e848698972197474688689dbf3b7c6df4efd8df2155276fc4d11b393ace2c8956309b23acc6ee8edf1ddf13446d34edf808e1644ab184d910d21ff4764c7ad1066369a759c5af0ade15c425c865d092621343fc8397270e011c6c64e978b5e16442b785711d5e37bc6a28ee92ac6011c26c8edb097219741cb8e8da846124a6c4c5990b2e164c2c8840b084a1084211840d1b063be467e8eaf1a8a3ba476295a108a6012402f95ad24e602340188149281920464088d891d2d204640884231e193626408840b1e1a10aca4a8d88810f021c04687b09b7b15cc2b7860d07dd3536117959087e302041f848119b7a204474b804507ae0f541e983c11a9a3c1c7778eb30bb2558c26c8edf0976125442687f9072e16bc40cc5030c0120466de85731d1a35341f183cb07c200dc7838eb31dde17142ec9361002a01341de8d8909b203bc76f8811092a12dcaa98efd086a3c344028ec8902317142b9856d103220449b6848a9d1b36f40258f0d1d1a3624b8a8eef26c216442e28f0707921944759805f2ac6136476f9719109a204ab8ace8d1b12012c78685730ade15b41ef83c71e0e3acc2e2954d2e2a10dc764860d07de201c408848b01d65b12b8cc495096e1c4421d8efc9d1b36f40258f0d0ae615bc2b8952126c21c44783859107920f7c3288eb31dde017cab184d91dbe0424409884d092a126c25b85891dfa3c3c21a884f1d1a3b22409c5730ada204c24580eb00f512562b7857102121252b8bd36b109e563ab8ac64f2d615c4e2ae96c0ae23144c25484a50d32536aacbd3e70f02565c08d56e98a065ba2b87d52b0f615c361b186970e750e7604b839cae0f01a4b83570b869e1c3ab84c5f90bee16b29a1d343043d0fce0c083f2ae0f17941dd57058d3a13b2b81c59b0b261802b80c6690549549e2e09526adff26144b996fd8cee2a1a333c66b0cce1ceab7dc6990e7619ac27756f98bb6087230ed2730dda1874190544181b25102b7bc6930d2216b2b7ac2fb0c055bce17b933c900b398c402830eade30d0c9f156ef8ea61c22b76c029080d5baeb2a86269c8b026c0414d619ac2109472244e589ca019c1de56e98d2a13b2b73c32d065d5b96026945cadc70edc62696e18bc21ceab6fd56b0bf52db62f68b6cadbb07d413a56db8036008c03d55c1ab82121c2368a7cadb3018c1dc56d783b60dbab6ac34b03455b4e099814e9b43010c6d0934a90e3076c43856d18b225b1c22c56cf8c6a210ab66c5ed0d755a9eb5392f0ac0f1684b0356cb80f6016402f845ead930edcb63c3bd00c61ec2b62c05f00f55b0e5da85ed176556bead78370ad830d44387559d817e5672b5fc61908010b261a182f927c506b63f587e70fae1f6c0d682c8ad7b07a41bd55b78e561c7c32c5405827e53749bf86052b6d0d260f4834928095aee2ae8acf08fa2ab2b5cc34d0e1d5ade2fc85f727695ad609982dcad670eb408e41258b8612ec0849536823f0494001811ead6317642ff564983da088c0288e059c0a07ea571c32915c5312e5728b9b06562dfa5a9c32916a52c5e58b8c4aac532ef45e2853f15d92bae2a28aeaac43592492d83c124c93cae2e08f2aab0f00dcac3539b8b724e6a9afc52d26bd16d62e185b4aba71d24b1455b18e8e588214ec6ef0539520e2de959285331a6c14c53718dc6520a79dc6a12ba518162f295b0867f0cfc3024c6f8b7a3cea611c38926e11f560f987d4834315740d04b7596ea30bc6118c6e985f0b841738c2e98470b9461151e7ac920f4c92d5069a0d208bc114912aa0d3462411091e6a0a7414c8345041a082108c2159034a08349742129040ad5f1d242be52538822494a9a3c229045e44b28e2d1c5044a45628dfd1bf250208948a952d58baa17142ff4c6d83ee095a11bc2370f661faa5c0cb8115cd314e6368c53064e2cc25c0cb81064e2e32834d0690826109496a5069a0b610348344ca3a3a245a411292ba991b328c9a3846308d63232b52ce5123ae) (ReplayFast.packedGroup 6 0x39c4a71845f1bfe0f2c5ed81c91a3e081c277814d187658d49ca45ebabf617ec2ec845e892b5ac4b04845e8917094c24984950916025420488110ade15b466484d1097217ac26c8da68bd7070c22f864307e200242f5449584a620442b7856d092a2054664449580120fc412985730ade15b465c81bb09b2117c391872b0c86204466484d1092917ae1e096091d5512560de856b0a065b7c6d9448b84a6122c26c88110ade15b466484d107823672245c8110b7e094c2498495081610e42f584b9091621343fc9387072e01046a945eb84a620442b7856d1b4e134466444958ade49cc2038091092a369c6b884d1084a323a24ac5bf0972122c42687f9092a10940208396892b15ac67981d309c20f046b5440587ae33c2129c811092a143c40a881107e21254418856d1922108c67e8f010ada125440888311922108c2878edb00120e2c249856d14221ffc24a8811106232442118405091620843c982530ad205dc6dc80452705094e2b68c91084a108c6c1848b102e218432e85bf0a1e15ac37993530cf21a941eb94bb1a8a04d412944059022124c24a88310a1e15cc2b684050bd610946b884b9195d20c628785730ada0fdc657881589a212e46d344958a1e20442b9856d092a10d41fb8e7d10d232ba405d56b0b59125624a850f001220441cd8cc2892b145c24a47ff8bae1a642d64495801215b46488573195e0e6c09a8cf508f61ffc562449389260ff41ff8517092a17ac215842300124d141cd81e719ea359407b93648bd715cc2b68c8a892b0fc40048f0107363a441e083d71d5e568c6a244938bd6124c004839b1d2220442b7856d199213446dc44938bd60024249839b092917ae2b9856f0ada0fe465c44958ade15b464e855f0ac2108c21584812d7602fc6b244938c3200242b9856f0ada338c65c83f9193a108c215839b1aca157c2b0875519950fc6408856f0ada17a41f8865107aa202c6988493092a17ac2058411085639dc6b2881510622eb49a283ff08f62b3a5d6c4e119ea15acad0927308a6145c0e9819504a62eb2418ce771062568422885710ada331466e94770cb219dc3aa8ce0906315cc2b8856d105e0ffc65a482f8ade15c42b68cd8902b0f541f180fd1a3d189613386048bd7125440883f107aa372c1ea86510b66366c41987a727424ea42bf8e1f0df6093c72f449589260fc440885b300120e841d1839b26c210d4019849507c634ac6838d0d025620ca249c3f10012189469c8625092600241d085ea89270f8c00488110926133c1d08d06892720441f886510df2124c4178d6e8c4b34c4405881107e20f5432885b30ae215b474284270aaa1be473e862509b239dc1f18d1f102a20c464c4d398816109c2159369009a35e2698c3d500120f241f18e711a2f0e84692480b87be0f5474080091015340637c857e87e30fc41ea8e90998721a473e4bad87c6347a418c56f0ae213646cb83f71985204e40a8e84901b1304742480b87c60e8469a45eb87c634e224ac3e31a010fc600483a107c63512045cdad09923b82007c4c1099e36aa004c8110b2200242e2800f1e020f241f183df1d5e351477495651db6531c6f785c51e0216bc205808b1df210ec21a8d831d8a00fc1f8880f0f5a36240a68e588117197425a848b1042205c3d68861092a36e2007c5c50b2215bc2b6800f1bd6022c77283e1078e34fc755959b101617ac21a83f71de61304664480b9dca0f8474b408b801e17142ca880b101a3b540458710901b1c44a6380191a7e500c1e584d91d55202e2e2800f1bd6102c2f584351de6391c3d58831092619fe2678db28bd7102c75f8dbd101e1eb4723409f897a36ca007c5af07920f8c1ef867f013e022c388840b001e375c4398da2801f19741c2856f0ae218346de880f101620343d6884d0916126c25e800f00061e742f596571b19027e2c88813175a102c68b8d311b7a4dac427809e9a6334ac75c95651d3918963068dbd26b6189268bc40b1d6e5c5c6de4bad8b222eb233fc3df07c60f242c895271e0e19fc5d6c711298e00546928d35175a34c233fc591102616541cc84350cfd204e6868dd11bc255946ee467f88161944409888907ee19fc32f8d172ac652747648ecd2c6a38da68bcd312c6a345a444c3b72b3634d426c8d30902735ac9ba8ea48cff204c69a867f1a61204e328805f2ac6527476488131b5621644444ec98df2194426c857f1d92215aa4ececf09b23b82783c65107c60f242cc85970b2215bc2b8865d01165274388840b086a34e4752805f2b36204c1fd884d1e0e00c2a93c437292912560218494a93b109c2aa54778ae615c42b68cb5293a508e321940d8eb219629b6c7590d2a1b22786c6432d953c1e081849a9dfb012cb624edf88a6585274bd4c71a7d391e4198db29b1308bc9a54869897a366a40dc17f2b2d20562678d9a80130024408467f89b2128a1f8c5730ade0fc2249c56f0ada3bf2245c56f0ae2197424940098b22002424583d707aa0f4c1e08d3f1dca3aacab184d91daa15c432e856f0972124c41087931b660114ab8448b8012164474583c907c60f7c7388d1f1d02558c26c848b1cf9125633f8200891715b40a685031b36391c25e86ab19a1094e024927308a6023428b81d301f60332004c59310d23a44004840b0856109c2088d651d0a39dc70d8e7d04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x122c22f873129b5122e2b6856f144e15cc65c857119b2018c00481c901c25c142768acf0e621a6423d84590b5a0fe464e4253869e1582031c5730ade15c42b6825300c6336465c848b09b21164b118643159e121c671448b84a615cc2b7856d00c632e4513857119b228a43fc8009102215ac0d584df076213843d881c30376073c0708acf090e338c291848b276a2062291c56f0ada148c9b0804d03360d2c60b45238a463bbc73e4523897221a204fc09f1da913862b680630ade094c2b88cd90ae632e40d583b108ba1fe4004864319c611e42438c9d159e13845a293e9074252245de96b1285913862b7856d00c61fe4408817709162a2460b448b8ade15b45a28ce70ac6154441841ab88b2116c39880bd839213ba031c1ab04a600242b8856d00c602f41c684e10916338451c8812891706ac1298063017a1384321838d0012148c38d8557091627bc409452384a606ac03180bd09c2190c32480090ae215b426c83bd19ba005423c93611932155c21e44e18ae215b43d884590386038426c8acd19c211eca3d8c98817b018c0d58253001215b43ff8555071202f43d88679038628e422bc6e30a5102f6129872b0a52277c0d580630ffe155422b873907661384291856d109a11e424388610aae2b6451c80bc90c315b42b48a8917fd213612981ab0c86018c29187f9001220442b68ced0aae0e6cb218cc28fff148c2b8856d19c21b8c2ab85291932070c23c87b10c863372031c1ab04a615c42b680630ffe141460a82fb109a1cac32486430a5233740e081c3090e116c5669563287521363d884590386039429483bd0e521c7c2ec86ca8fff094c031881100121fe40d586770ada15541c487ff13fe19e23ffc0090ff206ac408867707e2094c3ff80630aaa1cac4ef88610de615a429484570e720ecc270856d090e213405e89ff8a0628d205ec16d02e206dc1c48031017a22149e248618c8615b42818cea909b15b42818ad680c7204400483f104a61fe40d587ff0de615b41c6806309b2127422c96230c86520446684871461018e2b8856d182a018c417c4592c46190c566848719b9018e2b685710a0a129ca278c3905f6210403185d91c76395415e8e1080c7141417d85710ada287c289856b2aca13941de9407002a007c03185690f62516c39c8cdd1846121c0f38acc8fff15c42b684050a460e3438d84d90bb2287c2828c152aca125417d94130a4d1c6e22c845b0e56532a291c5210a461caca6641ab8ae615b42b88cb510221fe40d58cbf0cee140c65e467f8256517a231c173292106ae2b9856d140227fc2b88cb504a60fc4004856b0dc606ac2ab8c8b0e3614a41cd81c50cfe140c23193e52e061ffa38dc5730ada00241f882530ff206ac2ab86e30ae232d426d849d0ae615b46458a0113fe15ac1cd846307221d54a188cf50e7506ae2b6857326e215c465a84f10e3606aca388503197a301c1a28c7318b20db41738ba88ff315bc2b68cc90ae615b4657800904a61fe42b6882f08b20e245088678905f190c39587310012094c3fc856d1422284c667948108f2121c24e8c91158a57c4294867101c20ecc0db81712c4e02f49e2882187421102409c49d29011fe62b8856d198919fe75f840d1d1519e622c87b109b20ec40e184950a511556af88458892b1b9c37585ac8927190c3d842538926094c1f888110ada125477985551d1610842658c908aab12541f880090cf2094c1f884951de6124c408856d085219fc6484495892600241cd87f9092a15b424982531022324441084cb1b5912564088253092612543fc85730ada322c2b78c9d1d0a3a4437c8555194e39f437194530e1213643aa845f1017038455847f989261fe421084270852360ca9e8e908ff3124c004839b04a63a142118ef88cf34cfc6be44958ada15c466284931932094c004881107360e4440944938ae615c424a84930cf1125641787f90cf20fdc1fe8253001220442b9856b0ada27fc65e86c3195e125467c880b10633b3c25e8dac90170e2c40544958ae615b433c83f70ff232f4657882f0d8627fc1fe838b001220442b584cb096a133c24a8cf51cfa202e28d849d101520be33c83f704a60fc441788108ff319e41fb825307e220443fc882f8ae615b42028cae904313442678e848ff319e42b6857307ee1a9412988110ff232fc37187690c0520663aa873a8ff315b41fb85730cee32ba33cc56f0ada33242b6856f102219e46728c170cee339c12984f107e20d143fc8c7c902b038422f47f98ada15bc38d81ab0e1e0c94b358bbc8cf3140c41744958742341c6d383cb09b23672202c67f1de5094e2b785710ada094c2028cd90ae615c4249c56d07ee32d2202c253080a122e2b985710ada326465a847908f63374ac68acc880b094c2b8856d1932094c1c585730ae215b42458515092632d42288405092a11e466e44958ae215b450f80090ad61414b7b8d50880b0fc40048727092a0e6cab1840519e912562b585d90bc233ec39d44938b360ffc1db448b84a615bc2b8847908f6336c1428aca84a700242b7856d0926094c245849524e6101c00b93691aca32742158e90892b10d424583f11d16094c00485730ade15b433c8cb919c6121c56780e1092919e6245843504a6124c1c583f11d1600242b9856f0ada289c65c87ff0c862ef440c85d90bb6) (ReplayFast.packedGroup 6 0x38b4aa7881f1cf600fc5e68d991d2a1eac9f38f04852b0a546e48bcd007e020a5e6cdc91a0a4e3a14ac7a3052a4d9c8328082852b1e8c3e68589052a041c6cc41799a220d841b18365179a32e46e48cb51ac600fc0bc4cb584a2095465a41799d2a32e46cc81070106372467a8d1106c20d541af85c10cbe20cc3d187ab0f521e9c9b387cd27ce21649d0829305860b0408d817702fe05ec0bc8e5d049e0d4c70e8e8f0de60c1c307957f2dd619ec12e825b0e8e4f5a65ccdc906c20d8c7168e952a9e39ec4398d98996b55bc72e4c8b83de0144a8b40ab807a05fc0554c7d8b7a348ca414c478656311a210c425084241e2639c60f0c5930ee5958c970a9632421d6c3ad1bcd308e9fc953e97b707c403f8760875b0eb408e8bdb1d4e4f841f18d3a97b70eb46da4bad8aee15e40b8458b8bb617fa1d6c3ad18465b9474343ad875a308c74343ad8b1634ec1d68bdb2a9a110c2c58d3b1af600fc1d68bdb2a9a102c7f18e291df616f4a2f807f0af21eac3d387812742029c9d480eb0c9e2aea1d6c58b1a7630ec74393e11d4e0eb4aa68db4875b35ec1d68ebd1df6520c3d393a11fc638a430785bd0af2102c3148afd08ea12245d443ad875a170477f43ad9af602042c58d3b18763a1c9f08ea7070200fc0f6934b0f5636bc5d6801300aa0eb4a90811c987735ec01f85c326961eac3fd8c3b1dfe13446d74c3b91023bea2c5cd7b1876162c75e4c6f81de2bf22c5cfe31c523bec2c5945e98b309649fb4c3b87ce01b40e881bf0af204042218aa8984715e41ea83c107ae047475395a31a752eb6084810717592f6e08e822507592eb671c8f811da12b2e08484bd0cba12624ffc9ff217e12e485e49ff89a212ec91a49ef886e013406648898c0a039cb8348758a960764a6c48298a6e220a411c829104505c62ec83b680c705c4031486980923a32430c135109b07840a8483182d207840ce480b90161ec2417cb4b090e295a250c45909421ec205ec0bd08bd20661288d48902721acafc481185c621d23ffc17308c6129c3ff480d82e61ffe377831e8ff30bf4b5e46798fe20dba2b5c5d92ac5148e4f5847b1199127642793a888f3012422043f18c920ec422f416d887249ca04fc0fd087d022e17e828880c705b4018400f85f60552004c0630012003c3fc83a101160f1c1f08d2481173a841e58d34801f003c03183f100121764772808b07c2148a007c56d0ae6003c2b88cb500c6002440883bb002a027c3898695197a15b42b98caf26c213fc76684b91d01027e1dd80152b36018c004848d26c219e444483d71d01003e04f800f08f212741c68063001215ac3fc839b26c20fdc00d948108b11fe63fc8e8107823a823fcc3c707a639c22b5c09f001e11e424e838d00c60024408856d076215ac1fb83ff0a1e0e6c2d689eb14220e444068e808ad711e41d8809f001e12741c6806307e200242b9856f0ad60e6c1d093610816006c2d686070ffe0f847728eb91bc21fe477447ff8ae615bc6958d3f1a1a35143fccc6f07dd15ae23c83b1013e138c007838d0012022c3ff83d30cf21a643d880e10bfe33d42b587f88fff022c23c83b1013e138c007838d00c600242b58cf71d020f5c69a86990f6203842ff87f98c021ede3ac873b2db6125234cc6432c1111e6007806308f20fdc3ff87b701161764ab186988f6f003c23c83f70ffe018c1f880090f6e3b942ec87f88fff15c42b6882e8f6f00241e383e11a2e0fc400487b70ff355cc1de47b78bb2148e1d08d3e88f315c42b68478813f003c2b8856d0a46027c1fb8479993211e423d8cdd050a2b3234cc6791d020f5c69a467987c20f4c68f409f8ae215b4291800f07e2002440886790a52070c3d88643198a582404f4679801e15c42b68523143e28841f8800910221cac24a84590bb2027c6624523801e018c27085230e621cac228951109d5148e09a806309c20ec41c4800f001213ac394869909421ec41ff83f70b5a006c9b4808b00c613841d8800909d61a5430044a18386114c294400f80c600242b9856f0ae215b40078cd9197213841d884a10a461edc27580e10e421a5456784870cf11286031800f09411ede2b6856f00c6003c2b88cd90ae632e427083b1144e28a400487b10a4613ac39086990d2a16b41fc8c9d08f219e667185558c021962291c56f0ada15c409a8cd889c313a427381c90e62117a250c56f0ada15c466c873127dd122eb7685ac8117018c1f8808a880b190cb5b873a81173b941e98e8a801f018c00488110ae615bc2b8856d19b232e424583b30762138c27084050376073c07080e308a62b3c23d8487193a338c2aa800f003212a42b7856b0ada148c333875919c9003e2b6856f144e15c466c838d0ad600c425085ad1992003c3db808b0882032c2b14555a6c215bc2b6857119b2012ca8744058ade15b403180091022101464e8cc907220e6c74084c91b3510162b9856f0ada32e427087b10ae2336424584e30762289c1c6806307e20024408856b07f216b43358cc9080a17fc2918ce50eb21cecb868bbd06ca344461d820717b5148e2b7856d199215ac33b84ff19ce33dc3aa8666880b10147728435098a3a2a270c56f0ada15c466c848b09c615cc65c806307e200243918643199258242b7856d0d923b9427f8ce4891715b42b78573197215c466c838d00c6)) (q (ReplayFast.packedGroup 6 0x1f8e27887e3144213ec5054eab91fe15744f64ea7865222f2752c481119d3a8650a848911893a76244847f1c5a27c23f1c389071a1f8a74bd4b72a0d3a560e3873a90a725843e8897685af1a5c16b449d807a54ba24cd67310a50eae9b3849c87530ea41c483ab07db0f041ea92fe875739d401285970b3e007474a43a99caa0e1c1be838925860e2c967838d25b245c497390ed0cba17040f68043106604243d187ad102e125c24c83a907561e7c1f687609d2b560403d4e9180f639d2747d171078245e2746c92f1d1711ac4924d9d850622f26cdcd9d1b353a1e061843e9d0b142422289e89d030a0403d4e7d807216f4691934a9cf71d0c9db4e778c1a105c3144e75870e0e247df4e7184f639b6a288be69ccb18d43198e5f928e372c4ee4e5d8e521c7c3664e598ea61b32527c5d1149d39561c3838d23ae4b9c723d11309764c824e9c7290e15272603d8fc2917b274c45e83890716588c23589c89c770e1c2ae80c1088d38e62ab8de093af0e241c59622917b275c45e445787160e3422b49d793ae274a71bc4f12d49275e244847313ae38b44e44e3581821102716c389071636ba6ebc2791bad38a6168821c8ae715b42b98a009c4b5a2c11896929c3f266c3e88a209c3b1f444c64ba387162e8a703c1b706f537fe2a2852d114e36e44654def9bde28dc3a68a3e9bdf1d1c3a48a329bd7282451d846513ed379e8948f6b0dfe59ba6ebc2771bad37861c5838d1cd9377e23f8469140137766ee85510a96284a6eec8f50a8623fa6ebc27b1b9627244eb84751179374619587029b97192c1c4838b01ce11826e4c38d09f613fc2798a371b7b34145104445819611126dcc16929ad36d62a68535145d36ce1e892c49b5723d40d18da90386284c6d580bf118936ae6d5847313f136ae1c4838b08c2190c50a847d1b5536be32184589b5b26543e88a0a9b57032c4f14da983c2067a6d3c66b094535ae6b58b9e9b470784a734d9d865a2bea6cdd54115f536662a88b2e9b1b36345e184ff1761363628084fb1769360e194841c9afb34149c0944e95d72bacb144d7b8e76146c6794d79a19e496c25d92749ae714046074d71867647926b7cd6505b535ae57395e3174935962f086a12ac5358e17a942e9abb0ca43814b3d8a5e15242a08b3c9aa702542044d518bc21a54ab14d458a8e15045db4c6588d6306a5a9d5e3148d2c8e287856296332c8c5a98b19065a31925a9c32716a534fe1a582b69a77135408b937e9a731cc439186d08b6b59fc2da91750b6245ca69ad4c91a6734cc86a84c521c934ce26384c9253504e609c84ea9a634954257925e898343d426090ee9a5f34bc88884c5223934be26384d1266524e649c8d2f20f934ae2118d2a9a5f24e421190589a5710449694d258d2a13aa68fd0f109924bc268bc081014d297e53182e314bd34365ca82e316f12f761818bdd04890efe32183be9a0f485c3884d05826a1a5428184ea99f7176c67d4bdf85ca2f7a202c753080933f642094e299f704ccadf44d58d42135267cc50f2c6933de30c8515080d33ce33384a88bf716742ca85fa97df143c2544be78d2e5bca5e8c68709f25b32549c32728dd260e0ae832b03151fe632183b308bd1d6e3ad87f890cf2a4c9ca4291852233cc73242919b52219c1b0836306ca3bb46ef80430b8233dc9c787a30f521eb442c8ee70df64e6c5f7898317ce2f4476595511c6a041c32f8303052133de1928d2e85230a44712486799ee38d40e581bd10ce3994156815290cf3bb467b8e352aa23b2c77386fb1b52377c32e84bd0b82010c433868099ef33cc14582b699e709546b98ddf1b52010c1b2835f1dce517c2de87ab0f4e1e049d0824f1c4a01fc679840b275252f40534cf39bbe09546b9945f0f4e4e843d587810c1e33cc7878ee299e733cc008954d27aa34ca679cee71dda33cc2688da884271f340f7865f020e1e843b082131cc133ce2118cf299eb01146ae4cf39b7e377a678d05f07824152671c5772961336e33482aa99b31f5c1634ccb8cba0424aa14cc384da4ec265ec31105551dae306876a99731d140af853f065d32d62ae970a99530b9c4284c2b8a22128a33fc5bd0cfd247eb3c891e97432e84840842320b92f36b1a87d097470e1c82944298852109c82d4ba1884a10ac9794939884a10ac977491d8e625ab416d48dda52e0f2494644218846108240fc1152c1e52e237bcca9174617b45d0467f807e19fa2e7d06320e6104c98843558b36164c2fe42eb8b4216642fe42958696095a149c1f72db90836a6e86051e7505ee1b181372bb205e634b82d881571714a1e40a3a972066a008c35f06c60d546888cf503de37240bc80ab1cba093c12a834b069a38746b18e8f1c0e00fc307945f27a21e8c3d5825d26ce1f341228e95197200446cc81071cc20b0c10682070026237448e893902f60da437b96048023183ca2f87a326ce09143d393a10f521f643d587810f9a4f4412d825d0b7a00fc110860f060a0c1c32f82bd05260044005810b0b9e0a5405181d705d1028e05181db160d0a560da87ef108e0a54615946d0c4d0a563a2873f05d502ae6e4836106ca0a5470e952b04a239d47478d63083e517c70387ab0f0202ac6cc42959d2a0a541818e2d103e372401f836306c2553c73d93970f564f9c7828d98852b37241b08363052a) (q (ReplayFast.packedGroup 6 0x505a0d3c83b104a1f942be947d034e112c26b444593ae38b4750441d87120e343e88a1d11aa06cc39f86d906b20e2c33b841d1442387c5148829091e1f9498792fb108e113c72f8a011c5a28ca20ec389071a1f4422281b30db2235424e841d03ba077c49488c6893b0c041948ecd12ed111650e81b3060223549af844506523b344bc4445a6be1a1c33b873f0db2107438081dd03be21dc4658dd72a36275c4a8863d13f9084e2958db91b6906ce1f48a3b07d23b3a082c44513ed034e08280d307d226141808ecc820b23541f480d3147607643f18749143604142be883f0fe20c9c3f982e7127504162a28a3a81a705dc6ee86b7020a27e406981d703aa22f4462828708da2852069c1050ae61adc4fc88370656235439f80d3036625346eb82130c6618dc31c86790d6e226c19588d50e7e1b64069840b06fa21fc380937d1ba219cc9c5421386561cfc36c815d06b2212caff879b0fe21f8433a818b1d7e573c24e950683670cac36c815d06b20e1c1c5863d10961e6c774818a820b1adc41b832b11aa1cfc36c815d06b20df46e589d71c5a25344628a1503aa034431a88c10366212caff879b0f961f8433a818b1d7e4f64132950700fe00f4082823f04265452460c7e326e6284a35bc3e90db2235439f832b0cee1c0443b87db2a0e21f4435817706020e1c1c6941911820d4c1b38dd70d6e0e1c1c6828b28a250bc35cc91121411ade1b38dd70fc639541c3838d05be053435b86b929de3ec4a2886890bd259b448a48c18e7e0cac36c86770e0221fc3f888c105be0be4ae788bc91830cac33b873f0db21c0443b87db2a0e0a2c15a484983562822069c3e901a61b6442489f681a70fa422b80d290930fa4424845788ae154c2a78a1a88af27dc2a889e281a70fa446a8389071a21244fb89e30e7e0cac33b870110ee21fc3e087f1290a375c45e894705020a0c46089f11246034c732927f1c3a115a424c8d5174605740bb802b003a026c0668281117a1d2c193832e88af0fa446a89f713c6279439f86770ae258421f4c8d50fc60fa46f0852b1092115c4618285050222f40eb832705ce505c70f8a330bde0db2461c84907d23784295838d26a60c043f1828111bd115e1f4845703860e349a98e3911fe23b41c4838b08ca116c478484987d20e349a98e39109223fc476847f114d21261f48e390fc6212446189ed12d60d1451b48c387d2115c0e183890716116c6ef88cf08ca230a488c93f12c2081c488484987d238e450989e308fe231241bc8d507120e3451f482d93f2588c24088c487d327741f482851452232c716847313f90fa641b89dd105a367442987e3289a20d4413896f07d238b4424496f90a623543f18389071a278c9af89e50fa236b44c648538a5a14bc4f1484991aa1f8c4fc935f1d4920de41689dd13da20dc46a874b1c5a2804424863d04f6255241bc9ed117a3b2c75c482d93ba2354416840b02c20c041c3838b087a11042958eab0aba026c6ce874b1a620cba416c8d50fc60e1c1c5885312de23d44168533106e1e5c220809b1e9e36724b7c387071625ba429c3870716214c4b7c55d0879214e716885308d623c2429c7e310a6512c6eb48538fc623549af8e2d146e214c1a2893e90a723543a483590fc625bc4fd863d18be0d14429496f8fc61d241ac868918be18f41a2896e93bb23544ee8a15146628ac9af8a2307120e2c1c681ab1dc527764ee89f3145211c44fe89d70912232a4f9cdef06b223542b786dd13e6387c5098e5f108e1f945028ee0825b123c0964a05870e0e241c5838d035610f4510852b110527ce46a87e3091227cc4eb8a050c6618d44fc894926be14b46eb8ea593f636b61718e0a940b37bc24489f308e2281251fc6870d1236b2502c9d706b223543f189f926be27ec3448c5f1c7623c24f9c8d507120e2c1c688c526be231c23881ab1185277650289dd13da27c424488c093bb23541c4838b071a27cc4ee8a3f142a28cc515935f0356288a51fc47d1d4927ce23389f2946f512c45e4a0593ae27745028279146e18cc31e8958946f37bc4248465145128164f6847113e12126232835911aa387c4248a1293e7119451949dd9402280c23e89dc91ab235477689f3146e0e2451f958d08ca281246acef311a914861c5838d0a52352c2904ef3946e3bb423f89f2947f28fc7798a369ddb28dc7768a3f1de7122446a847113ae2812777c38707163302776ce2d140a28dc1c3838b08e6110406188d49dcf112c7734ee981361102773c387071243f425c90e69dcb3ed47e083c31fbd3b8e235848314053b86500846d146520b63a4882c9d9f3b3c2418a4290a70e241c686870d12214a76dc5970b3e180276ac3351da30a5c1574ecf88d638b45044ecd8b5200bc6eb88bd28a207a417c834106f60acc390933d05551ace17395e286af387c1ab87e31cbe17b43594ecb9c5a377a764c8bd0eba5bc270fc389071a1a1c3448e1e9d8b0cdca6a4a1d8ae215bc50e4ebf865651124fdc389071a26443e889fa92530a0445e491587120e3449487d112293a9e1418ea69d7b032cb6a4eb9850e233a75bc387071203f47e14d31aca623fa256cd31098a12b493b4eaf8382054a6e4c3df258d1f8e3f18dc886af0d5c1ae8dd712a937266e48a129cbf18cc31a8a011b9625523f1c4f50fc5034e06980d11cbd) (ReplayFast.packedGroup 6 0x1b1cb36441780e623121f7c1ab0fc601cc1f788cf118a081c4578dd71c1614ac6ff441580e622d21f4c285004a0bd42cf821d0b2e0e1c1c485ff133e0fa4103827912b10fbe0d58387071246ec1e291b887d357bca7883d123a90ea60d5838707120e567c4839387823e2a1becf8b07863e521a1c3c507ba499217ac2f51ce200aa17ac02b05ee06ac1c3838d123e28520d5c34305ea00ac73681aa85eb120c17a43438b2e0d0c2cf85ff004a0e1c00e838906f90bd61a1802b004a165c1c3859f003a0e242ff82f517ce51441bec279139104b6347812c83570d0c0d5893305c2267a1acd4a707dd0d0e716802b035609eca288be705ea0d0c170835788d626421a1c02b28a22f9c74582f5835624bc170899a843f3f1c25c8fbc8427588c77141ab917a009400e8e810b2e36742cf85ff070e0e247e141a788de38b4492410d87120e2c23684832c462802082c7530d9500be3a1857c805700ac017838907160e3408281ab135227b4086846310a6069a0d5ceef0425041610981051c76084c015802f1352078c05f8d70834f15840d5813509de1c84082802b005e26a437281a70e1906ae3f1838d0a0a06ac98e42138fc6009400e82130a0a3a42109c2132ac200941c3801d07122722109c389071a04d427787310e42165c2cf8554835700ac4f19349021b00ac017838b071a26a423189e8820b00ac017838707160e3408289e31362118c509844513f211cc08688c50ac63a1a086c38b070e11cc71a88c4820b04140d5810d078212ec1c490fc821b04141c4810d035704141c4838d097213441e090f6821b0e341e092fa820b00ac017838b071a087c0828213021a23541c38389071a0d5c33b8a2f147606ac960844b1412275c71688d90912290a0d5c67707120e2c1c684bd091e28940d58ee71411041610f810d00560e1c1c5838d1b7204149768e8525bd041601588d5070e0e2c33b8104843f043446a838707120e2c1c6821f05ea0d0c1ac86771212149429c92db258a123c225884914490d661c3838d25da4b7c28488fb0aa214921a1c02f11aa0e1c4e189b50cee14dc97642f5805e23541c3838907160e34231871b138626b433b93fe843f00bc1c3838907160e3410f93ff0ac6118c4d689b913ae38b445c84891379087e01788d507160e3433b89c308c6158a086c38707160e3408692cd25ae12f487442138ab2118c4d4410d87120e2c1c6810d09720f0497a410d87120e2c1e092f6805700ac716840b2c39034e372833d283500ae0158a330056102c2328a0313ae3a74468402b974600bc069802b2ac23ada015c40b00560074066825128d626e424488b881a7034c46a83870716043433b862326361034979410d821a102c017838907160e344e184630ace2e8c0cc846714121164395825129c9043606988d5070e0e2c10f84150426043412a802f13860bd40b38da885eb0e2c1c38415081600ac00e8389019a588c6f542138816115c2a682131211087e1c3838b082a0954a5a87e307120e34a5d83a88367095438741a7805e0cf41a68964821b19dcb1240d3821a38b44fc828501a5043650a83890716119c41640d388d22312017c10d01a623d40d3840b11aa06cc39f83e90fc6284c2a3821f2dfe00bc21182f5117a0d0c6d5855f0a421c7c164402f87d2034c0d988d50e7e069c086821f2dfe284c2a388f508160e1c1c5802f0df60d2c208928e805f284c47a83010fc616a4017802b0b4a0e1c17a8dd7117a09341a18dab0abe148438f93e3253248341778303055648b217acd5d2802513210fca130a8e23d41c3821f05ea4bcc1c3838b0c460e4c50a81991d4e4a6a17ac38b081a0bd43119425142a066475392a685eb0e2c98d421f870e0e2c20b410d834e06cc2d4830111aa00bc012802b0b4a0df41c3859f07120e2c1c686770a9a0bd415583951bae093410f810d11aa06cc0d3854d05ea0e5445e8dd7060200bc2d482ab08160fa42b4841906b10e5620e8e1f072910661a182b6872b1cfc3f1841d2bee266c43e82e310250d6617a835887271064a1292d7083e4172086d317264a4bb49839239242a47bc332810d07260e542e8861327b50d66012859f043e0e1c1c686b885eb069c0d9854d11aa19dc1c382f507224bb217ac35907120e343e881a70366153446a867708161cfc1f487e3005e15a429082f5117a1074afb8a2110fa21aca7782e7125d0bd638f82f486b3069c0d9854d11aa19dc1c3838b06b2105e98b92ed082e4ce21acc1a708160fa42af4357870e0e2476d9522834f069c06988d5036623fc47a841d117a0a0c14089030912229a0d3c1b3089a36e40d38a13145214dc1ab41a7889a36e40d980d311aa1f8c2278dab141e14c40d3899506b225cc1a188bc889f23540d98387071a19dc2a1942085eb04cc16482f5270911361c5838d07d211342af89df0e3e23540d989e313da107445e82c912d511361c3838b0196110220ec6d903be360a1acc32905c6487a1abc1b311aa1b6470f8a290ade05844be841d28fa0d5c5198e2d1402113439f86d906b21f8c422884310d621dcafc95f705be3b221abc6770e7e0d5a20ece1f0e7e1b641ac88270fca21dc42395f71cbe22f41418a32834f23540d9873f0db20d643f18389071a1f4450e841d106e284c5078a0b02c211144fc81a7108e18f44a68dd70652)))) (q (q (ReplayFast.packedGroup 6 0x577a35ac1b906f51a3e4548489126119e604d82568ce30a0c31986658c2222c4244897e8ca707e40fa8d628c7307d40fb9199044644da31bd62d04ad18ce308897a8c630b84a1789988c43089c895461183f20be415845a985e216960fc81f5285d167e48682e112bd165e09a96e88afb272c2a1854513b60d4447442c385f62762160c30705820b0c9eb45738eaa19622b7c8fd064e26da26bc8bb116e0c9c4514469a3864a1c1129156848711a4513824311f911a623488f90a5a23ca234c5330a8a2832121c539142100060008279000209ec2cc85a10bfe090cb03859900364d84b6d8fc287573894b468f108527407c80582231e29090e073864b0525082e41188828003254c121856f11c2000426b894503ee1d441d5895d04161d544a182570136593429585330e1a1b8c4a743ab89ae25143a882430ade2384196854b0756250c1c5894f1972119e04d8c6c8757090c26b89450ade2384636809b2c99090e121846712b9090e2b7893d066a250c36c88e102ba135c4a287450002090c19281d70c9e52143f787e70fd21e643ed8863061a11a47a7949926fa0eacabf424380020a1412184d7128a15bc47088ad0142119c4ae8745127a0cd4b26894288cf0d3449e42438ade119c4704001800207e449e834d056d082e0fc81f7067a50e2000c93d03f20adc4ae84d7128a15bc47081d70ae657343f6885b0fce1f6c3f787990fd621ac19689570e9e22540f581f5066a250c0ae9507293615f417882fb12160bac4a0895b0bde0a3414786890d6a19dc33a8597000218c41058e112a3500063ce879f27ce1efc121800100fe04840c345978c221884329457d83f20ad22b9c1f905be0ad22b7c93d03f234fa292c0cb18d914860fb8509817e095a26bc1f903ea135c6b1894089af1424290890b12b61494172828312ae0bac2f784d72495149649e82f9064a07e4158893c8a430be449e45098eb6135e1a0893c893b474c8b582231f550e2e0b9838a891f0fdca6744698aa2252a233c54f1295119600e96b727c90c7e39487210666381c18f429f853e0c8a22bc4d91081107642084059aca4cf21c3c64512390bd639887230d91033600e82fd05f60b7c07080e501c6073c0e481bb038615e43ac8643019a0e1c2ce85950b561a4433386690ce24ed424a8d0502321b5401884050a56157c17a80c70cb210d40cd86c7064a1074226844f890a29fa226d1d71ca238dc723441d981e475c20e44058376070c062819c870f06ac1c38404888b012c03d441d97ea307c20bc7451b620daa202c6430eb2196400e864301c203940e785790d821b1c9e585f70bf20ef422c861909165c243db801b26d20fa67df83d307d10e1e00e81ab0c861d6407081c90376196436385f705ea0fe420b41ab81c206ec28181ab2db6543a0d5c01d03925ba41d88d050eb215e40e786430d2a1cec28180e1037619642fc950f092a5b2c00c84a8819b190c3ac80e1039e06ec2bc81ab0d2a34142818667070e033420e840501925b2ca87441d805a12a2066c1ab0af2190c3ac81cf1a0a199c281869501c2038c0dd80cd083a10144f58485117d101600e87590af2073c321873b05fa0bec32c84152e1210141a9861b04ad0e1e00e81ab0af2190c3ac81cf1a0a199c34a873b0a060e1c375970926d910760dd80e301c206ac28180cd0c860724b74841d08a6414a066c0cd0092543a20ec7590cb2140caa6950e8833093c1914415803a1ba4376970883570074321875901c2073c0e481bb0af206ac32c86c10d8e105420243c3922e01cc45b4395914601cc46d41ab8c861d6432c801d072a06ac32180e505fa0bec07081cf039206ec2bc86c7279617dc17a83bd07f20f0c3748417ae121056b6d815087ff24dc03988d687530f841d443e987c20f1c7d643c38c860d4c073952b01c2095c21b843901925b2c1e183e11f7d0f0e1a983c307d20fbc57d8f9b097e3e8a1f7c5390aa2151467343e9960253e460643c39fae0ea61e38fc0872b06ac32180e501c6073c2bc9423279617dc1de84590c32101a0d5c01d070e06ac37586e72e12508a1c6c32b17ed0e2627a91ca835706ac3218759039e15e439d869305e907560ec81d703aa2a821c3c1ab07120e1a1c5c1f903ee1bbc1914389803603840e481bb0a065ba4b62950e870f168417a435783ae075445d42f58c8603941de84588357190c3ac81cf0af206ac9e5865883570ffc1fb86430eb20bf417d80e10dce1b8c377835303561962143c9c508fe22ea109c9f508fe235a0d5c01d2e12069eb168c6c821b304c1968b00813f2ec45748b912bc62eda015c3410eb5007600e8483090e0434467402587a2494200ec213082a069c1f4802505ea007414383ef0712563413f802b06ae266a015c09f040e00aa04fc95508d62522015c09f0056255204fc1ab0fc60e1c1c58e0b2c3a14ac04f8394805706ac015838d140251043e287d729fe36f2143c8bd1bae00942cf821d00561f8c1c3801d07120a1c45a807b115e39d41d482070d8e3d947b683c31ec5084e20a88d114660e241c58212882b0fa400e802501d60fbe03d83958fc639d40d5802b070e0e247e186c70729069e49981a70712563474643e987120fa4499892f034e563474541a7834e22aa1f4c02505ea167c10e83e9082a105c1f787e300da39d40158387071a) (ReplayFast.packedGroup 6 0xe2e1c582830716069c3318665868a25ea331c38b0502199231cc9bb091222da1c5c38b0f35184e38089d5078711f44e2438b871607e40fb81a728720f0c19388fd0c260a1424284d68c270e2c1e1832711fa0ffe38087e287870e2c000825903ea07dc8cc913707fe23f4496815d03ae18e411082251eea0da43f387db07860c34144870114621c5c07e89eb10be10ac81543ff83ee44dc0fa9199000209642cc85a107860a2438083ff044a560490243ff926211f449043c383ee44dc0d386f30c9e0a1412b92072c5a16f4205857f10ae1eb40fe81f70046006c31c807b1ee90e2e0fc81f7034e50e44db81f903ee069ca1c838b134a07e40fb81a72872245c00088b701a2239c0ec825701360f0c1308207130e0ffc3f7878b01e6088c113913505e2258a1ffc1f903ea214465482df05ae26fa1e1c001116e03443e483958f160f0c079438b83f207dc0d39439050a26ec23e8701134d0d5e00082071235091662a96d71199084e01c9648834f069c10986b9050a1c02109c1a707161ae400081f70a4a562412b809b042623a448388a30e8a03440ed836f0fde1e2c1ca42138716000412c86b90512069c292870303ee095c04d95890c9e102c1098357048a235c06883ff0c2603cc31c882307ea4d6c2bf46138d72276c0fc87890fda0da416f82af13010ffe000824511ae03441c589c10d72276c1ab81f704ae026c1ff80f30f0e1e5c3318f4e87ff0ffc122c6b90716069c2928703048a22ec0398001117603444d2835703ee095c04d80f30f0e1e5c3758982848b1ae41ab838b0002069c292870303ee095c04d95890816084ca428cb90fde1e2c37388b701a203cc31c8613010a0fd49ae82448dcf52143f387db0fde1e2c3cc8cb90d720d5c1c1800103d61b9c0ae95072936152c0c3808507ea2334083880901a203cc038806f0ecd1c0e35c9589123624dc48b88db0dce152c496463183ea1044206916923a21c0c94c82252a9a4aea0d3c38b0c621ae44e281a711761ede23f89d0834f1ae448d81f7050a069a318c21307161ae4000825903ee18c41448257017e56243db8937122e248446d840f0dcd1ede35c800104b20a240fb81a784ae02fcac481a68e07208c7d446318c6227d414288d708fe28e2318c38b04260a143e281f70e8a095c04d962d02ee1edc19486310fde1fa43c588630fc227ac41284110e051ede3db89b68f8b22a438dc92108fe24b2291d28f08464a92290c5990b4217fa1cac39501e50a1e3f2948e84270e2c2918287042628e419489b684270a1c35c958903ee1484142852504ae084c194871a8a431ae4000825905121ae42909588850f1ae414395888d6f0a1424189d48a471adc35c852311d20a1e4e886b903ee095c06580bf050d148e35b8523120e28e463680cb017e084a291c6b70e8a18c43f7878b0a461f143f9809b1026032c05f88250a8e150c4f04825800223344f580d103b603cc213882383ea53123f9c6b70a461fcc409c8fd0a8623ca3f9c5230a56068a3e2c8db125a151c29289208c6307e40fa836b18aa0b7c318892c8a471adc0fb82570f8a23f406580bf0a451f160fb825703be31543f7878b0fc21f1414280c30fc7240423e88ea8f8b236c04d800103ea228cb1680d101e61f1421c91c90446457a3f0c1f704ae032c05f81f9056e22c423f89688f8b008c0fa801b239a4594111807b1f491ede38d88e68f3f26dc47382570e37032c05f89a708fe22da35bc38b0d6e057438d4743930e16a44b1471b83f21d0a35bc6b90d6e1c6c3f794850f351c6e3cc86b9071605dcac486b703ee1c6c3cf89d08e371e640fb871b136e1e7e33c94fc8e870adc4b1471b8dce152c2a88a108e03000412c81f72aee095a0d3c59903ea16840fb81a704ae03f42ff966e8dd715444e546e78e8a05740fb86d48d6f1ae41c581772b12270435b815d0d72276c0fb8a390ea21b5633c832e8d6f07e40fa86b71346135451c85330a9228b44fa86d5140e11cc23888d7050a290236ac52b004616841fb83bd0e351ade35c89db03ae24dc00081f5040e0b848e483690fce1f04a208a070cc628b41fb89f50a9e28621c5c38b03f20adc4c046638a6628e21c5c1f903ee0c6c0b3815b0d6e1ae400086d50e021d0c103879f11d20b8463687c503f207dc18e872b0636059c35c88e90e8a0f9c1c581c30dd6198c00086e706e21f9c3e094410f6223ba373c1db0dce228a331c1f903ea07dc8d891a1225a1edc30780850cc642923e2c38b11f223f4298882b2b9651f2375c6eb11f11efe020953e8f3f1e7c36a47b7871607e40fa81f7226246cc8d291ed0f6e478430980850cc642a23cfc32d0f3d1ede00e85ab0b32169c2d0843909151e7e35c879b92ce07e415b474393120cb4472470192360cb446d46d58d72000438086d5040e1d0a380c1f903ee0c6c0b386b7071626244cb870111c91d0e0fc81f70636059c1c5891b1256236c380c67919711b560fc81f70636059c36a82b711c51bae29b88f28dab0e2c36a85510a7e283236ac6b9071607e40fb831b04ae026c0ad86d5139e1d14b7346d583ea473435c838b03f207dc18d816704ae1b5404d815b03160d5c373c0c30acd1b5604d8cb903ee07e418d81c3063a1cac00087950f82209ca20883d138e0f9c3d846b9850219c235bc1f903ea07dc18e831b0e52)) (q (ReplayFast.packedGroup 6 0x7d406b8303236610448d740d7917e07d40fb919d0822469206ac00702ee07e40fb81a728721e7a014c1a7000e00a43ab82c9000222c44bf81a7000e00a40f2875704b2068424089688053000412c8288800f069c0038665000e0a040d3802909120d144584029800e00a409340078052001c4ea83c313a1001e0fb825703f207dc0d39439000e15bc01480d5064e26ec06b848909ad035e0fc81f7034e50e4061847d134d03560fc81f7034e50e4003856f0052035c480402981aa001c1c581f903ee069ca1c800105060a1412b84d7013600a42b780d911ce236c181820705c220ac3f587e70fae1f0416387190ee103660ed800101a20c9c48b882b072a1fba014c28503ee069c12b962d08160a0c32780d5000e0e2c0fc94390de6000401481f513a223a44d2891b0606081c8d991210afe213c42b936b0f5a0bb48d689ef087646bc8d8853307e9035606a815f01b20a0c4c4896705e2061e2d2898882bf035431989d081b3035406c89d5024f18444bf40d981aa0f0c0d38653068a257a06bc47d091223ac06184d681ab035447285a911c503560fb81a7000e07e4a1c83270e85001e0fc81f7034e50e4093815f000e261c47280d513121d4406b875504ae026cb26852b0a661c34371899681af267423e8701131503561408283116612244ce400782be0a341c581f903ee069ca1c800711ce036406a89a505020a0c31c40d583f207dc0d3943900020354103891681ab07e40fb81a7287200040c589bb18aa11f412187ef134e06bc06880d701aa1e640c3418b83f207dc0d3943900020a1445b80d1048503660fc81f7034e50e4473815f071600040fa87150c6a18f412e89bb13560a0c14289a504ae091404d962d0fde102c3cc887b279a47241fb89b2800f057c146856d0716069c379800106ba07e40f581f503ee08fc10791ab224a0c1414780d90c6a18ec12f818b18aa1fbc0da82bf236e096c142825723a258b42de840b0c5a1ebc42b80072a49096e0fa897f05f624c41758a3d0be6473a0c5c1a7031627541a2897e831707d489281a70de607ac141889723a20b041ff40d983f207d410791ab07160c1c1828001047e057c146856d06ba096c06c82650f920b140da874903160afc14191b70586259a162c7c90f8e06d4162871c81b307d4000838b01b244940af81a70de600a40fb825723a216f4160862d109e215c9b587ad1c1e0bb49c791c9238e00e44f780fd1ec10b060fb8257081658b4140828508fa275212dc1f903ea083c8d5828f07160c1c1828001047a08fc0af856d06ba07dc3a88c5504861fbc3f380d101ae1e64421868d04ae474404d825b081658b4142842708fa0cbc480425b83ea44942de815f051a0e2c0d386f303d61ebc44881871131090e62a93bb04c9083e1c58001047e057c146856d034e1bcc1ae81f903d60974107825b228a0b041ab875118aa1f9c185824302ba0c2420588911086489c34583ff8b7a1eba185cc550fce1f6c000820f040e0c2c36d875103f245140d386f303d607dc12b9227013616f446d88932c9a15243d742c18002081c14082830d1d096e000820704b609742b6835d060a0b043a8818b0506246a146c1df03ba076447482811145062e3a887490e9a27543ad8a3c82bf049c4cc838b000207e40fb81a7287226dc11e846702be08fc44f86f303d607d44968207235644948e8828f051a16f44bd818b1ec203f4b1688cd068a102c4e887af05c206a631d9502831716f4000820703d608c401c938f0f461e9c3b087a12742035c029863b0d1a189c93f87cb0ba5057e00081f52042081c496412783ee194c0af89d111fa062c466828514621d3c33c812713d607e40fb81a7287226dcb26854f1421062e0af865313a223f409381f701d618da093c1f903ea135450f857103ae07dc0d39439136e057400082570136030c46680d1024e1fbcb6b83690e960b7c16b8a34824f069c000835d03f207d43cc81b50316049c331415f83f207dc0d394390352056c12182570186057c47388a302c211cc47c947b11dd057e0ad81f903ee069ca1c815d02be22dc4d9847328f626aa121c1f903ee069ca1c8243134e0574475424388fe090c0ae88a3050a1baa121c1f903ee069ca1c86b88353194c000824301a206a445d82850c250f0e38083c28353000412180d10ca606a4451828507fd06a6000838b048631543f787990fce1d4412d80d501ae03440d4856d03ee061c37385490da91b9e0fa838b0002096c0fc91ab04be07dc0d3943906ba269c18388430d0a5ad20c3c1f5224a07e48d581a70de607ac0fb840b04ae474404d80c30c1e16f40c3888f0c5a041c02185fda7421d9a121c65303f207dc0d394390bfa239c4d287510dce269c12b809b0e020cbc3aa82428dcf07e40fb81a7287211fc35cc8b7050a11f44dd45fd8ada194c0fc81f509aa069c000835d04b207dc35c85fd05121d5412b809b2c5a090c373870303b2062c3b68797024e1fa416e8c55296a1a5c4e6855713b2273c9af89ca8e0707e40fa84d511d223dca0b84f717ce2412373c7950fce4ddc3734243834e14ac38686e304851bae23e89008bfb0a142cc81f50b4207dc12b80fd2cde2f9c2fe46e798aa23a235cc91b0ea25a6446d856d034e00041ae81f903ea07dc62a87ef04ae06d404d81272c9a198e16e852b2969) (q (ReplayFast.packedGroup 6 0x1c078837305be0afc192859903ea006c016815d05f6259c4b888e303ae0da43f587d729fe25d42819361214621b20aec02d000e03c41b982df04aa0afc17d8007064a07d40fb896711c642a485590831fda426c0eb945f06d21e8c3d387ef26ce4e843cc953b2af2511a016c02301e20afc00383510696001c0f0837305be3444192800104b216ac016896713021d141b587eb0fce1f5c3e094ff288225d44b681351a0a12a40b49365252a06ac144402381e2008c17b82fb12bd008e01181a88143001c1928e1506d228f40ed828511a5008e00380f106e6095415f81f500460bfc1a689a30582061c05091330cee264a011c02302b9061e0fc81f5200e40747f6818720510b060fc81f5226246cc85491f5030f041c0c38832853f4f549fc8628830f197c330415d800e03c41b9800104b20a240fa81f902660b7439087310cb216642d08600804707d40fc84d50b5204cc16e8731004616841de88152b1503c607882bf03ea057489182c1000e06a41738187068216944af41a9950e16a44d0415d800e0afc0fa80f1053e057416091c30b7a07dc8cb860f04aa407c0fc91a900020964a2f87a30f4e4d9c9d0953b051e06a4161828905d60d048e085ef12fd0b0e0fa81f7232e193c21593a88353001c192800103d62a1c46988a106821e840d489d88583001c17282e1150e0d044ec429f81e2001c12a82bf03ea07dc075828505d60a7c117902723460b1c8f8429f81d60b020aec5a5000e0c1407889a1000e095415f81f513120b9c80f80a1238503c60038255057e07e401181f500360b5c07882c9053e0b0c11682c501420572161c2bf000209640fa88b306120a2416180731e850c2600383058682257a050c5bd007e001c4af945f069a0d2c1a083350f561e9c4d188e51312261c3c093a1290a1f9c3ed949b014203ac1428e6f0c462672050c00104b222cc0508288859303c40fa81f905ae001c12a82bf000209640fb9123232e407c8e185bd059203ac4af945f06960d043d388e505124e84050c0a10c9e4ea2164c00704aa0b060fa901f2246470c18282c881e3001c12a82bf03ea07dc07882c12246465c80f91c3058f00fc16383058f021eaca2f42c983ea448c01f81f7232e0b1e2158e6e858303c417082c1050a0a044ea848313a10b0600388b1068222ea078c2c101d6001c12a82bf004607d400d80f1200e08b40aec07b1e2503c600080d101d603bc078815c858b008c0fa801b058d057615f802303ea006c162815d058f01ec7b742c5804607d40fb801b00f63d720aec42b00120afc000802303ea006c0ae807b1e850576307835d007e16f4a2f94790f461eac3d393670f024e84a9d953f0c521b640ae86350e8249fc3e182c50fb90b060758023003601ec00382bf03ea095480f80ef1ebd0afe2cc801b26c20afc1468001040e001c2cc85a1058217fc2d4899d06960d0419a85f111ca26244c389391526262c23687ef0882111c4c787e507ce0fdc2958abf132d0b060008207057e16a44cc828505810b0e011801b050a01ea15fc007057e0dcc16389d10d6e001c15f8373058e27440fa81f9058613544e682df0002096414488bb02662f9c16e86850e421cc44ec84f70e92077400386590bd21aec437883b0afa5aba163c2c3057e0b1c00383730002096414481f503f216642d0813317ce0b7439087310aa90b1e16181f503f204cc16e87310d0a0a145f384d5057e0b7c0038325004616841de881518ce1d2c1b587eb10d617cc35d84f90a02287a161c001040e257a15fc5a5057e000410389990583121445942bf8002081c2d2829f850a26742418998851b09540034287820e197c3ea4261acba59d47a2425f845244fa12ecd111bd208a46e2425ba32e08949004245a03e089481f4243838a3a52107c1d91cf507961b38d9a836b1d1c5e841af8b6e362206bc0d72cf5069e0b5829e834319ac615418b81ca1fe20b0c1131979057e2db8d4c811b02344f74127807e551a085d6631029036639f95d0800b16f400240d7845a5a0206ac54f2d5501c6264969680df058caad40298e961af2003c01d034e001c01481270eaa035c2d585990b4e16840fb8257275a122c03789eb125a01c41d186310a4501c600e806f0052069c003892d024e27ac2d585a10b32169c3aa93ad0916035c31880d880df049c0d380290eaa001c9d68283050a035406b815f0dba01bc297847f117622a462a87ef0c620a1a037c0d501ae049c0d380290eaa001c9d68285050607dc12b809b02be1b740b0856d0c9e1bcc000835d03d622fc4e28899124203440ee8c550fde1f9c3c581b50fb603cc40e830d00e201bc411810b047a17f42bf415f919211fc4f340d981ae4a942cc801b26d2106a014c0d90051035e06c80d681c303843d840d983ee142400340d7800e035c06c85250e35036606b8671000e036429287b7138903660fc81f501b20b7ca1782df03f20abc2cf40d981aa035c00080d910a21fac3f387d70f82057c06b847f024e262c2d4896882bf034410382610ee20c0c38c82c681b3035c0ed800101a207dc06c8999040e095c04d815f00e603ca0afc1db0f0a1e243e087ed0ee21c541b841278a4a001a06cc5a912f5035e00e80d5034e00a43aa8007000216ac2cc85a70b4222c429293ad091622a406b82070b5222ca06bc8bf03f2) (ReplayFast.packedGroup 6 0x15de08e86688aeb0474a734111823a0442245c11d295d016e08e805a84e70474139442d823a4f2a0aec11d02b90eb608e873a83a704740e942ed8e7e57d2053c2650d99000e0068003014d0746a76848a838f00fc01e9086837f1764ab2411d823a071c0df85791afe568c1e08d9e839b19449d441c7823a01140df85770aea15e41e081c71b2e3ad426893870b3e1ff471987931ada55c474f41c78af215dc0df8d97023a0f042118eb0823b0bb408e81c7075a074421d8435085a07346f1442d823a06fca908e1285db04740df87250aee1ccc2829521029a1b2a0e8c11d298e06fa08ec1bf05da3a0c08e814d2a9610b40e88579088212461428aa8885b06fc0e88579157603f41d3c441191907462488d671d2610ac74c85b91fc638842bc81d101d62aec32793a9074e213a0e8c4911ace0744749827f1b990e9e7f18e211d26183c74c85b903e212446b381bf27c239cc2d6842d26ce1e84abf85c90ba20964a448e0084ff517c01f9544823b06fc1768e8327c239cc0a6857d074e3a64724811d1b9a174c2bc8483090a302453e807716c60884700827f290d15f60df93e11ce6174c2bb857908d6301208ec7250e663aa408e456f8b3a16542ff42ed89e215bc176457189ea331a2b7c579037e568c1e38e728a4717443d042ed8afa04720e8c08100fe15ba0e6c5851dd506fe0e383ad0e6e074439281bf0af250440e6852305da343c6ab85711b9a16ac2d4936f023a374c6ec8df1020219646ad457185da343c2b8811d175a0f146e94571871e15c2176c1cd28220bb42d583e302390bb629181c7075a340c1768d2126de34b433f8d4685db34242918d030c220bb44408d468c2313446a7457187ba3732248c1c7075a15d42bc84908a47071c1d68e3d0a4604741ea857085db1ff43d682ec8ae30f8c6904523838e0eb471e8bad0a4615c47394523975a071c1d68e3d07ae15c469341cd839a148a2c2cd750cfe3aea291c5850a4604722c2cbad0b0a3a8a2fec43b2a79174e2bb8579180e0e9c60a45ad86fe0e0473945ab8aee1b1c28245a98aee15e472685911a2515f61ec857c8b4f017410845a5857a293a2cfc1070a4916161e383cb1a6d106620c83528a470f8c1e485231a6d15f678185770af23a0c73983e51b2e34822b8c3c1079634822b7ce791fc638822b6ca5b14aa14c452b45558bda17c4578452599ea4e1a291d3e11d451426127827489af0b9c61b43f587ea32ba0e3c7250e5a14ac38481c70a12135c9bc45098aea0fbc284852d0a6e2d3a284c57507de2d242a18b4489af071c2ba84d71ab22cfa26bc5751de9100e27c8cc4838f100c29581bf038e032c0ce442f9586150c5694403885e14ac0df81c7033e10bc1a884030aea12062408c9d194e14dc6484495993e14b464944818902150c2968ca0891711f459a85311659120664b8531191d11f6299854b19410e2e1c58c00885f100c2ba847d081f103c2a2964e881f2cb42968b2a8807100c207442d8cba197c73f8f811c61103e213840f1d8d100e2ba8579277e100c2168e930866359a216c42d085e361223ec57508fa2cfc5978535168911f62ba8cad01aa324223ac4fd1231119e16d82dd05e20aa21ddc711073600542c883ba8837032c0d1425da9a609721ffcd111cd208946e3431f8652487a177c2ef063e4fac16c871f0d690fd62398475199d0f0e30294dc874717542e2957307750e5615582a7055a35221c5cbfd17fe14ec60b4369800222a4242892c86cf1b8cada435d8d2a1b321abc001124d0cbe0508150861315640b48308861b019ca98430b857e0672184c1e327e50c1e0f0941303350c16102940b0bb65aca175c0e500590b5e3448cd8817302bc05c80a08063031405980308597181422e9706859309eca9542c79fb60f5c97242c58dc61c2a0f6c1ed1c09082e2ee96e0825b082c096401d803a207a161c01d10d10b0600e849480c7007403140a3803a028a15fc01d29710a3e00e96b684cb0074b7b423f803a524a11ec01d2e1107de00e968483d70074a4041b1803a22120d6c01d2a1106ae00e950a81bb007406e41a9803a30820c3c01d2861057600e93ce825300749da40f1803a4d5a050c01d26a900c600e9358805b00740184023803a16b200dc66b0a2212aa009c88b0df21dfc3c1885910ae1a042c485848003008c15d800701e20dcc16f8255057e0c940fc81f503ee006c17f834d002644cc8da902923ea38648d390ab0086517c08385bd0c1e1e8c3d587a726ce4f9c9d0953b02360a3c18381810002276420b8a44800300040f58689005a225c4ed87a10e7e18ecaff402d800e0c94000835d0e960dac20b87e72d9e189a009c023057603c4003837300360bfc19a834b069a0b7c12a82bf064a00040f581f5005a02844e58a17143226bc44e88f30e960dac34486750ce61b643f587e7035a1f5c3e087db020e0b2ca4d81b1025208f411f82650c761e749f380132aae00f480340a1805a001c078837300460aec00d82ff06960d3416f83250992133c05086890cee241c4ed81d70be60db2050c9d91c1628d2016c00701e20dcc01182bb00360bfc1a582df04aa0afc0fa81f72152420c7f6909b0c1e517c3d187a726ce4e84a9d9579005a05744ec89052bfa02820aec677085651e2016c007064a272c50b88f30e9657f41b5401b8046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f4948436b8e960daa31ec3630c79044608884a89243344468d82231b8d24660b581ac9217344448582270442342a48bc3cb22d924563408095035923c61b088f092233d8c1108f4a921b49746df91569217344468c82231b8924269e18f88920f18146b74905aa924e3a05cc14f0172318a481c22d04423da2480c6a10a0923fe1028219060b344418248fd8022109404148fb87a6004247cc20b10d923de32c93b32ab123d63ac86550d8210521e1c3c309a923ce8db8225249523c635b877891df53ec57448ed98c6054218cc31902260aaa078c36301e200b40e9811305b91a2e031868a91d70adca7482aa81830304631940691d33e4c473d2810462454a472c2072881238e365814d286d217e14b885e91c315142a18af28ee75a645b98b9b0ee62e6246fc40f193a324429c8b2e881f2cf420748dd91ba2b9c2a08ae891bb1514b0948d9972a2f0c5c28aed11af1d2cb2643ed91ae0fb496183c925c5235e1e983c71b91184e3099705004523560228fea91a70f4c9c948d1a372452c112925a919f08a41179126919b08848f94245848a402a465cd6b17191ace64b809f18d22cac64a86b319210996132841491930d840e9476f80721dba463caf115c20b8c57248c58e4e1ce432c48c38a5a2d2245fc8bf07c60f5c92d48c18e42440245fcf8907aa3e5245ec41120cd22ee2048517088d22e604a8063081122de45b930907c63f1245bc3c907963f9245ac037199522ce45983d707c24822459cf7707a63dea458cfb907964b22457d573041122b6050815290ff21fc98083e11f8921fe1e3887e915758bc1f083c71e9922a645492c9078e4b92454c3d307824c02453ccf1078e0f4c82848a39d1e0f1c1e9916c9143102caa9489f97fe382c5f8489d96d611ac5b1430d861a2a1c1738bde91372df45cd82e317951a8e2eb86a2913335cc54348978d36307244ac69b05b916aea0996d30b55149626885248c3f187c0114893802a0822448c1bd0396053a376cba708d62ec2374c7490e7e33b22dfc5bf0b8659548ca432386461ba4376488f8fe6445a442d4f907de33222d5c5db0b55220e39887230d9922062ec970490ff0f2c7ed42c7858e0f841e98fb8878b1ca443f40fba4ba3e5c1e29266815f03d407d8049035602bc3f4487f8c3e1a6a43ed5852bce45ea43dc5d3280521be1fd87b090db04741de486980ca085a0f1c1e30339218e394831305b9204634488108e0f1c14383485f85e2307242dcc8308ee31c2429c3050439214616883ac90971334259484989661344a10449f893e157a34ecce30d3a008a423c54b15fd21161ef9172907b134483a483794a62a7c56295e3159110be217852d0a622b22376c6ed004520b655a8471158920ae08894028e0f1c1c1d648298ad22c8c2204825904a1334267925e904b496426892849047132c866481f99a2335c2a58b4090272d542a18b4c8ff3134426792e08fe7131c26484c325d91a6e34f869b00451fa605081d28fc718641d647e19a5e4b923eec66d0de11f563ea8f9d07823e6a3eac3cb07ae4a32358cf8707ae48fa356cf7307ae47e2354c6a90d624af435692b28d631aac35892b48f9707840cd47c987aa48fa3e3ccbb11b91f168fc83d524011f0e3e287c31f4d1f163e183cb25391f0e1e483e31f391ede92583e31f0d1aa6927924b0d52491a082c7a10e5204123d7c5e31c5103fe07f904a8f431d4c385479fac6211ac54e479d838606ec0cf471f8e521c7c365479b8f363d2c1f191728f370f541eb8f568f3306540c781d28b97457c3c980810b951e5e0f093648f2b09940ae4793a2be112c8ae4789a2ce0f747a44787828e05040e94785890a2fd23bcc1430292074a07fc6ab209d03de07f80f703a51dc602c95e88edb0d8414d808900591d5e05093a48ea3060c37f8b04824700f49f3878102451d3e2e095908e9b06042de95c88e8b520c3a1c7631a011d062de85c122391cee01f8d168e271a5438947378d7a2a1a399ce6f17b61de2396c2f10e2d1c96b1d8a828e3b0c4418a82568e3715dc1534717a67a2f9c2eb86008e2b11b459c47038e0611b463247039812120c60347018caa5822375c61908111b9e37f857e8dbb081c3a282e1046f08dc1b846db8db632fc2378ad88db71214560441586c210541d646d5810209fa35ec50109f2305235cc0f903a51ade0b786b582d600b2347c691054d1a36533846f090a2ea2345c095080d00760b4801c8a1b06ec286468186c604cc0e946799a9258d206fc1e701be074a33ac3d7278519ce40a96ca8ce319c4241846d14d620545d44671978229b4235881517550cce178940685df0a5c19982ee85db1544176466996f60b9c61446678b865772032c06500c2074a332c1c3277a4d34323845e8cc73b4c12b46619e76129a329c6950a061b32259c6530966442c26590ea896712cc25a90f48ca7576c88b463d8d4204fca028d3b005a03740b781d283fb16f40fe430d96b62a1c1718b5e823b0474186420b823a082a232c11d08c918ee08e97008c7304746bd4637823a33ca319c11d1b4518be08e862e8c6304747064627823a336a0bdc11d02f5188e08e96468c270474b7d4611823a52b2044c11d0111174e08e86668b5b0474b7145ab823a4d0a2d4c11d28c5163e08e970c8b0b0474ab5457d823a4f922bcc11d0b1d) (ReplayFast.packedGroup 6 0x289e0cb856893e7575c94586fd250527ae18b89f2901b20342af46938d2627aa09ed63d281901ae09e806a8717410412b952b08820e2a206c2550d62289406580b30c2a10341c5c38b113d289650d848512c1288e1e08fc6805f07740174a218c1e28120aec5f9050a0da42fb87590d7e0eb4160815d1351287e79c84d11fb920f641e8ffc863f29ac5318a71063e298250eca6314d62d4c538406b81ca01aa50dca4914f120965318a47065a29c2411c8252186208c8694025a4b600947c44a198c1e219250bc091080d285648486751b7e3d1a509c47b08ee29aa4dac75513692846a728d492d7d283e0848036941b2e447058bb094175a7c2118911a7862442504c53f19c9083e5c1820e9287250c15c4a0784f6181209cc2ab2a9e04e2502c5bd1a464e3a501c5d3094513ee27d8d8c92b725f458b84fd12b5280612580228cfb537433e49fd802a0ef24fdd25707ae3e423a1c5bd0e864d2a4fcd6c702e127de1a68256853f183c14f440d881a494c92e49f5a26a465c1118f7292b72c6c4ad4065804201924f9c61b0de127c6182893e85b75c1c16d49ef83d21d741bd49ed93ca117a4f5c7290d22061a4f4c1bb2811279e52f8a6e93cb176443644fb89ae13ec27f8c3f1901278e78a903f0462402a4f0c45f01ca521a4efc9d52186132492f46218c4246f216dcf3b076e55742f082da93b7192c4ed49dd93ba3f641ea8fb293bb0f8c1eb92e293b7039c13a49d9a942008a032c01f02ea01924ebd60327f9275626284c721a5240e330954e8d07043c155467dab7e13b22c0c6830b0219f2310c9030c4127467cc89cfad2245624e6c2211e4d272e0329486939314fc56744e790824dfc9a884e709d2178cadf49c79f261be47cb46218c423d4a4e2c10f0551270e6a4927293831ec455441eb83d6116236acbc3091229ba2f7c95316321b542f7895a91870fbc2a188c292b7256c627832b191104360868bf2897f12fc26046eba3b245c411292e28a2b111c22085150dd526fe1ef83d325d126f69748dbf231926ee9718dbf231126e662b8c71064e2cd24bec9b912fa312463d420b84160ef236ac953163217bc58d4429a546412c36a91668843108421449b998ba25f2214c42925d610ac82b49b7acee45ba257c4af265212c488d44af895e132488449b5951219624d9c56328c9035606a8b3e9363089495b43bf877e19624cbcbf115fe0cb460042cf859e0c440e9495b96362c924a8c987271d082e9ef820a91ef23dc220484b83822542364c2c904ad065e0cb819103a5064e39a87270d9106360c9818d03a50f1639883c490930aa4a608610821f043c4ad45e78c82179a368c7350e4e1b42259c8490966133c425497792ee265a4d7d1e7273d26b6abd85a317dd232628e87d0854b044c08788c9054926ae54385f316d918563f1840686ab185430c842d06a91f8e30a87e29353158c22349a79766120c5d849a58dd655642c74013899e004a4d1cc0f1c162fca4d0c1a10231267e1e090fa933b303c2418c109337300c6078471182126666cb95630c920382429c58f10a518f631e81f909a9023e22d845929c606ec0e4808e930f011c4c349778be625dc642499792ee2e5a4cad4030899264e1b089528b3f13442cf49918a2612a24c7c315131b55b41554105869a041234fc69f2911262e2cd85930bfd2626971910f09a24cc246ac04111a9261e01f80431fe926160b3894c93032604a954983873a2034a954981901a3f324bfcb91176e0cb4574471596761c545a5497d962a2d0c1948b1e92f72a7c7058ac48aab15545a885f315dd25e60f5845e92ef17c42f68b9887874dfcb1a83c292eb4ad486e84cf256125ceb15803d202525460dc819a882b1d6420a41cd8b62073245ac4bd1169119e09984668147001c05149418a9225423fcc4c90ff11d262de8c7288fb152423e466d8cda25023a3c04d2b711ba63a386e881bf0d9406f433382660cca23ac74908e90c66336831892e30a141b4496f8a1e10d42c98407004e16542544305840a0c124b6c5e3075900de01b8c8a92d70454b8849698d425012447c54d169d1fce4a48951167d1036211840d24dd12fe25f888e898325a43f984c092d34b8497384cf21d9259e85191dc830f0a141b4818689af135c61282e518f12596178933c911f13144474963889e303a45dc8bb0881058615a81610571258660f8bf5065a2c0a4afcb6112762fc2425c4b710964b7a11fd601047d1f263e4924a92bb2ed45bb8b9092b7044c0e949599cc64fe49d54403880633424aacb2505ca2c1a309c13529b61cd4309495392aa254a171cb7f16e20b8c5c4495796ea232a4aacc4b065a0c9c5c5495395e62b8c57249518a9e154c669494f85360c6a30fcbc515da0cb45ca438d871a2fa20c3c1870c3d1b5620f86d4929b024c1264849a8422124a2184b2929353ac4a4494b86960bfa2b8c4fb0a0215c24a4cc3b0a86151459a469d8d3a0eb24a3c28f08591c363aa870c928b19142ef4943856a0ce4155494186260a9249fc065276124f62088fae92770b9c5434933851e506a497c6e5283524aeadb870c92533e8c1f192b2924f249c11682272249249e7a482211ec12496492892722ce08b47d34927845e08cc7a44925a49645241188f8691e723cc8a491250452459a479c8f3045e08848e7492389a2)) (q (ReplayFast.packedGroup 6 0x158c21f486f805a038c4374ab5869601ba2eec5dd2ac52a7e57588de953b00e403a48eb91d60f541eb8fe68a7b329c29e8ce6811f54ac0474a0991c2237a409c8131589207e5048cee90272b6429b8ace8a8b207c40985450aa233ba549c4a3089929f601d80451e4928ce05980c50059103e05980c503c20cba06ac40f14660352538c69b14bd28d622d845901ca59f20f2c10d03ca28d42594a6d838606ec0cd431183820c4416e4a679fce088c8f94a61846208947b848eb9f760f8c978438d9e7a089479341e583ca0e3457d42eb890a120c536421382120e14109406f80de23aa071c0e305d5297eb5a82fe89e713fc2798cde94ab4d447b549dd93ba0f841e983df1f6d292617b8602842701fc1094a4784463dda522d4e31575290e0778d0a948313645014a3fa84e3daa51ec0ef201928eea798bc89473304c2988c0c946f14b42a18c1891df09d414448df91de2ec206ac40f01aa237a34ecd0526fe0bfa275c13509d61c8434e4a359a9258d418e831b0cd65752519c8df0a6a153c5a24a2f969e14dc5a24a159a7a28523f9c7f3187528a68bb8fbb0446477234ec7290e621a7250ac21910d20c641824115822a5aa2505cf5b232608ac89949d9aac60fb2488c081227122fe39487310e6a1a72413c011054f0f4c14842a5854a0a9a358d4e326a2276a356cd052ac5100e2b884028cf319e4aa745ada2ca42240c0900c897358d415b42339e2208cc80b440d98d63144597438b845a08cc8c6434396ba2b7c1938b5e82532764183402f825200bc3ac81550a060d0a10fd6a725ba442425c90f082bb18345024129912204a401781550d7e0a141b48655082a140c27882830bf217dc5f38465043e057435681e10caa16b4358415d805e17dc14283690bf2055435f857d05821194094838b0caa13c414186b30ac60574413421f857210345b24129871600bc0aa86bf050a0da432a841504f6140c2fc85f702521d644858a0b0afa11941608da7043e54cc0b889f92b5a114c00f87e32a56518412b81970ac50e2e01781550d7e0a141b48655082a140c27885f90bee2f9caa5825512660e2c5b28891081b0a141b4857d05822dbc5ad8b6b16ce2d745b4854302590e2e017828506d20954499954b050604a449389d9144904a645f8129280e04bc01785f728260554281889103c221b420682850a1a1d6432a904108be21ec346891f142904a60948891050600bc0aa86bf07161ab614283690caa119420a8352871704a4141802f02aa140c278840d0c9e0ad448884a71452093c356412991220a0c01781550d7e13c4206828506d217e42fb875902520ae432a827b0afa1054160838a881b22fc12a840c92230d3415a8a2f013d1036448802f0bf217dc3ac828506d20ae4094802f02aa1afc2fc85f709e20a0c3ac828506d215f4160840c818f195420a402f850a0da4063802f05061acc4888a31861a231e460933c805f031c01782831461083e10788c692bb135c4ae4a318eaa22fc7e193b3136a0b6c1864a018386073c47c4955a8aa124a41fc55115d91bb650986ec841f255417382e1161d00be518802f02aa13c4141820f0ad2209e21087f1971a2e7c5d28ae7173a0cb4a24402f8506244451880c7041e055427882851182111c220933d0a560f9cb4d89e7118e226c0178a01106a20fc1fb88270fe251fca428b929463031c8974a01ad36279c463889b005e20fc3f88473290a2e3a4f6c9491b32329a495c4db0a09083e06389ed0eaa083c12a892a93db031c89794130506094412a80c72b6e0c844a9965a841f0954063820f122227bc4608569267a26d4186420f922227bc0aa84f12826026c06384392b6e230499e8251061a44bc1578321136a231caa7889b12a614a4107969a9223031c45f48b1994a13e464c448b8916280445846b393b21aca094c1290e151ace1a583068ceb101c071845e843f244410f8dbf06f916b6a09850d13d90e4e33a8d42818f0554141864f0726031c2d685051e760c348208b6120821aca516c52b113d255e53286ed890a2e7a359d69f12120a4c0208a2d2b7916b60aa8505026a501c79d80c7072613c414182b9069a0cd42b48421056a2dd44ab954f14521aca063c1550a0a3cec14180c7061a04d41c984470882102c13d86550c9e22449a094070dda034ca9582570e0e137c2d68a2d06f91bb62238441081620a42b1891f07ee285437640c782aa141479d81350726111c220940714620ae41a688290ac60fdc1418285018e1a32518c64f072605542828135280e111c15c824f069a20a448f86ac8d630a14346439382aa0a0c32a82850726141479d850d2a960c34554845f09b2247c4b14393aa960a0c0aa85051e760c34065825509e21954142850d0d621c3c295843913461ec448f868d0e4a1364484807307251ac60aa85051e760c341428a250d61276606280b30142501a48bc50d04e922c624589d88ec715fc3b181fc8b5b22c41e083d71f890df61be89171e950df61e083d71e99031e51484d6816b031c05a80a0868756dc9d988c50b5a3f0a012c02506860df233aca211a29087e33a89110782087a517c4a7123d24361a986c88d5b410448695bd0d5a285470b4a2d8b7a28149c7860f0f4e1ab49d0824f0afe1ac437d8f9907ae497a515c3c11e6528a648f8fb1044e42823c2c78514f1) (q (ReplayFast.packedGroup 6 0x6c403c807711e2140c140806b0bba3544ab188410b220e840f288c312fa23ca1f8c841043d07960f29464838f090c07c814301ee140c140806b038e245414289a7028601e403b84f111e206c409641c7850a03ac20e891d0ce104b6096811509062e1a08ac48311d103de1218143050201ac1428505043a22fc0e38263022a238c241866901ee321208ac06b048603e40a1892d0a0a087445f81c704c601e403b88f10ef20fc448f811519810fc614286030186102c07585e3219e496c81f91c1251200f457b938702fe1ff49258783049e39bc3e2426380d6050c282821d117e03e44968281050a098c4ce891f134d098e03c807711e21de40a1828501d6136408a81110ce2588ca6041c780d6090c0a18505043a22fc07c892d00f201dc4788779050a180c14080c3081613c407583a10b5e164c2ca894d02c2095c186832506a61bcc1318245038e26ac94394b32401098e4d388e909062daa121c0c303f3079c080806b0a190796383856283af025428f8242821725dc2f985f101ef0b84621406b80d60bf417d86c7028a05340f381d703f228dc128825501ee042c6a581e482171e84085870e83f3079ca4a8a3683af01ac17d814d018606a69e382850e05043e37287a0821714642b040cf8032119a056cd0725f101ae0358145015a033c07bc09b292a020c07b40cf815a05340f38a36815b042c0a680c3278e0a040a2806b01be0a1430182df09e2079c12b823b021e033c63a871518ce1c0c0eb95b105e20dc43f587ef0fce21ac41d87c103521aec056871904c62f4c2418bd48353178c23a85f329ed043e0a686310d021c9c397955505fe1c2c47f82b72aa214a42b1853f153e20b451f892082170c940a680c3278e0a0414284f118ea1c5463381d7021658cc38182f1069a11c4a0b8c3108da30f2085c5e30be617b4474406b84f22c3c0e181e7038a042c08781f9029a232417882ad0126095c0d487750a0a01ac1f882189193232408582811966070c0f381c5021e07e40a6850500d606a408048c9961e1dd61428c8c82171dd458a8b0f04f20a0412a82b705fe042c28241e583ca596a085c4d50c0a28d4464810a962b1dd41428255056e1c0a3bac1c3029a1dd2587c1c3029a079c061810096170f5c9174aef923e22e68508221136d0e9e45c83a693bb5884110887c8bc73354b61421d81f2547c0fa80770362277410e93510b3a178c08884ee93bb547c0fa81e7272a154408788910595267647184832ccd24b60008915922a120c49645bf82c22672088c1e7036204422a8cbcd272905662df815888e3154423885430a962c2a238cc3308e231122a8cc41186a1544586479196b22de45c28bc3178a2f0457686350d121ba433b879093332d7ca0b8b6a91d32f045cb944915dd04b65dc8aed16f22ef45c28539025919363269608903f207c474451f8a3e101a45fcf3b17ce1412428c26f10a1211e45f84ee81e3582c078454993ba54cc1f44547908e151c2a448479802211c5ff468baac626642cd85a10d152c1e97783e31f712c1607c8680960703e43bc4a37850a28da4ded25b251249d44de90ce960308848ed49bd821214920e8c60303a2159421086f713792b062d1846694f3210413a89db189928de9e28c8c92331b3c0a9813502660c3448c45b3946e46fa146c28d035116c62d891910b72464a2d8c5b70b6616c48ca4549960a152460f4a3b885a180a4c9c32504ae1c3c4c986dc802716e40094a398822383a36ec1d3021e024a2f7c9ab0aa9026621a824f013113e66338c750e2a13e428081d71872338436e8bd88aab4c7c998910f10e6462229fc3611cce17bc77845318a6217cc51d853f0aa928de8c6822123d524664d5873724f505be0b78918945f34446f282251de128465dd85f119ba13e4675453f8a7e152c5de44f7913e13dc5434a099536382c557496d88463c8249ec93d1f7122163c093d48e372b0438d483f94f2382c54147918aa257fa36bca09107e2f1229dcb5f061a487c5b5447d8db21b5a0e8c47d03a22cbc5a7853b16891ad618d87910d69154e10c85df27be25b22a3c5470aa62c0a2bdc82d0af622124d8d1cd136245924c7d2b5255212f486e4961837624c60e48152903f0e2c7ef822f1ea911fe23f89608b5702444bc4537903e28dc60f8537182d09962fc82648a7b522c2d544bf89e212fa23ec47d0a7918ae3158a108127024c4c741cd88560732138c06104e124561b48285126109963ac82649123079c48a45ab912216aa3b6c1f90ed9238e613969a91871d4c471482d9abe230c517481f9472303a1faccb107ea20b2298c81f169a2d542988b46843f247c10f82292141061657d818503063fc21fac48907e9207e40f854b0a6633a257dd0c1249206048194af1843e26dc1188fb0917f1c8445f41dd83ba57ca54cc2e705ca2a2a526c10f054514f6b0d853c8c2f185c5268a99064e296a494caf112512bce0e787390f6128060dd8a0095e30f7c1f08fa689ef2ffc27b8bfa95d71ec422d864907792ba602e844495cf070c345845a946b11743028a34896312c426492ae9027443499784bd263909c61388216885f10bc4094a7194e20bfa572c36303260bfa4cfc3d5133d2b8e6f281811b152b860e1845f11712b26071845e950b2b0c542848518352b0e243848315052b061b082a2887f) (ReplayFast.packedGroup 6 0x1aa04cc001050a0074290807703562c0a03bc285003a00040f38c6302025234ae39406803b02c407e80b100f201dc00081e701460d2c058807703ce000403c80a3015e00741d094c70b3206ac18580f90ef20264456401d816203e403b81e7000201e40518281015e079c1428919016201e403b800102861de40cb81ab003a12cc1ab40af816200040a080b901ea02bc0c68006817302c403c80770002079c051834b016201dc0f3800100f2028c0a0814d01f20dcc0e981ab003a16842cc869d07422762058c0010172501c05880c12cd2318a05cc00101e20ccc17d80bf0002079c08080b914d902c6000940702aa02c42d095ac81e3000405f81a881b713fc54340d5867e203205dc5371ed502e61b9894a816300040f380b880d719b44d04001816207e40009521002201ac15340b180d60004148836306be02c436884fb07be394a058c06b0002064c000806b052207e46c68285104e01e405d872f06c21c9c1af80b081770e842c887111b1a0d8c1af82ff0e72073c39a8365069a02ecad48af3269e10d42bd8a2e8177363403695630ae219cc50884f8816307dc1ff400184f20002031c56b0ade20ac3019521110611343398c0f08d6300a000c00100d6079c03185c52a423c24476406380c602c414280010c0602ec0f3856f00d60354a458be72bd5035609781528177000403180b1050a180c03585210ade01e40f380f903ca15ac4158883089a19cc4cd40b18002018ca4582850c062f9c03585210ade01e403b81e702825bd4add80f901fa06c40e981e5022215ac22680b12c4619cc04a9595035a14ac081817b1146229c45483c707a62f3c87340b18a42262c1d3406380d6079c098800100d6079c142852100c602c405d832e80c7000414281e7278a04043268a3b01b6145451b4001800207e403c806b03ce018c07883a10b2a1664456802701a903c603583ed00c6000403581e702a6070409a886d0b3a054c09780d5a98657aa061c2d50d3e3072031c281000201ac0f38285123100060fc814105be01ac0f382850002531c1d080c30b22164c2ca859904f25224140806305f60bc407c81d3022206c40b7894d04ae0d342b180d51b1a03c42f1857b231e4c8c88a8873231903c61ef84ae81ab158c0048555020a3354298881280c707e40008079074216442cc859500ee01ac142806305ea08740e181e5077a19cc381406383f2000403c83a103ce09e41408591291216642ca814100ee01ac14282ff0c7a018c0e181110e6e17ba031c15703f100060fc80fd03f2050403581e704f20fb407c81d30002001c0b7810b2b36164410f400183f205040f380f903a603c417882f905f601e403b834d00c600041ab88db123624d449b891309fe2042031c06b00c60a142b19465084203540e886f7137e50ca10fcd972b36581c2cd859d022213aa085c2570386090a078c2810216001c0f3827903f2050403c807700d60fb407c860503a605bc07882ff043e095c121cc872e1d03c66b2863d01e2365c04a8aea82170a040f3827903f2050403c807700d60fb407c860503a6042c17f8d51125a05bc4618352843f365cacd96070b3a0792085c63d02160ef210ec1f903ce050435c415783ce2c12098c13102ad07e603581e702a204c60978131051a318a0fbc70b12b5079609a81111a49042e2ce95ab2a01041604f810511c21e42082c09f0f22382c3b940f78b7a16c2035c06b01ee042c0e5810503ca01e439c828501fa04b42819661191a19cc2b5825c825b0044301812d1ca6358437b412d86c60d7c096839116e907960088d1106c20d7c07593b90136095448587f70b8652fc68d8d4308462e02085c0f703ee01e403b810b0a060a1407c87790d1607940008c8d15ce191c33941f780d6079400081f9016202ec0fb41e581ee071e1429660821709e408580fd00d6079cb25410b850201ac0e381f90286141410e88bf01ee531c1428603125a03e40d8856101aa58fc0f284d7021630bc1c892e883cb49641ea9280838f03dc0358505026a041413181f8820b531ca1d40f780d6102c061827901ee1cd439393b9020a071c2818119002209742b58d1103ca08846c58df32ad214920f2c3c11c95071e13c80f7020a01ac142860304b904b6301836306be178c4ae8e52820b030c13c80f727720d8439c81cf06c60d7c278828501d6041428189a70ce204b49a78d968233548436541159b2a396c25e8e4e820b0a1403580c303ce09e407b93b900f201dc00481cb0e5e0d8439c81cf0e4e07141b1835f01d624b428289a70ce213640828011022a365425d8e4e822b0d8c1af899c820b141426c89a709e20e842c8959b0f6221bc21a81190e12264c08a879081ef030c03584f103ce0a1414080f70a06090c03b8079028603e43bc81c7000206c431181052a42262c35f856b0a7a4cf4220844715c214ac2b18a8915de05ee5f189a2820b079c07b8503048603e40a181c7000206c43118779018601ac08281e507e2087c0bd951c87e301ac14283a12c7a16442ca881529122f9c0b0870283cb558c1f885910741041612180f90286071c00081b100f201dc478877901ee030c03581e703ca1074082817b82f61a5c44888c3087d0416140951d020a158c4be946511e504160828be32c41107614283a10b221654a448be70b7d079607c81430002)))) (q (q (ReplayFast.packedGroup 6 0x876ae982830dd108560008369081d022e000808a83f311f420b40d58002078406a81e782ce0d846b880c50b51035606a81e100020da42078d70821f094419040d583f2140c0b381e10676067c06a84a703ce18ac231810f0abd079e000836903c20ceca0e8d71018a0284319850302ce067c0fc80d5094e08540f388190abd079e0b387530ab61b9430e81e6842b1c8c39584550e162be20fcc1e100020da40fc8575016a35c2063c6bf018d07e619d94de83ef233c46841e7940211620f2ca472335078e01f8e6e83a3183c93c93a8839b19448aa41b18d6e4fea098d59f045e24e2051c7290e420c1405141038cba4e32068c0d102060c9c0008a9b090a1032081c1030819047e3a582e72b5d040e0008485152903ce0c18e0a81a303440008a5081a32c740ed811f020626e419281b1151209ec4da8af5170203440e08b330e960b9c1b887ef0f16073437086e308de01cc59480f3013604c20e6c3252835070600389328363121c62941ad80021224528411f97e22bfc1938bea8207040c5898b1c82070cb462340b38986060c08f40a585e2503a002c0a5247607040008369228e00148da80a5247608942db8e4107aa0f7c1e4922f246e48c4025805f0292050c85f80b320621d1c0449239005a040c6d0818303a102ce052923b07be48dc00083d5245e012c1e49231029a48848a38005236a089485f85b701661e943b285cd247a19442fa86af0d4e1e9c9d087ab27ce010c02f83691c8638fc33f81cd085648cc787857f23ee025c304860b005a210c0818877024236840bf82ec832b0004b6240a5a17e06540528f852a4248bc26389ff246e06fc1e09230814b2c2c0f1840b000a46d40289147044642fc0d69233014a48e421d81b12061029685f81e3035a48cc2058005236a01448a3822300865b9481880ef01020604052877b0b8e2a720d6c40b000a46d48a38223086e079a0cad0bf000a46d48a381ad246606547c2822300a20f5c91785c503ca0e7c81880ef082601d20f2c5c524660794784903083cb102c00291b500a2451c11181b181de01d20cac1ad032a00040d88efd08f25b120d6c195217e00148da914703ca102c0fb8f8500023bf491785c3035907de0f2840b217e00148da914704460f5c91785c5267e079e21a9031247a48e4077874c83cb06c47c281e387ae554c91741b1832a42fc00291b5228e0004aa696c5245e01242e19031084a06b633387fd0f5a02cc910814d07a648da03ac0430e761dec2e38074832b48c41e0922f246254841e58f8481670884ac84005835a096413391f7016648ec13d8277247a078c7c281b12062095408c922f000a571c1ed9236800b48a430791470b7a4884158822d084600143168b61019606520f1c1ad016648ec13d81cb287d074612a92288397513c30140b3816607061f18f84816748f40d6827700ba099c8fb826d04b207d48a38e410396488411781d1038240c412a922905621ad41a180b303c20afc3f441d1a28e01249e89030839706b413c814d246e2ba41ec922e838355fc9b3884f039906b63029231035a48ec1e88f8503ea52242c8951d0b36225c0a683cd246d06b6a4581ad1f0906c60d6923d04b2099c9fb91f6835b18141e5923083571954564407b800201ea0d4d48318fa1e942c19566832b2b7c1968b5e83270bfc3e8938109a90636390875d14bd053e0188572817f0d44ae280bf2e26095c536870f292e00c43d88573191902feb89949481730944477403186a200c405c80bf018a1c3c0c78195000e02cc050814f0c05054639089d2829f1e8439785a902a21b1c0a740b980620d4405c817d80022ac2018d713050a00c4554416fabc22a4a041c3af00a601547b140318c861d549688351006229b412b839d0f6100c61a8941b2d82554c04d8083032a063c05980c50a56190c3aa92d105060d440038cf702de074c230803113c905be14285a92aa6056432180e7139600bc16f8459291a13c4520816e82f73ec44db8223214105be0b7897b08f6055a0b7cfb1136e428402882230dda1dba0abcaab090a3242098c257073a09a43d8412f87361c442c889fc825b137c47c41198b8a162a035c06b03a504569fc87be822354fc9fc8c72821746fc9a385b280ef15d403b4105856a1062080c98711a903e65e28b8515da03d674b948481e31b5c46f40eb96d6121452e40df8cee50acaf240dd880615c427940c18cc219e205cc55d034502c600c802100f502be02c80e881470b4410c40999e3a41dc1e8906080f301e41f18edc80f34c2c1e58fe680ef271416e406b89ba20aa031c57713d60eb200ec5cd0429000600e81c5000256740318001069600740e581e702a605441af829115ca548447d406380c603f4000834b000201ac184840b003a07140f1852b00c605342788325039e1c9c1b1873502ee079c14280eb00ee1a9428186cb0ade0a9425181191a2200440418159008202a43bf87830fb21ff41cb811513fe05f4b3b407786c60d7c301825d0a7501ae03194c7003a053403c87390e4e1cd4142812d0a061b2c2b586731919018e00080bf2772007600080bf000201dc00e82850a4206ac04c806b01461f2c0f3936500f20d2c03140a383ce24c2035c001050a00742908077035601e430181e702825bd417b87cb03c6074c06f929501ba1934ad1842d0b2e) (ReplayFast.packedGroup 6 0xb561b290e307ae3cbc16a90891bf23fcc21885db07820f4c86b90dd2aca0844b2890da85ab422484e83d71e5e00041e990dd029a430415c82d48913132c10843eb8b8a5ac21c9c3e31e5d0d961ea90e086c309bca4342638c860e746d7411f8be6047a0e7c03f0b7a04420dec9c304ad040e0af87a910b21aac26786f90b0101d63d488590205004613188c5091212bc9dc84af091200441f581bd00ea33fc6a18361086a19fc6944075837a00442458075091200442e28739039e1ec41e588af1ad101d61f580750b7a344411181bd095e12249a080110b8a1ce40e7948306c204ac21a83cb26c21ec44498e9a80eb12240088d81114234441f5822300a206f400880ef06c210d46db80751d850d86aa98010837b0044aa981bd2af907160779586837b12241f5836506c2110ca95864f081606f40e2819d095e4d04688872f0ed20e4c11181fb01e21eac6bb8ef7110a389a245c4352aa50fae6f684af091200442e28d1103de1ce40e793610916362c9a08d551a1600543d88dd52ad2014410483eb0896373a1f5c38301020faa257d5210021122e1b283612a5612240088d11037a0714aa98d551486342c6e08d8b2682102c21a80512ad2067457188a50e651226b7280108173000405c43d9886a0f6208ac5bb022a4ea2008c0111c8a0d8439c81cf06ca000412b952b08822702008c0111c8a040412780012afa23f432784891b1637046f68df30c1e1344432448991fa00447228101049e12245108d912b8638aa244cf0b2b8636da23ecd8f139511d62ed89d688e3422c84f814d04463cc2231c0e308b511566a9844286b70d6c34487f4888b4adc99b86fb266910fe7d18fdd0df63f6a217c9232831107e0d0844c857f4b9437d92e680e30afc03884cf096e4c8220ec0012d8a25ac2d4441789821fe425f84cd265d104e4ba84c909864ae219fd65f07c60cfa207c3d7145510369b387cd0cbe2f72201c3810a45100621a898287ff195c36285fa87fb000454242ed80960bb21f8c3a10b2255921edc859110d0ec62159017074e102c2139077076241b41ecc96f26d2005c00c89ac87630ec483f43bf8b7a4e3a1d8d0010086109c83b85bd08160ec425e850710661eac3d493e710b24e0c6c99670876b156cb1a43a7881634aca4a83a68763361c56543a7885622f20d8c0070361077e2e288ae82d701846614101871e0402089c16b129d024e089809283bb077c00081dc873f001c245439d8bb227e21c5c38b11cd0e5e0b986ef2c6d061e01183fd030d0e4616d94dc86c7101c2d5840086bf0d7c93283cb1f290d7e1e483e31f150d5eb438357213212dc8c34357896a133c8474343924e5a820c2c18515f640f40bf90cc86170784185433f9e7a0f5479843338c1a1044187880526d6121c9bd432f960245ca070c64908b20ed49e080e08377185c2428b1681c306ec32484590bb20ed41d880e110161d641df430993da1fca0ddc5911041038632487b1039206ec22c83b101c20c16282815286070a0c5ba40e18c921ec40dd81c308b20ec42f083b50bb217940708af30b3a16a477e8049060611042b98ab0860716a4024803301623bf40a6844115620a0c1df844120a60b7c1818965156a26542209053060a26ec46583d50dd50c162da8bbb07a60f7c422902325de4b4c095895086070b7c0c682a91ae2151c27b42e5a782110215fc07110250a9e54382e517c909068aa83c92299084612082bf04220c14ae382bf054e143415f82a71e820844182945d009a40140778303002a00042e28abb0bd6140c5759533086a0fdc22f911728a610ba182c2bf054e3d041f091128607554c15fc3091e82012c88d830300f50a9620f895884230844120c2bf21e90846108911d04823d04142864f060a42e41529005006a42643a0934b0f561e9c3c093a11cd610ac07781770afe1bcc141824f104a4392152c2a5060b4474307821104823d043278305200a10ac73e9098860b084488e860f04823d04327909907c639f4182911a842309047a0821121a608b484c4211865e446c1208f41042242ac1119098865f09047a0823121310c261f1911a84830a9c88d82410607017c1e490fc84830a1415f844521e90846120827b0421090630290fd054e0f2c7a042119b7609bc13390b904820c0410880050606439488e8259054e3d0412a93f72009090688e82410bb6292410c4241854e3d0412c82672172183c84c80390e8209049b3949e84230b341088bf90042189c362865728510c1621385fd222d0bb602e807a857f0f5c1ea8f41054e446a158c04b00f50a9e84c952121ea0a9c211911c854f548487a85c3223a0a9c0ca8049200a0ac4855948b0c4a096485c957f0f7a4d9c3c0884f1c5e078a158c001054e15ac09a82b1057e114ca9090f51b7608141e99113029a140c3bc90d31ade36940b082d5844203aa153d521054e43d215fc2b1146a42ac88184492a4243d415f90b91c1e203c3d683d30662444c110814d21a50afe88e82b10ee2440c224952121ea170c15f8e77109e4dac03d830f0092401215fc04704a2401424388048563548487a95a3054f0f0487e42a584a242e2148c72508de1214603428d838606ec0ce42819082276cb6c8a7884db152c4e442698eb21b32131c36506be0976000828884870004058421f93e6493c92486f92499)) (q (ReplayFast.packedGroup 6 0x16f492e417f8b8a50d208dc04714f9011602280432b4902b69ef84f2813b2af4a034099807a026408d809d03d902663c787a92a3101e6a639553292a004c2788711015a0e6c03c80190b22165445b84a909222ac49d98daf0c861d543ac875d07b2117c0ab816b1062026433b817f08f611dc56c40998a8a3dac04c842b0fe11a1e343811e8d070b3c2bd458b884e329a2a6c3ad062613fa1ddc3790ebd04be6a28bc50a9a2ec2009d553025e004ca638d071fa60f8c993412f89b204ba13fc0431bed05fe14285ef1566121465340138e2200541cd8591077a1364a6394952682554c683868304fe05fc009427f84fe08c432882251e363d9c215862514423de213fc3b120da3f44077822304fe478c03f8625241d05fe6839553298e1c4400a839b0b220ef426c86832b5a0eec2d794952682162c1d8906d22123f440778c6f2b92483c127817e8b1711241f186511e363f5421583330ec63f2437986fb08a6162c7d046839ea20f8c8c140138d0641b488493231fa24ca407780128d070f8c3288f1b1f9e3f54215874285c3279c54c82e0811f538c04746818bae13aa33cc69908b119c6281940285c329bc55282e11521061661193a8815319e4861818501525b947f841858cf219c486140a9830a433c0548f2d0cf2430c24b83c9218906160548f2d0cf2548486140a9a1a2421c21580ef0152093c856807f04fd02a686890870d02431c215867921860f8c86780ef01361a0c3d587810152122c0c24683806a080c1084681a1a2421c21583e3219e03bc01a8679218616f44ac88050c9e112c1f590c48cf3434434086790ca2433c32783c107a6180c86290cb0a0615aa33cc683215a19e41288ff08d07421c02390d10846288233cc6790d030f5c796467987aa433c212838f210e36fc1e083d3123e43140df90ca8ce3433c1f183c91e5a125c862466d948a0a2206fc4fd01bd196e2b68568808312cc32d84168077010401d80471e21187630e83d71445196ea9a84d9004215f43618504835b2cbc32d81ad1661196e142865b14a119a642082d48cc30a3c291465b890a2cba326cb5f1c162daa0dbc1b71d5d1926756958e8c8f4714944463d894e3cec0d24585845244ca197c87d03ee08bc1e0832e826f12946b68585004204dcb3e82dc8c77093c4ed417fa55a05fc836463983d204cc70446378d8e00ba319c69711fd18c628f82b68747190c1d1462fa12213448c5462d916213d42808c9a81b7036c44c4575875a0b042ba437f86fe0e04961462b8f5216249cc46278df21bfc94d46238072596230ed2cb07963eea250c64307ee128426c8dae8adb516c2b144b7856a0cdc28f426d8ada09b4569853315b112d625a84b70421160649583ac898305d427c42b382aa0a1405882b302a2506c4b286de897f3e6c7da81831e61122634b846486b704242f5400980120d6a1a7c34f057109ce1398580882f12fc2608417091244320abc15708ee11ec5624615821212dca9b461183d2543a305c4f30c0118261879319101d01ae289806a8bf73e5c2158f148beb45f48bb44b1800612c44c744138826000a2f8c3bd08a613da2f7d5b70ed10ca65f98bed0652304a056c0ad1f85066e1278251130a066a0d7c6ab1bfa06ba2f6d469109917ae0218d408bc701240c784f8842b4fc40f0834b042a066a2f0c56f0d2209a22eec1352749047e0ed811e8ba7000453a848517ad16fe02f8ac888e7294c59b8473167d01c62df8071220e08422e3c5bd0b7245622dfc0711026084425a9104891f190c247432f93ba477a122c41d048907de46881f7065d16ee2dd8221045e47c220ec41d044208bc81345bba32208a4898441da02e08a4803413182624102008c011083916ce00887868b630044341412d802204b203bc01100ed0b3e00882ce80c7004403145ab802221422d4c01114991686008893e8b3f004436e45538022154a2c5c011144d16160088a028b0700443cc4581802227c2105c011041515f6008887a8af700444e2457780222792032c01100c915d60088614832f00440cb435580220d522b8c0111091156e00887e28aab0044429454b8022251a2a3c0110e0d14fe00887788a7b0044434453b80221e5a29bc0110f290476008811c88cb00442324531802218ea294c0110c71149600886368a4700443174521802218c228fc0110c4d1466008862289ff004430840898022022227dc0110ba513e600885a889ef00449b244f380221612275c0110af9016e008805a885b004421643ad80220eb20e9c01103a5137613796ac80d7004403544d784f6522a265c79f090a58c2263c05f27810fbe41694f907de3b5c66644c580020baa244c4cd0911130ea0180112982174a175c2eb14d6121c5e044af843e2dba248c4911919126e0008a9a86df1fb41b74315802202c42d483150551125e025819487271314263821086cb10c42cf41ab8cae195400381ab1b5e117c02481c304ae0e7c16442d58c86538c4f0400385aa43541b290e10b8a3c241b290e105aa43547f980032a423cba001d08921c6517c3d5878121c64f5485790890b7a00fc09590d9085603bc0018e6b0f46205c16a90d506ca43842e283e121ba0f2c86b85d9282a196cab9836521c20b5486a95332a6a134c86d8497093614e4aa9843521bd0d961c982d521aa000477e83c921ad) (q (ReplayFast.packedGroup 6 0x4cf4aa5868f016250744c682568d1f3b142f194e88d1737e4a4482570b36066a332c2f90c8f0a0c1fe464580020a0c558463da9c24cf21f9c6f907e50f467c383d12495169617384ca87a30f44920411588620452201c1ef080504b6394812c83af156c0eb410182021692311c0470c45104e1428412830f25c40c341d183e20742234c5bb08d104b6390812c818704cc06145e1872620f22bdc57b045213440fb42d38e360b4c2a6458587ee28d22bdc6470bc208bc2c24229815215ec1178229210515ee84a8221214d150e5d8848514d114b65098956839b07348ab4495800212542958ab10a5a1b8c3b4452d890a11dc559854315551256296828508ee120c24a452d88ee1214556852d155506e60dc81c90af5178646691928b9b000436a8bc717860a142428a6e8b7f531c0aa41a983520a1403c41a9850a055402581a88b635b9401740fd81fa4e24b1c457584aa001a28fc9d503fd11965f7844088c7528c12b44599282223c3f9439f8eb215ba191c9df03fd0c2e3f08d2f21e6132497941ab83561afc00093892a4213ac1918759000202c40d585030bf21c042be8369018e17dcab186c72a420b545f3851f056a0bf60758aef12c506ae0009389016254842fc830b0d821c0427582fd03560c8e28a8aa883571b042fc85f70eb206ac1cf856b0a52341217ec5f70bf200041b4830b0d8213ac17d846511ea1c040a082fd271254843ac8353064615d4554839f819a124a191c4470a2a03340cb430b861600040db80b10bf217dc1b4870104f6093ca458be7073e105419183350d1d0e7e000827b29162f9c2fc870101621d6428f82b5000217e44b0836904d217846a8897905210c2e00081b712c217e42fb875904ae1c0413d839f2a560ae43d8829085eb588c1b48462807700ec3dd8f4b006a403a070c0e508a603841de407580664d0408085a505ea17342d8830b0e2210d49b095210b2258f42df807508b116fe17a934102021694a908599ac7a503407f430b820216949a082f500665484a63963d0e3e5bbc31e8443281a0c2c1fb80fe86170e842cc83ef01fe0c2c01085be8c7b18f4021803f1ffd18f680a803d2125173627882f50d9e04042d29521268116c6b15804312e50bd62e685b1020216949a0952100660bd407f85df80025b2a2e6c14d268116c69a081010b4a16c4a90814d05e916c69a081010b4a1d64a90865889eb2a0c41f84f5150116964c3900f007a422a28dc51b2975074ea43967d0cb10256a86809503a512c672c8753069a274a237cab11b5e2aa2209c6450c8657b21c4c7b7000e1f2218ac0190a49080630285df08bd06a6248815d1561057e15b8a7082bb0a14786410385722a1207fc0011575013e21b8664803b0a0c17f400b87f207aa003c001000e002c02593610b2a1c440a08147029a125c03d84f900b2007415b82f10b625754274804f08761c72027c17302ce1c3c06e83ef25610076574800b029a548400e84130e1e2d9460996a313621be4651401d809601ec005814d028e1c4421a80110ee212c453f846f1805001e24b800b05f6012c0588711000e007421a846305210076005804b26c2164417b940f2a420bec0a6859708262d946058389181d002e02593610b22548400e86cf00ea002c94f83c92575002e02593610b220074a9086cf00ea1c4400584352a42013c8b383c922b901d61f886ac809f5484367874700ea013c825867f254501d6819867f2485013e3a3804b0e221a9420593610b5e08bc32883c9035203fc823400b80060ae4a90801d0e3e012c9b087a10b5e1a940278075256e4924005916480eb1be42678c128017000c021952100964d842d7801d0d4a013c15c822f0402040c03a87a325562ba48e6863d0016488a027d2bf249e4af48b5815f045e1e943b28ae91b86474a00ec2b90006012c38893610b5e548400e84370876102c02785cd1586057442b87ad1066459c744914882bb4eac68092a0809f4afc95e916b254e1944021815c803b548415c8a870d52000c02593610b2a01ec574804f029223cc4878a5d003a095c2d2831522d6001408380988b4b0ae4a9085a50b9b4aec744924c8b4b548415c8a870d52000c2d28e89229221cc1e4924507e249022d2c2b9000654848b3924b239e21cca4192ad0f460fc431e87cf253a169491241fd829a23ca07fd04f07e24124001807580ea1d3a00ec01d2096413412b85cd003a412c819900d045e16dc07f81fd0f4a1d9468e45cd8b921734810826729110076a90904505720004001904f09a2258a005c7cd0f9e0af41148e6100160072335c6cf2a42055231cc1e913de1d6c31c815503d200040db84f88c7318e40aa8961036e180c02584f717760fb442083d303ed18e600081e90eb627bc301827703fe06dc31c853d20d20baa13ec21904fa0bfa2a2c5d909b254d41db8021280616543358da50d32148a279c5d92b590e8eae1800284cb07740ea8b2083ff09947c881ff24f60e8c9ce807a874709947c8804b24ae234c0ffc2651f2207fca90925683ff0e8c32b82651f2207fc1e092610bb215ac1ae8600874707fcb58939084cb01b47c889fb00020da4279903b006a5a741e580ef24c20fac055864f074649f413d842b0c0a454431085bd15fa39f44ac91fd0c0e49b4132952a89e73e4427983d724ad13ce0ff8f088737) (ReplayFast.packedGroup 6 0xa141b485372e0602f42c885c5029e02442a1808f017a195414283690a6e005cb8185910b8a053c01780b127121d54254857d0dc60eb438484e32af611ba048c285011e02f42e2802f016219543aa80910a4a1b8c2c04253896612ea048c017069a023c05e85c50caa0a141b48537002e5c0c2c8814f050a094c820809084a700bc14280b104a6034c1544253a85e03ac15388b9089d053e142802f01624e243aa8367088e11042958547095210240a788bf12860bf20a7c1b712c2113422f8d650862250c1ba8be31132268a05ec655002e023c14287550c16180438285d9029e111ca9080bd2d7227a40e0c45f052102f604787550c16053c37286e30e5219543aa97130179053e30085d90eaa182c37197030caa0a141b4853706c611ba00bc7550e1624bc0a780170d92110200bd45d002e09ec23140bdae060a141b48505026a02f42e280ab28ba0c5442340bd850a00bc2209389016214540ba8529017a14fc2ec8ede829f0704b8181510eaa1c2c162808f050a053c2789553005e4e24058840713de4cf482986df056e2d845f08a7b150e2fc408fc689023d053e0e097030eaa0b1404782852aa600bc9c484070566414c048ca7b090a2ffa047c08f2aa602440a7808f09c2094c32a828506d2152c3aa87050c1617142a18655050a0da42a587550e0a182c2e285470bae143c255857d01ba5b240588fbe8957195414283690a961a841a68e0284a7195414283690a961d54047814f09c21c1430585c50a8e14dc25586a104a6380a255c2850a8612ac01080b10a91150e22684ba89c3554c2a7414f811e554c27080918eaa0b14048808f0caa053c2b044f5a8aa285c29044e18122023c1a68655050a0da42a5854706e614ac27882df1c061a8444f847b09e902460478655050a0da42a597030eaa1c243718655050a02441fdc04109750246248867508dd023e32a8091011d064e9c08a5e81230a141b4854b0eaa171430586e30e5202aca90840b0c9e1bcca2e801900661494a5d88ab10fe16f4323408f8caa0a141b4854b05be1d5422384410a5615742ab809107f6023c058814d0a4a0a0c226819309c203742a1897b090a334463b86871989064e1428283028e053405885d90ad610c434e833902e9023e2238441050a19541b4854b0aae02440478193058e1764ad9803b0a6e5c0c01185af0816193c37986478afe18fea9288568327195414283690a96141426f85790a8e1b22047c655050a0da42a583e90a0a0a0c069808f13ee064a048d7030812354c00f80912712082429083e88be324042a34339867224ba2f5c34d2d0514de2ce85a30b2a14dc6d2440f89a2103a2d4c64719a5142e2d0848709062b12246c48d0a1516866678001090a2b1a2cdc28906e6095a2a7c41709750ede26c83b680c71a6c03188948a5b281c08041c7838e14b22a0c33d10f114c612389da897700040ab4431823a17c2174c1c32951018610b8061040100362e1945f0bd61eac006878105d1104e28884ea85d310c4a5242bd8cde104a15dc2bd0a6106be2438a208203040400085410cd904067e183ed00020534b1085410a9e190ca06810102630b8424288e28203153c321845f03863f0c1f6854129c615cc6d788c1000205240a6933d0b42166c080824f0592066c3e38ed5144904067e183ed0292153ca71864308be070c460814d267a16842e4887d0b6a0cbc0809621097615049c787a727421ea43ec85730c9e13c412b83252a4604c4ae1863f088e14ac2d48c1d05160aec4cc82e92746217c07cd41701f104c62da8131035e24e231fd52310fa3f0c1f685b500020cbc080814d2c4212ec9c787a72742193cae1852d0b5308bc97793a92415153e7e183ed000205242a784f90a7e09ecb0b454f8002153c55445a584f652222a7cfc307da00040a69621065e4e242a088bb0c7e503434685a50fbd15062a096210506000416f832f02520d2455893ed15750cbe7e183ed00020534b1080491bf20cbc175454187da05347e144bb933e439c1e490f0882713647599534857b0a8c20985a8837f181416a41a58b460a841264161850a0da43608414824b030ca8e4005a32a001415892f3024a0f5499d41258a8208449798161024a4cac0df83c1261905862a0814d251608440b092f3044247d45d08dbf078212ec9868457265505869e0800580ba47d402f930d00b215040a6853f0a9e4a2c110821102b24bccac881250f464cac3e78a4f05760af4002866f02c206922a7c05f261a0054a2e83c9267515062a0952126764ccc1e6849726190bae1758f0d0d19150697983d326650ee679284d11eb50ede1db83b90b3a3aca119c233045e08b478f4535958a388c529445992da3c62184c94908b20c22297ca67141504be2a7812f0a5614d45d8852f0d162eba29ac54f025e14ac2a08535177a1a2e0b481e106a2067a2a7c68b0d1e153c5d8468f95da1a2e20588dc8c8f5214ae5947e876b219c282434f869e032c635837b800211ec550434f97ea0d2c5fa82b90f9605a45fa82b72c6a0d3c6418c77172a078417882fb00de32042ce85950cee0dec0a683a108990dee64080011542180403985f31fcd0d3e63b8bf5172a068c05f82b7076a1134018834f029a2bc21a3c24f057104a61a386650c8e0abc1a3800103c219941b481290c8e0dec39082770d16))))) (q (q (q (ReplayFast.packedGroup 6 0x105c0418031011e0b44a6e805504de0d8409b80210a1e116c261408f810600c422693fd2df209bc01080550afa1b0430882d88107176c32b865500aa0b44360827c80d3281c1b1805d0462011c03480318d8a00c41dd4069843601a43d7836300ba08c4023844d082e0eb40d0851110c200c42b1405d86fa3eec79884c91f650046019814d0022011ca2b805d0bca4d4405282f70be62a1a02ec033029a00440804055889a105c27d83ad0a2205ba023c9890726347a008c001008e0e4c00891e90bb6522c052805d00a90046226841700220792023c001089a105c4b3943f05ee011c44480b11b4a26442d9404792ce011c02ec41700ba176c3d7943f291619f420f86570b55011e00080472146176ca4580a500ab538cae04047a3ba50fc2d381ca806708141158223008e0ee40418417089a023c019968900aa02540f2c17d0002131c058856f08c90256000844d0162180c2b78597280501562268011082d00ce10282230106023c226841702b2089402a90f10066004632a865709f6000405880110afa1494271841280fb1bec0a74033a1da0c2c20b815902fa102c04a8033130e065421c90e721d2112c03e935b26c5025618590ed02fa00042268417077e1ea43d38859274201f4874850f19f20d5485d865f012a34d437d867b0d4a180a04ac373028e050414480950c76102203ec17d08160f9c30693d31a66095422040558616113420b81ef0992010c4c48287094e15ac915837f2586041c32f805503ca1e8c3e687610806566403e86070c1e18341809209259e54ac2879512850f0004185844d082e0a1c96184c72b46138c0589055089218241cf92ce850f00042268417074a0a1c32a865709f60046058814717de004423c846e850f0e942cb860283cb080c185408f9f665a54514408382b208941118205029a11c40bd8fb714521b1c2678fb52b8e088c1128fb70a8a3eb42e883811f7207bc32a865709f6020c25384a329563e0c2838faf011e197c306844b06b1020e11182251f6e195c2a28fad0ba2081426984db09d61444b1a8f8301060c0400b93dd015a1802041c381050e5664307860d0fa607947d788031f9a112404143b9808e081448f8323104615ec23180011212195432b80b10911011e1158225044608141e080470152247c191857b09a2151493440478782170c02383930772105c226898906160df400080b1028e004402485e1081e134487c856b2b46138c2248609073e43fa207c00101624c0c2b595a309c611241999313073f11445f78529073e36921dcc14d02f60ee42a2840f0c390ee647584d1067d0df61c98a1e845712ac1b1814d077208ac4db84c106fa45ca260c363029a0ee411589b7040a130429785450be913061b1814d077208ac4db84d1212a0df62a2837c8957516405444898afa149426d841286c70d8c317917088c715ec577848908c6138425584c1077208847b184d11e4d0ee61dc8f4a895715bc00080b102fa12ac4b081b7280612a420b853b0d2a536c2ab84c71051130627084c11451138611682272b0513061dc84b984423dc2231c57b15de12242b780a90646000423184ab816219c2244c6030af5118e48484d113a10ca624a9416821b0c9419491e50219113e2ce85db196d0c262b48308886330d465788e517610c261848f6a80d701ac254440d8b8a18021bcc6550cae15321bbc2cd06ee0de450a43e9819652521cdc65f0f721034a4f43758eb205849d943638726422c2649176846708cc4f142fd816213e49c4817485b30c3417f83228567188c9c742a7ad1e273a147c51900e107d62ad84408367258422f416d808628820a7c5bd120904ee546848518610116022908a8273015c9b040bd8b860e6a032c69727f900c600b81190bb6005c3018753006200049c4817d1bf25224a1f82f706ce11043298cfd134900c600b86030ea6019442093510c0a01a410d82cb027e15543728031069a35f430140319316180c38780312b8e349470d866280cb005c301875303ea0fa4ae386bf00ca04e400a8021027657143d080bd15921b942b88474827704e4010801707d2019430186bf2b8e15bc19e82a908ea09e4a7180172b8104e600b83e900ca521ca7182792b8102f600b83e92b8e00c2032d5c7069a0ae2018c2790205005e00b827b27fa17ac00b85db0caa1d5413d94890c0a02f4a1a85c507d24ff4a43813b0042034c01884ff00ca0b64a0f85f102a1019616883ad02961b8c03240bd802e09ec9fe828506d2122200fd487037e007c28a408f9f9624f200dc63105fd005e00b801b0caa0a141b4866104aa1c3c2fe852b02a21d5416280d3050600c4047814d05be13c404d80bd0972064a05ec159050a04e40bd80bc8273283446c8fb1214226dc24294be817b25ec2428c5b19a231dc46b8b3e811f005c00d82550b6200c43aa8285271202c4024814901a60b14260401b8caa005c00d85b1002e06cc141875502720eb437185790036023c6d29703002e17f42a383e90bb202f40b696c8817b4fbc0c98965017904e600b825502a102f609c82b68037005c9e08059050a4e241b4804901421d5412a84c72a4202c4162870b0e1e0544497858309da05d400d85b3089a0acc4b1408f802e0a141b4828f0eaa09543854017850a0da432a808f002e1984048c1ab02a9005e32a8017011e) (ReplayFast.packedGroup 6 0x38dc06d93c1028e34149f786031b4a054400e806f27da055a06dc2b91a0a036a06ac56b0bb23414206406580ca11d2001cf4900063e6c7d48fab08460e8a001cfa901aa04ac7d580031066048c3d5412b9f52013406a85c51f564da42de843b086e3e947cf86f90ed6215c3d688330005035606a816d2cb609440f2812b2cde18943e1412b9f523c5c215803f007219442db819b02563e7c21a8fa50e863eaa0f2c07912510356142827901aa13120b6d65b1f523dd401c865103ca05b400141e5881610aca4a8f16833716dc2c695931e2d048e0018f17085619fc7cf812309163e92091cf170302048c2678faa82a71d6436993f504f618ca092c0170eaa0a149d989b50521045619e86e50e19041e0998069280d02061f785631ed500d601a9163000e0f847a44035806a403404096e50071026e1f18038806b00d401c8081800e0f8c7a44035aaa645ac04d80071e9245a401a8435147a45940d185ad0e1e1be4029c00114b500d68b591690b72000c2e280071e9200d404d915f00a60e0c040860d22c2041c300817f0156172489290c903de3ca2083d16b0d4a22d2029d16922be18348068053061e11241db85ca80a7014c806915f010200d44038809100204540839145094e13641e5915c80a70144029912508ae457208ad15f07061d9c0f781f30b0e44948a28457094e45742698793075d00e601c8007252e04948258425022a4af2092c039000e00040f24039a57600e4b378125098900e609284c52cb604948b38fa700720004492800302a6412c077819b256e079c9028c590b35079e000826705120ddc2008428833716f444587810f564e3a0a9c00322ce596c2de8fa7007200041289205271e1e8c9b3936b02a6066c1d38427011a4adc0bb83d906b64ab20cdc0011c1e4a8c1f4808c82a7549c951885d08960964302929c824b596c95d8fa722ce04948258251240a054c1d38427256e0f6400192ad10e64af20a9c64f00722882092c27b22ce4aec2de864f1f4e00e421580ef054a4a8c09280d581aa59ba092c09b22ce4aec2de800114ca572421a94f4822b000c9c387fd0f5a20cc8b340d58c0a1f0a034c0d500d2102c14284910c865b2c0ae804b20810356034840b04fa03540f0828503cd03569d1828501aa09ec09294890b3a02c415440d5a7460a1406a8133016218f206ac283061901a60f093a3050a02c40a981e7054604cc1c382850162054c06a8069022a4e8c31e84ff1bf22ba43ae844712bd03560f093a30eb2035415d84ff02660e1a0a9c15304fa032c0d5813c82a704549d18283061a09ec0614069822a07849d1806902a60a0c1868133272a0c120a9c1e1050a178c6b8828501624e8c15182a9026618f42ce85a480d309f43ac81e1050a178c0d5938900d2156447b4115822a4e8c0658153050a0a44223864300965b2a0a9d3a302a6032c14280b106d215640db82910c865b2c025891f0882088c2528bef0336140c6d241b7850a258a0a9c285271207841b481b702a607fc3ab805b0bba02d455e804b01ba15742ac87590356035410589ae822b078413e8115036e2584161411586160cbc27881e105064e8c08a8a2d033904561a881a902ee05a40c884810c9e496481e9283049e04548ff432f89e20a0c9d18a2d03450c2e0ae849083f3382c0fc43019b4a0aac69f4131850a04c2179c75506cd0b969e48490858714fc27b862d03fd0a1ea5d849f0a090576024815c84fb1244321827d0092131c339427d83561d64137d3b30921086e10d813d2a9606aa115cb0908d62c3210dc22b050a0a0c265868d0fbe0b9c6d2805d2b460a14058821b0d4257aa10dc285026a02c44b894db09de086c15a422b850a0a0c265868d0fbe0b9c0cd840b2a96111c2208cf90be626f20cdc285056a0a4408082850c865b2c024844107f20fdc22393b30eaa09ec4608453045604d401993ed04ae07840cd422b827a0ad414188c1183a0c3402e42238cde086eb1a8149043610f422382c30a3a016a10dc06b19f2016417242039a9253942b241e580925b14197407d840601f43d4858907b5072e32181c18a1a117a0d0ca070aa105be30980dc826f3b94b0c83dd1b65022e24b808b29c603fa052c001056a2a12051c00109f1020e04180a3281a02940344061a9c60182051c0690146029617d83fc814701a432182fb011f000414840838b8a1c04034800106d2020c2a5800106d201a421685c5010617dc16086c72a4252349f8808f0ac602560f0853b0aed023e00080690d8e5484a4682fb0381020e03486c72a421714a46800106d215bc1f58979157501a633580690d7e020c39584eb25a9020e28180692a421434a2e80152aa610d457580190b8a1d1c0008abb0a46504c361800106d219842fb82c10ac607843e596d3096e0a42034c5030b3201a4286963d0106117c21a801280d358f403440838a1a1ec2034d4c7074210d4b68405d81ba14140ff405580aa11340a6817b00b90156226805504f6028c50394ba80bb0a0c16f84b30a5638dc326405585ee1134141814d04f60b7c259852b1c6e4ff4578864c808f10bc00140338a8e065c2b14031802200cc1b1945700ba08c4023806900624ff4b7c826f00420154360827b0c0501562ed844d0cfa01541ff9402806300c420b82d129ba0bcc20f84eb0c0500c62ed816b089a)) (q (ReplayFast.packedGroup 6 0x31626c8100814701dc05d80950922190c2af854701260224141801d120217b204ac0bb0aba0a0c03b809505be14ac04480930ab20c9419d85ed09e2028c07480c51c16307a074d6fd1345028e05180c51c162f140ab8cef01c317cc43840c5869e12140a840a383f20e1a04ac34b00ed024e05d8077032216cc0a680890506024c6d295210486025424880e72916252c20f84bb132a1a841bc84d4812b024ca908243011236940a680bb0a560a0c16f9539089a025420f937f01ba268a04ac08900ee0a0c4a54093829a022403b834b003a0cec05d81910b66024c073896903c2016c15880e107d9024e03b81e10176064402d83610b6609ec0744089817601dc0c881e1011216cc051827b019a0c3a03bc0bb00ee020c3ac81e101260efc0d583610f9609bc0b488f6812701dc044c2fb011e1d6406686432766117c36393f1012901de05d81e100ee024c2488089031e0efc06282150a42038c08e8251022504760498077038e02ec044818f03c20bc424883bf042a1484073853d07d20adcaa7819c8127032c044c07705e21f2c14a827b01260ada03bc08900ee032c536810da792023a03bc089019629b40f091e5003a04cc1418077029a017c6b2818d04ae18940c940778f96059453681e1003a04cc05d808905064fc428286a109b2043421a8257059609ec52f81a500ed043605d80890aba07843e593f109e214ac14182df00aa0d8c506810d00e6000a044c28328ce059c06281630922059c05d858308a628d40c781e106162134096949501120474141802d038e297c08b819d82f612ea0c6c1e10d3a139c1de859d00ed059e53687cb092202ec4aa87cb0922190c05d97030ae6352a0b1c28305fe124432180bb02c61f2c53682e908c21864a0d8d4a82c704cc24880bb0b0603941e280bb024a04cc0f083bf109a141435082868177059c05d81a31b521e740c6841f05ee067420d80c5092209ec321816311820e8c249860515824d320cec169024a5c0c6d286f109d61a84047826308364d320c6c0bb0f3a36a40d1818d05f6067436393f1011e131c9e4419d8eb202ec20d826e831b09ec14182ff0176059c6d48163034604943ce8ebd092205740e3820106023dac8948de7092a162a05dc27b050606dc0a681e104aa06740b2815b10620a341a8834b033e0c940b3864f05be05dc05d82f7031a0a2c34182cd0b4606940ee8493269a4d04205822304c20eac89480f70309088e2e6822306d61f9c3ed82652a0a2d72132cb8b103a2efa111c34f090a0aa20eec455092106360c6834b011d063605d8255051a0d2c0cf864308be0bdc302818d276502ee0db814d04aa20c41a8834b033e059c00e87590aa64ecc4188351017622720dbc19f223209541a5828305fe20c4146816703c209ec4b4828f036d067e32b816703c20d4412a819d051a20c40b280ad033e5c0c20694650922101c249419f83561b1c9f8416783c2059c0cf8255033907561d284830445046e0ea81dd02360992217c4a7136d10a635880fe844712141114061a6a2018201ac03522b51096b4193fc883f0bc408344158ab220c2207c355090a332463b85a9167d0dde077903c84b7096c89a435b8c9e3f847aa8a211ef9079e4cb847f06ed04ee15b813b003a297c1fc835a82df05bc22c842b1f71076e13d801e82df109422c411b83b6079a022c11b0c4601120afc92d02dd04ee496815e8003000409d42fd80020bf2204c0010a15100600086da80c724b403143ff800214d2175c00105d50fd6000846e87d700043ef400b925a002a1eec00112c509960008264814f24b40534079800201e2136c00104d90f6e4968660878b24b451940eb800203aa1e0c00108e50efe00085e28777000426543b9925a1ada0ddc0010375031e49680c6876f000450443af925a211a057c001015d0e9e000883e863f000418f43a5800220ba1d1c92d15910e7e0008a2481c724b40714393800228721c3c0010f090b8600082e0816b24b405a4383925a1aca1bfc0010d190df6000882486ef000450d41eb925a07aa1b9c0010c2d0da6496854a86cf00041fa4363800225ea1b0c00127110d6e49683c486b324b447a4355800220da197c92d0829075600081d4811b000404642c1925a0b0211ec92d04790c3e0009616860b00046fa42d980022ae2161c0011cad0aee0009344814324b405040e9800203a2016c92d00590aa60008a62854f000454b4023925a008a152c00114e50a8e0008a768523000456b428980022b32142c00115a909e60008aa284d30004557426780022a3a113c0011515088e0008a5883e7000452541e78002295a0f2c00115b5066e0008adc82db0004550415780022b620a8c001154d04ae0008ad08247000456741038c7e1d2207cc003007208c401a409b8136000a078c0f1044e08b484140f1939a3c9206dd15904624a2206ac0f112a603e2058c0b11f3212e47ad40b1ad220a9a037c0d50c0609ec278806f016203542ec80ab057218e4272890705b2226206ac4f100de02c42b584e304d2000408140b18ad6138cad1805f000254849e080b101aa1b140d5817d0882114429440d58ad6138c06d805f2782180c1418a070c06007427584d501aa064a06dc0010162017c9e082fb056e0bc4b7a8da5055613ac06ac31704ad01be2b595a300be13c4000937f01aa) (q (ReplayFast.packedGroup 6 0xd54039809e821f014c32a865704aa0094022812500ee0b0c182825104f6074c14180770d8e04bc08781c703ce1274b7e84ba825f071c141807709e2216c08781e700060ca40398156821f01dc36397031b4a0adc17882ab072a06f42b383fb1b5d02de586848503e502ce08d83bb08020facb1981632bc608aa022c25500a65b9402282c701661bec05b83d707a610fa05bc2bf07c23eea022c0532dca56cc02282c68167000c1f083d72525011632782511166183c022814e80a7043ca4a8053021e009402a818304aa06641788283024a56dc0c38251072e071c10180b7026d014e01281990b6a043c02a818304aa0bc417d8283024a193c0d181a51e960acc3d587a727ce4e840cf80530ace20640c340539e623ed425f812f0dfe02cc0298b271622047c5aa41a58346009408785b500aa060c141864f0f360acc3d393a10846067a0d1cfb907aa3f920c8c1912251067e0c681ad065a15fa0c1c025021e09540cc82f100aa0c140c181912cdd060e08781c682cb173405184fd282d043e0128283024a0154087818306fa121430f410f821e09540cf410f824a0094141805503760c94087817307de0494012828300aa06ec192810f033256dc128831d27e213c414580c90772070c13d811b05e20bec16f816507d6190c03087b108723daa0b2c1252ba617cc0d181651bb61fac43580290d76058c0c5961e82cb04940b28c830c861ec421c844483471214b578e0b054a20e4113820705ad04de52a8136833f00d40018231007106660128055050604941cf818384aa026a087d5b7021d00960128759030658f432c4183804a060c28196e5005e19a4aa5808e830700943ac81831a7219620c1c0250b62054e3ac827b02a603ee9fe86970d9902de039826c804b060ca4a8437016e03ec460804d004a0a0c05a8a35047e064e471848505c102d61f580b506fd060e07d81498a5a00ba07dc025050609ec12a96e5005e10940a180ea80fb36340ff4025804a09ecb72807d0c0a44bc12a81250e8e0ae4257407d804a5b94046828304a209540928747292a56dc065843707a2504c190852712a60fbc1c5402584f609540178a07004a195432b948701f601f4010891f09120c8a012c02f140e009207dc82300fb011404680fb2b4e193c1eb925f00fa48fa0a1c93b070d02d617383ba800b1bfc37e8004813b015408980b5013904a61f283cd1f81044e02a94068217044c25440fd88560a7a060c4430ac6128428240bf94422c1a05ec60d0b7a4eac73e88570f5a0cc402140a586520db4652406f9fbe0f3c9964043811a013c02d80430c9e01bc81a925d2296497c820803f28be28843d391f92742093c9d3923e80df010c034864f229602f492e804901fa06542059251070209eca4591b904a209542e8925f23f248fc30781d10736197490e80c124a9010e8a5804324be01bc12186030ade02a4338887324a901be0be8447088207fc037825d02520d2459193ed095a0d9a037c1ff01fe090c2b794e301ce192c5f7806f09ce1422021d14b24ba02f40be840b04a2095492f91f9247e1bec08180430151016e046804f00b6029407f84dd1bf20184099817d088e161408088890c4a35940198256814b07dc262405b80d214b40fb81c706fe0bac9d980490eaa4fb2027c08d017e013c02d406b80f61dc407f405b811a07fc1ef84972a420f1c932404f80d602940259521009e4554388840b086e10d481f928101521be40c1404f814a548424b82ed0562052402d804f0ca201e41e48241081610d48dd8225048240dc3a29262814b012ca90928907920654934406b815201ac8ac9271014a410c3a3928504fe15d2052d5212512192424b926880d7042ca6383f1009654840358443014a17bc6d7840104aa087a052c0ff05ea045c052406b8742165412182b102920164035410b81525484025810b0e8e050c0418193039a453c25e85a100ba23040ca84ee832721cc935867f2071042e02595210326125c12182ed05ea042c07f86f9024a10020c9c04b05d502fe0469521250e125c1e49266811b023412780be8307133c05d408d811a3c5412a80be811b3e5c7a38f7303323e4c04680a90302073c4e38f98817f3e5c05f8f8d03323e4c00180a904fe3d1a05fc0a903263e2405f8f952dca000c7cc8f970b7206643878f9303061bfc0468f15034600f43a88111068e3dca05fc00303323e4c0c181931f123e5c37f808d0ca202fc21b8f150dce215c3d68ab71e8d02fe0d481ad017e32aa0ccc1991e2a02a47cc81931f123e5c7a3867f1f1a10d41ec8f8f097a12ea0ccc1930e8e3e22046c1931f123e5c21384110bf63e4c7c683d9011a3e647c78177033202a400186fb1e563d1a0c9cf97071e3d1c7cc8f890152108cae1419184f6085a0c7c1a9005d063624d848518d5061e068847b06e505a60f0964a82cf07f4b3740358f1200d20b2d52d02d9058ea94826682a3190c1ba404f809e0232096c6e50a81002e2c9800a823b00147f441138582061a074c22d0c29002e2d1800a817716f4a2f862b28f1028e2e68b73055258345cd40898e8e1c3a03bc05507fa015403b82f905f60bc40f0834b01965c4c98a91e5052a1d7c12e826b003501de0be805580ee0d2c04a8093011202ec14180a30bda007428286a10976071c03c80e908260152074c07915e2) (ReplayFast.packedGroup 6 0x114008801d011e0184029912f01d5014e008801d008a4ecc3ae830d0c8615cc002839f07110116008801d00025c0c047864300c20a0c12b830d04f6195c022806d06c200141218043049a1c6c06980a9073e4934819924f06ca486a022c643002200bc05581c080230a0c0084029808a4bf2008c01100525032019c013000a0272016c001000a0c1a014c03300220becb1e40218df600665058a610a5d004632a802d0032008402980290bee17e4029842d05820da40098011069626ca029c0010356014c0174029804200b40b0842d06d2004403b83528023004c00085150882025c0084021805a008400c802905f600ce016808e8053023c1bf80010356054cb4f80b10c421d6436685f9002612c420086f90df60d0c1278693086a0ea200cc019005a0f6c35f8523065e00cc363800103560dfc2fc85f705821afc3ac807500ca1f74303855b0051019615a808e806717e43ac803304f655cc0e940338bee17e429182c10d7e0cbc36383db00661f7413d806480671afc3ac8013000207d200cc0010eb2004c27d823d003200cc35f81f480a71d640294019803200ca029c27b01f500663ac84fb047a17e42fb80130a46186ca2e8019021500ce0198001012100ce2fc875909f600842fb86c10d8e10b416095e1094500862fc85f7005a1d64104817100421a541d682c10a4a5c1c0b88001035617dc38981df0c6d00b63ac8643276617dc2fc8053085a0b04019802d00ce014c0198759276617dc2fc8643085a0b041b483590eb2517400a8d050415019e029864300cd00ce32180530066019e066845e8067190c3ac80132766000422083f9047a13ec02983590bee17e421682c10592111c3608edf1a0a54cc03380330021014e000875900264ecc0d585f90bee190c03483db0a46031c1608053088200bc1fc82d500c21f74279817880a7014c034c75900264ecc2fc835d014e0fe413140538eb24ecc2fb85f90c86148c16080c707b600040d5945d002a194c286820b08bd012600980ab006310d46d7402d862a5172014c0130816000432780b12d3e16e43148a0510aa4f9c3c08029275e03c40544029a2fe4044aaf8f50804b000432783ab2252098407b80fd071a3c92009c025005213c40098491291a124a014c013000200a48298079002600a400085ce805300a43ac802d04dd00a6014805500520a0c0c682df00620bc402484951c150126141818d04d22e7c652811f185900c60188bff05060ca40c6403180520a0c16f80d1132e28b408a402daaa6009432a802900260fd40e382cb073a12ec16f803109b205ea014c013005228d42484029804a063a009c0250052004c0168a0700260b54248404789e22eec2e694dd0a023432009c013005200940a44013805216fc0148491004a190c00981c08083020c28240298922190c014940d092200a4012864300820a0c0e395b70ae6011c00e805503ce03e41848643140e0b3422f81c30831011e01484910c8615cc0e3802500aa0bc40308308808b04a403793048083124401480250c8615cc0e38101140e015418440298922190c000828300aa00a40a8836905f62432014d5530cae071c014849104f606fc02a8283023601040e38da52e0617a416f8643000213c4022842100921a14a0f8047014a0bc40f34049875a075c29084530a36285a023c6a309b6094a022d703004a13d4287819c8083011c0c6402daaa600ba012c001004a012c016804120820a0c0208045008f11dc1bd4045808211dc13e8041008a11ec148404585ce071a020c02d04fa0014020862d008e0c0c322818d12be0124194804480930c9476880d0808f010400281ad005a09f4054804705060632023c62d008e32945cf82690d0e3262023c0f306510106020802d0922190c0d9802d008e02a4036804304fa13c425d84cd09a20a0c0c683b71c1632940708b9e808f010400281ad005a09f4181864529ba4e540c6895f09e20a5c25d80d12892011665282e7173d010602084bb0922190c13e8005004a012c28284df09b212cc2b085690eaa151c1624041805a01b402280410975011613e8005004a012c25d84170ac215a43aa8283058a0d344af40418a3e010a014c2df005100b6012804b029a0b7c0e38029806212ea012c07b00b2065417240118002095a002c05500d10006012800100520fac092840109220124175825500225484003843b000a17cc2224011805a0004012804900f601641b080a104aa0a0c0a6808f05e216cc15b831905be024c08d802907d60eec6ed87ef0fca09440ad82bb024a100417584c70486004408088a9114636942758dbf072a1a8c31382d9091a13a2016c029004a1244000806d050602d4021838f0436023a014c0290002009424882fb027a548410d4029811e00960ae800180a65b94029802d008a009436384f1024a10041f5873f0bd20b7c141807702360eec1b887eb10d6023c01482f102c611ac000402d80a6195412a8025008a1b1c043810f0506052c02081c304a20394073804708fa16442ec85d7019204ec01681172975010601280450506014c03b810f0caa13c416f81250926117c9a783e7087201042074047804a01140a581450506014c03b810f04aa0b7c09281c304a2039406480470faa06ec1cf876d0635011e0e184f10aee3b7c26c843d0ac635240dd8003008e)))) (q (q (ReplayFast.packedGroup 6 0xc405a401b802a002c008813f272a3cec350801900361f44b1a85110a26072c05a875d03d209ca00dc00b140e3cea00cc00b1e76004c00c82db111215b200cc00b1e760bb400088290fa1005600180150532002c121827b01860a5c02982ed1182119a00ac00b002a006454f801b03423cea00dc011003600760058841118d006e28280288033005400c837e802b00541f7801900220a0c05a4019802653449d94015903e002e008800b050600640a38013012a00540018335003a012c17e82b100b2516c02f952105da0d3419282df05d60fac46085e72b5203742f980b2803300541278003069a0cd419280130022002c1418095003a0b7c00c85e92e0610342e280ab0cae1954056801b01660fdc33c401b802213c40af401980024d04192801b00320b7c14180130022002c04a811b07d60eec6ed87eb0f66102c32785f301660f8411c8fe514423dfa00cc0012682004c0058095003a102c327806100ca0eac8948261004a006421a85b9030a06047b5401b80024d040098283012a007416f840b06fe019421a83f7153e0d6c1f183e120ee03bc1c9401580260a0c04a801d0006000413d8257002a006c4da81bb000e026a00dc01100160a0cb8186570caa0934013801a802b09ec00e80230c86005402585de802b00540108003056e004ca39800b00c2190c001833900220a0c04a801d291a117c0559635010201c44bf89288047004c000827b002a110c001833904ae092414180110016025408d801d05be0eec1bf83eb08023f340228ddb02e61bbc14587eb008e1f5c01d8de701f208141969645016d00560018339002602542b18013003a10d401080030672000412b824b002202543ff829d002a01240c582b100c900560058135003a004c1bf840100aa00540258399042e008c440804103210156005801d26c251742c888c1043256a4894804180321bec07c402180060ce400082570496004c0058095003a05340a2814b056e167c18b829b04e20154020856309420dfc200830f28ba059c010912880ab002c0008257002205140a5859f04e2053400e8013088601541fb837f08020c3ca2e8de680ab3f3422980e307321414b1a83ae803b004c14180950039011e05785b2803b046c005800305be00440098001088e1104295801d008e0fdc200837f07d60eecae985f304f60dc43f587e710d61f0406c83c10ba60cb42188501282d011e00180130002110400e89a8807b093c842401d80020d3406986c880170bc4001c00b0022004c000803d003a0b44001817f03b613aa001c27b007a0a0c00980950016004400e82cd00061814adb80470eaa10640e1810c808f4ecc047403d8506000c0238067007a0d4c13d800b049e01540088013000201bc0bf865500d2007ca09810480df09ec005860500aa011c00893b3016a0d7a034c2d30626069c47f403d84f6002c01e894527fa15ca01ec03d04f6000c19e800b0c0a00441da405584f60152033c01102d1015600586050e46011c008865706be070405a403d801600f40aa4047801600f617684d70a59002e005803d02aa002c01e802f071e011c141801111824cf41868043225e0dfc32185732b6e13c4019852b0c9900ce1bf80130002123c0198393153e0dda023c003001600f401780470022171414187170619011e008802f01560e3c009840b0002193c021804726820dfc1e5804924ce4534934874324c5011e017838f00860004327969f0526093c2e380fd13e900f6033805500ce548401e82830016000c1928011002600041868b6b080a011c22384850a56505c154406780220a0c0058a31007a002c008807d0016018c2958283007a13c4326406380da010c1c7805380260004223403d80da002c0018013081600043278063048a11a41278229007a014c021825b071e15ec50c4063850600440a18055aa4200446d282430016004c0008441088e2fbc48f83dc80a70a0c008814280170a0c0058011003a01dc0998003002e0d4c4318003023617a4008801d05be0c9427586850d422a1c1c386bd06d900ee340840c8017015402980030016000401d80130816193c3cd824f2c8223ac19f95c3017d002e00580530026018c21a808f00cb56dc00880130002190c249857301825232031c0110006007446095b7050609ec02982df00260004221876906a60c4404783f708a614841e183ef01020374326400b8506004400e81330006004c03184351182093c16e85e72b6e000c009876906a6069c150808f0c860e8c00583990045018e6d7808e80a70004009836104f6000c008801d000a090c0a088c105ba014c05786430ae6039415893ec80a70a0c0a38013059e16cc1a982f302e9000e00980010006023c32193b30ae61d74029839f00c6001c9f640638006023c321857327661d74029839f0135014e0028052808b000413d898104ad000e0228a070026000400880450156111c295844104ae0a0c13d952b01a6018c01782df00ee0e7c00183e10c9a01cc1d340638026004402285d901560004220827b04ae54ac0698edf088e001432d959a808b0044032840d0bae19042e2817f1b4a01140318579019e4d82031c6570022019420686410b8a05fc6d29703008a023c009800103d6117c1fb81c900c6095a032c0130002005c32a808f08be070c3e593ec80a700044258112808b) (ReplayFast.packedGroup 6 0x1e043bb87a30272004c9ea91a6802704241c2805117b6480c04c958680170474840919524324cac10991f480070034a90800126820104018806300c20cd448180130b824e3c3d5877727ce0d1c14585c526c2554c20580170006002c9d7801923f6467c0e28f78803317049c787ab0f02288424381e28017102c0009341015203c400c8f37001642ca00cc40b0b824e3c3d5878100ae002c00c90b50df212d405d4019886a557c858400b8b824e3c3d393a10f561e043d193670206049ca9d953f2af2002a001c0172aa6102c006952100024d04020803100c6018419a8903002617049c787a326d60d1c00c8fed1fde3fec081860f0cba1be42018fff1fee10d40ef80031ff1006620585c1271e1eac3bb93e700024ebc81290391e3640b40d79586802f0034a90800126820104018806300c20cd448180130b824e3c3d593e7002e400c9d7906e802f00c4a90806100825a7caa9840b001a018c19a8903002617041a380171e7e31bc85b40178062548403080412d3e554c205800d00024d0403183351206004c2e0938f0f564f9c1a393af1fa631bc9084013806200341a38001008254840098f59203244c484b9141230a01fc1c284bd141d004ea9080010b8a004c78881391ea1004e2dc952100024d04018800d068e004c7f59009202222d40f8860f070a12f432e81090d4a04842068ed90f19004e2dc952100024d040188061001a0d1c0208013007a423c00b909306ae1be424c9578802f548400093412aa610d400c908c802716e4009801722764604aa9843522fe006607e846d0665005e1c284bd0212005c0f8807f021212f41c288b50d4a0484055878d21921d8200bd11f227a00dcaa984351221004e2dc86f9086606041f98111227500362e2802500620184031859d0baa00341898523004d00362eb81b9089d002600680170012004400f800505ce00642808e0b090a120c01d8029005a14cca3a80128033005c004801f000a0b9c0178011001a046c02f8027007600a4073864b0036008c0398237040a14242988039064e006200dc02d00520024008845d07ce51d4a71800d0076005c08d8005003e0b9c6ed87ef0fca1fac43581b5090e0a2409183b328fe055c00d82a7157e14e41ff401b805a0cf412381b1025a37ec064871c8013001402a801700be009c004806d0042199401680430c724554205838f1b7e35e4062805c801300d402a800d002e017c013834505f208749438f9500e6016c2788277068200e401d801b00460a8c0ab86350dea0cac00482a705de099a00dc1d90906006c06f804680b70be41a0863880ab0b7c01a834100c100861a08034801b005c02f8027004205dc03b802d250e032c81f8169015201b402d800d22a9008601a82df2745007e0108055090e007a02ac485004305b42418020803b0d2c01a401780aa005c242801c80c70ad401a4061857200d202fc5f300090136abf834100bd005688f825f04b50006a4a843708760134014806104aa000400296e5146a379c00a406184aa022202fc2590021005602f8485090e005202fc01b0906055a02ac48709060a42000c00100d5014e000808a80970004214404980021022023c0010b41011600080b88083000408c403b8002075201ac00107f900ce000856e80630004ae3402f800256c2016c00102f900a600080fe804f00043014025800217fa011c001050900860008278803f000463f401d8002079200dc001033500660008c60802f00046754015800233b2009c00102550046000825c801703b40c4400580021312001c4491471000600980010006002c00a8017000a0044223802f0bb605ac67d8197057100460098003002a005c65a800b0cae00442068019015a0cdc0164019802e004c0008414802f0a0c13d80170032005400580110026000428288bf0d4205fc00f84ea802f006400d80150016000c0088013000207fc05a8017037e1cb42e293ec8037002c00884f104f6083406e4019803213c400a80111b4a002c001801b0016055200cc125002a002c0088da5000609ec00c801b848657aa00cc015001600842f48003002200049fe802f068e02ac0e58ec10165005600d806d002a002c141802100860e3c13d800b003600141b0801900060044009800100ba23044da844127da20a42b18517015e14fc9f7401b84f60054005801d00360054005912f26a2040200ec283003214ac00a8011004608ec00e8131002236342e6800300160a0c00c852b002a28341c1811b004a2de45768b9510220ce45e2401d802a00642958023049e08ec0088d8d0006002c14180130816193c164801d141a0e0c08d80252cca00d492180bd2499009600885cd002a2234705883516ae028c3e08f350eaa4ecc5c74023802236342e6800300160a0c0008257052a0c9419a834d00462574471820f05c6226c36c867710e9008e6c6808d013e0c7c0b280ef11b1008600881928033006400a801d80220a0c098401baaea44ba00cc00b00c60234001828300220054adb89b5003236340194019a25e4d441af40158016005400d88bf0032281c031835e8033002c008801500ba000c00d841f117e004c50385510aae00641af401b802a002c008801300ba4e5479d86a107224fbc2c29634802b004400a82830eaa4ecc05a40158016041c00d801d0022005414180130202)) (q (ReplayFast.packedGroup 4 0x95400782ad0069003e0038155000a00d40ac89510f461eac9b387fb002a005c11680a92082570c00780da802f001c0b780070cce3ec400481170cde19c200ac015045a40d492e824f009a47e200ac0071e323ee4026824f1eed003e00a8423000e199cae1861d057a003a00ac007002a0f5c0b74015ab860f5c08e400f87ae3ec2003c005001e001c009802d00c200d4014834b069a4fb2009c035001b0bec0044007800e00840038001071e003c03682ed0022093c12c800d0026010a006c2df083a16ec9e8800c800f0bb4003801380a60022003c001001e0e3c036804308d20914117945f007e1eac000824508d2001c1d8881b0451003e12a800f002237e49e08059008a192c014400f8eb60022005c00b0069003612d8015045e08848d1400b802200ac004400380960042000c035004e0004a90800e800300c4006834700c60004020952100c24d0419a8903000602c4108800b002640bc80d904320523c8c83885bd01d201441c2810920f607b4aa98435010a41aa009c04100020034018834700c2018c19a89030006084400595212682004c7ad91332286461c0f7805100fe0e1408487670efa4f52009c04100020034018834700c2018c19a890300060844005952101624d042e281fb0f561e040098fd527aa484a009c1fb0f56) (q (ReplayFast.packedGroup 3 0x3974441806d048600140068011040a163c001873d0f6a0dba004c24f0026002436785030016003c014400b8502002a008d5eb0069003ea71800a801b09d40054003800608d2003c003085e018a001c013006a000c00382ae800700d41278341000e0024a278002800f00d400682b9055a001c0aa800f00020ab412a824f0682004412c8017009e00641a5834d066a13c414580148033001c1198231250e4f449004017855a001c0aa834100220ab41278335069a0d2c00b80090a062104a718028802f007c00780010516001c06b89170e6258f44b2820f05c603d444d400f806a00340078034802b035400f400f8572) (ReplayFast.packedGroup 1 0x4c03080130012000401380030a06001c0244003801200cc01385e90042007408d801f049e0c94009896102aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33707 : (runProg 6 (evenMask 217) (s33707,get4 s33707 0) p33707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z6898 u74 74),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R Z4636 u112 112),Z7431,(R Z888 u26 26)⟩,⟨Z1918,(R Z5558 u26 26),Z1918,Z1918⟩,⟨(R (R Z2697 u84 84) u100 100),Z6256,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R (R Z7036 u118 118) u122 122),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4820 u26 26),Z7682,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z2046 40),(R Z5748 u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2990 u26 26),Z6551,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4178,(R Z7149 u74 74),(R Z401 u104 104)⟩,⟨Z1447,(R (R Z5108 u26 26) u106 106),(R Z7789 u118 118),Z1447⟩,⟨(R u36 Z2259 36),Z5955,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3200,(R Z6703 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4418 u26 26),(R Z7279 u82 82),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5249 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6094 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,(R Z6792 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3706,Z6921,(R u65 Z25 65)⟩,⟨Z972,(R Z4680 u112 112),(R Z7577 u122 122),Z972⟩,⟨(R u40 Z1935 40),(R Z5584 u26 26),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2755,Z6312,Z2755,Z2755⟩⟩,⟨⟨Z262,Z3967,(R Z7062 u74 74),Z262⟩,⟨Z1274,(R Z4855 u112 112),Z7708,Z1274⟩,⟨Z2125,Z5810,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6583,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4218 u84 84),(R Z7175 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨Z1497,(R Z5144 u112 112),(R Z7836 u122 122),Z1497⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6729 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z721,Z4462,Z7303,Z721⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5282 u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2533 113),(R Z6138 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z6833,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z6980 u118 118),(R u1 Z42 1)⟩,⟨(R Z1045 u22 22),Z4726,Z7634,(R Z1045 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5649 u112 112),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6446 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,Z4016,(R Z7107 u74 74),Z288⟩,⟨Z1355,Z4882,Z7735,Z1355⟩,⟨Z2148,Z5835,Z2148,Z2148⟩,⟨Z3106,Z6620,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z599 76),Z4318,(R (R Z7200 u82 82) u118 118),(R u76 Z599 76)⟩,⟨(R u86 Z1537 86),(R Z5176 u106 106),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2359,Z6020,Z2359,Z2359⟩,⟨(R u63 Z3266 63),(R (R Z6747 u74 74) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4510,Z7340,(R u79 Z747 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5307 u84 84) u112 112),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2550 49),(R Z6174 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z6852,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,Z7005,(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R Z4772 u84 84),Z7655,(R Z1150 u24 24)⟩,⟨Z2029,(R Z5702 u112 112),Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6500,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4130,(R Z7125 u74 74),(R u79 Z335 79)⟩,⟨Z1399,(R Z5060 u84 84),Z7759,Z1399⟩,⟨Z2224,(R Z5859 u112 112),Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z6675,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4372 u26 26),(R Z7242 u82 82),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5226 u26 26) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6054,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3317,Z6768,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4594 u106 106),(R Z7375 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5512 u26 26),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2634 113),(R Z6215 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R Z6879 u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R Z6902 u82 82),(R u1 Z8 1)⟩,⟨Z924,Z4648,Z7448,Z924⟩,⟨Z1923,(R Z5563 u26 26),Z1923,Z1923⟩,⟨(R u49 Z2701 49),Z6272,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R (R Z7042 u74 74) u82 82),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4825 u26 26),(R Z7686 u122 122),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2050 40),Z5752,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3025 63),Z6558,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R Z7160 u74 74),(R u1 Z415 1)⟩,⟨Z1467,Z5119,(R Z7794 u118 118),Z1467⟩,⟨Z2300,(R Z5960 u74 74),Z2300,Z2300⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6708 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z694,Z4426,(R Z7284 u82 82),Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6099 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z6819,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z6931 u122 122),(R u65 Z29 65)⟩,⟨Z979,(R Z4696 u112 112),(R Z7587 u122 122),Z979⟩,⟨(R u40 Z1939 40),Z5605,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2776 u22 22),Z6336,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3982 u84 84),(R (R Z7066 u74 74) u118 118),(R Z271 u22 22)⟩,⟨Z1286,Z4868,Z7718,Z1286⟩,⟨(R Z2134 u106 106),Z5814,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z6590,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z529 15),(R Z4232 u84 84),(R Z7179 u82 82),(R u15 Z529 15)⟩,⟨Z1504,Z5157,(R Z7841 u122 122),Z1504⟩,⟨Z2347,Z5998,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6733 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4480,Z7320,(R u15 Z728 15)⟩,⟨(R u36 Z1773 36),(R (R Z5288 u84 84) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2537 113),(R Z6150 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z6837 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,Z6986,(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R Z4754 u26 26),Z7639,(R u86 Z1057 86)⟩,⟨Z1977,(R Z5656 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6456,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z292 86),Z4030,(R Z7112 u74 74),(R u86 Z292 86)⟩,⟨Z1364,(R Z4888 u106 106),(R Z7739 u118 118),Z1364⟩,⟨Z2152,(R (R Z5843 u106 106) u112 112),Z2152,Z2152⟩,⟨(R Z3118 u122 122),(R Z6627 u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z609 76),Z4340,(R Z7227 u82 82),(R u76 Z609 76)⟩,⟨(R u86 Z1541 86),Z5186,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2363,(R Z6025 u122 122),Z2363,Z2363⟩,⟨(R u63 Z3270 63),(R Z6753 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4524,Z7345,(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5311 u84 84),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2594,(R Z6194 u82 82),Z2594,Z2594⟩,⟨Z3542,Z6857,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7014 u118 118),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R Z4777 u84 84) u106 106),(R Z7659 u122 122),(R u88 Z1158 88)⟩,⟨(R u40 Z2034 40),(R Z5718 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2953 113),Z6522,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4146,(R Z7129 u74 74),Z349⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5066 u84 84) u106 106),Z7763,(R (R Z1415 u12 12) u26 26)⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z6683 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4386 u26 26),(R (R Z7246 u82 82) u118 118),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R (R Z5230 u26 26) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6066,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3322,Z6774,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4604,(R Z7391 u122 122),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1873,(R Z5521 u26 26),Z1873,Z1873⟩,⟨Z2647,(R Z6222 u82 82),Z2647,Z2647⟩,⟨Z3615,(R (R Z6883 u118 118) u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z6911 u82 82),(R u1 Z16 1)⟩,⟨Z936,(R (R Z4658 u106 106) u112 112),(R Z7477 u118 118),Z936⟩,⟨(R u40 Z1927 40),(R (R Z5569 u26 26) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2713 49),Z6283,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3903,(R (R Z7048 u74 74) u82 82),(R u65 Z233 65)⟩,⟨(R Z1256 u26 26),Z4836,Z7691,(R Z1256 u26 26)⟩,⟨Z2095,(R (R Z5798 u106 106) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R Z6563 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4200 u26 26) u84 84),(R (R Z7165 u74 74) u118 118),(R u65 Z447 65)⟩,⟨Z1479,Z5126,(R Z7810 u118 118),Z1479⟩,⟨Z2327,Z5966,Z2327,Z2327⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6714 u82 82),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z707,Z4440,(R (R Z7290 u82 82) u118 118),Z707⟩,⟨(R u36 Z1723 36),(R (R Z5261 u84 84) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2525 113),(R Z6110 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z6824,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3747,(R Z6970 u122 122),(R u65 Z34 65)⟩,⟨Z986,(R Z4710 u112 112),(R Z7604 u122 122),Z986⟩,⟨Z1943,(R Z5628 u112 112),Z1943,Z1943⟩,⟨(R u63 Z2811 63),Z6412,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3994 u26 26),(R Z7074 u74 74),(R u86 Z276 86)⟩,⟨(R (R Z1336 u82 82) u122 122),Z4873,Z7723,(R (R Z1336 u82 82) u122 122)⟩,⟨Z2140,(R Z5820 u106 106),Z2140,Z2140⟩,⟨Z3091,(R Z6596 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4242 u84 84),(R (R Z7186 u82 82) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5162,(R Z7847 u122 122),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2351,Z6007,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z6738 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4488 u106 106),Z7328,(R u15 Z735 15)⟩,⟨Z1808,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z6158 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,Z6842,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z6992,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4759,Z7643,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2015,(R Z5676 u112 112),Z2015,Z2015⟩,⟨(R u40 Z2871 40),Z6474,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R (R Z7116 u74 74) u118 118),(R u15 Z308 15)⟩,⟨Z1376,Z4895,Z7744,Z1376⟩,⟨Z2156,(R (R Z5848 u106 106) u112 112),Z2156,Z2156⟩,⟨Z3122,Z6660,Z3122,Z3122⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4352,(R Z7233 u82 82),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u86 Z1546 86),Z5190,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2367,(R Z6030 u74 74),Z2367,Z2367⟩,⟨(R u63 Z3274 63),(R Z6758 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4538 u112 112),(R Z7351 u118 118),(R u79 Z755 79)⟩,⟨(R u36 Z1828 36),(R Z5430 u26 26),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2610 49),(R Z6199 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,Z6871,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3864,(R Z7026 u122 122),Z153⟩,⟨Z1167,(R Z4783 u84 84),(R Z7666 u122 122),Z1167⟩,⟨(R u40 Z2038 40),Z5724,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2961 u122 122),Z6535,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u40 Z368 40),Z4160,(R Z7134 u74 74),(R u40 Z368 40)⟩,⟨(R u76 Z1423 76),(R Z5071 u84 84),(R Z7767 u122 122),(R u76 Z1423 76)⟩,⟨Z2242,Z5875,Z2242,Z2242⟩,⟨Z3175,Z6690,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4394 u26 26) u106 106),(R Z7252 u82 82),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5235 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6079,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R Z6778 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4612,(R Z7395 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,(R Z5533 u26 26),Z1893,Z1893⟩,⟨(R u36 Z2666 36),(R (R Z6228 u82 82) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3619,(R Z6889 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z6915 u82 82) u118 118),(R u65 Z21 65)⟩,⟨(R Z965 u84 84),(R Z4670 u106 106),(R (R Z7488 u118 118) u122 122),(R Z965 u84 84)⟩,⟨Z1931,(R Z5580 u26 26),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z6291 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3939,(R (R (R Z7052 u74 74) u82 82) u122 122),Z244⟩,⟨Z1265,Z4848,(R Z7695 u118 118),Z1265⟩,⟨Z2108,(R Z5803 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6568 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4208 u84 84),(R (R Z7170 u74 74) u118 118),(R Z455 u74 74)⟩,⟨Z1492,Z5135,(R Z7815 u118 118),Z1492⟩,⟨Z2331,Z5982,Z2331,Z2331⟩,⟨(R u63 Z3241 63),Z6721,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z717,(R Z4454 u112 112),Z7296,Z717⟩,⟨Z1757,(R Z5266 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2529 113),(R Z6130 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z6828 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z6976,(R u1 Z38 1)⟩,⟨(R Z996 u24 24),(R Z4718 u112 112),(R Z7629 u122 122),(R Z996 u24 24)⟩,⟨Z1959,(R Z5639 u112 112),Z1959,Z1959⟩,⟨(R u63 Z2823 63),Z6436,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z284,Z4004,(R (R Z7081 u74 74) u122 122),Z284⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z4878,(R Z7729 u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨Z2144,(R Z5828 u112 112),Z2144,Z2144⟩,⟨Z3095,Z6611,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),(R Z4251 u84 84),(R Z7194 u82 82),(R u79 Z551 79)⟩,⟨Z1533,(R Z5168 u112 112),(R (R Z7851 u118 118) u122 122),Z1533⟩,⟨Z2355,Z6015,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z6743 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4500 u112 112),Z7333,(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R (R Z5299 u84 84) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z6846 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z6998,(R u65 Z115 65)⟩,⟨Z1129,Z4765,Z7648,Z1129⟩,⟨(R Z2024 u104 104),(R Z5683 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6487 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4048,(R Z7120 u74 74),(R u15 Z320 15)⟩,⟨Z1390,(R Z4900 u112 112),Z7754,Z1390⟩,⟨Z2217,(R Z5853 u112 112),Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z6666 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4360,(R (R Z7237 u82 82) u122 122),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5218 u84 84) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2383,Z6038,Z2383,Z2383⟩,⟨(R u127 Z3295 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4546,Z7357,(R u15 Z762 15)⟩,⟨(R u36 Z1832 36),(R Z5495 u112 112),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2623 113),(R Z6204 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3585,Z6875,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3874,(R Z7032 u118 118),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4815 u26 26),Z7678,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5736 u106 106),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2986,Z6540,Z2986,Z2986⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R Z7140 u74 74),(R u88 Z385 88)⟩,⟨(R u76 Z1432 76),(R Z5102 u26 26),Z7784,(R u76 Z1432 76)⟩,⟨(R u36 Z2250 36),Z5939,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3194,(R Z6695 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z676,(R Z4404 u26 26),(R Z7260 u82 82),Z676⟩,⟨(R u88 Z1650 88),(R (R Z5243 u84 84) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z6787,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4624 u106 106),Z7424,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R (R Z5552 u26 26) u106 106),Z1900,Z1900⟩,⟨Z2684,Z6244,Z2684,Z2684⟩,⟨Z3637,(R Z6893 u74 74),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z6899 u74 74) u118 118),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4640,(R Z7433 u122 122),(R (R Z889 u22 22) u26 26)⟩,⟨Z1919,(R (R Z5559 u26 26) u106 106),Z1919,Z1919⟩,⟨(R (R Z2698 u84 84) u100 100),Z6260,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R (R Z7037 u74 74) u82 82),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4822 u26 26) u112 112),(R Z7683 u118 118),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5749 u112 112),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R Z2991 u26 26),Z6552,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,Z4180,(R (R Z7151 u74 74) u122 122),Z406⟩,⟨Z1452,(R (R Z5111 u26 26) u112 112),(R Z7790 u122 122),Z1452⟩,⟨(R u76 Z2278 76),Z5956,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3201,(R Z6704 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4419 u26 26),(R Z7280 u82 82),Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5253 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6095 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,Z6922,(R u65 Z26 65)⟩,⟨Z973,Z4684,Z7584,Z973⟩,⟨(R u40 Z1936 40),Z5599,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2767,Z6316,Z2767,Z2767⟩⟩,⟨⟨(R Z268 u22 22),Z3978,(R Z7063 u74 74),(R Z268 u22 22)⟩,⟨Z1282,Z4856,Z7709,Z1282⟩,⟨(R Z2130 u106 106),(R Z5811 u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6584,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u26 26),(R Z4220 u84 84),(R Z7176 u82 82),(R Z484 u26 26)⟩,⟨Z1499,Z5145,Z7837,Z1499⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6730 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z722 u74 74),Z4466,Z7304,(R Z722 u74 74)⟩,⟨(R Z1763 u106 106),(R Z5283 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),(R Z6139 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R Z6981 u122 122),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),Z4728,Z7635,(R Z1046 u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5650,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6447 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z289 86),Z4020,(R Z7108 u74 74),(R u86 Z289 86)⟩,⟨Z1356,(R Z4884 u106 106),Z7736,Z1356⟩,⟨Z2149,(R Z5838 u106 106),Z2149,Z2149⟩,⟨Z3114,(R Z6622 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z600 76),Z4322,(R (R Z7201 u82 82) u122 122),(R u76 Z600 76)⟩,⟨Z1538,(R Z5177 u106 106),Z1538,Z1538⟩,⟨Z2360,(R Z6022 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z6748 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R Z7341 u118 118),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),(R (R Z5308 u84 84) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2551 49),(R Z6182 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z6853,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7011,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z4773 u84 84),Z7656,(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5704 u112 112),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u49 Z2930 49),Z6510,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4134 u26 26),(R (R Z7126 u74 74) u118 118),(R u79 Z341 79)⟩,⟨Z1401,(R Z5061 u84 84),Z7760,Z1401⟩,⟨Z2229,(R Z5863 u112 112),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6678,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4374 u26 26),(R Z7243 u82 82),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5227 u26 26) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6062,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3318,Z6769,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),(R Z4596 u106 106),Z7385,(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5514 u26 26) u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2635 113),(R Z6216 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,(R Z6880 u122 122),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R Z6905 u82 82),(R u1 Z9 1)⟩,⟨Z926,(R Z4652 u106 106),Z7450,Z926⟩,⟨Z1924,(R (R Z5566 u26 26) u106 106),Z1924,Z1924⟩,⟨(R u49 Z2705 49),Z6276,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R (R Z7043 u74 74) u82 82),(R u65 Z226 65)⟩,⟨Z1235,Z4827,(R (R Z7687 u118 118) u122 122),Z1235⟩,⟨(R u40 Z2054 40),(R Z5792 u112 112),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u63 Z3031 63),Z6559,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4194 u84 84),(R (R Z7162 u74 74) u122 122),(R u1 Z420 1)⟩,⟨Z1470,(R Z5120 u106 106),(R Z7795 u122 122),Z1470⟩,⟨Z2318,(R Z5962 u82 82),Z2318,Z2318⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z6710 u118 118) u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z695,Z4434,(R (R Z7286 u82 82) u122 122),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2521 49),(R (R Z6102 u74 74) u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,Z6820,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z6935,(R u65 Z30 65)⟩,⟨Z980,Z4700,Z7592,Z980⟩,⟨(R u40 Z1940 40),Z5607,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2777 u22 22),(R Z6346 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3984 u84 84),(R (R Z7067 u74 74) u122 122),(R Z272 u22 22)⟩,⟨Z1287,(R Z4869 u106 106),Z7719,Z1287⟩,⟨Z2135,Z5815,Z2135,Z2135⟩,⟨Z3086,Z6591,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),(R Z4234 u84 84),(R Z7183 u82 82),(R u15 Z530 15)⟩,⟨Z1510,(R Z5158 u106 106),(R (R Z7842 u118 118) u122 122),Z1510⟩,⟨Z2348,Z5999,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z6735 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4482,Z7321,(R u15 Z730 15)⟩,⟨(R u36 Z1774 36),(R Z5289 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2538 113),(R Z6151 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z6838 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,Z6989,(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),Z4755,Z7640,(R u86 Z1058 86)⟩,⟨(R u40 Z1978 40),(R Z5659 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),Z6458,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4032,(R Z7113 u74 74),(R u86 Z293 86)⟩,⟨Z1366,Z4889,(R Z7740 u122 122),Z1366⟩,⟨Z2153,(R Z5844 u106 106),Z2153,Z2153⟩,⟨(R Z3119 u122 122),Z6654,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4342 u106 106),(R Z7228 u82 82),(R u76 Z610 76)⟩,⟨(R u86 Z1543 86),(R Z5187 u112 112),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2364,(R Z6026 u122 122),Z2364,Z2364⟩,⟨(R u63 Z3271 63),(R Z6754 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4526 u106 106),Z7348,(R u79 Z752 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5312 u84 84),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2597 49),(R Z6195 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R Z6861 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3860,(R Z7015 u122 122),Z139⟩,⟨(R u88 Z1159 88),(R (R Z4780 u84 84) u112 112),Z7661,(R u88 Z1159 88)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5721 u112 112),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2955 113),(R Z6526 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4154,(R Z7131 u74 74),Z353⟩,⟨(R Z1416 u26 26),(R Z5068 u84 84),(R Z7764 u118 118),(R Z1416 u26 26)⟩,⟨Z2238,(R Z5869 u112 112),Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z6684 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4388 u26 26),(R (R Z7247 u82 82) u122 122),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5231 u26 26) u84 84) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2401,Z6067,Z2401,Z2401⟩,⟨Z3324,Z6775,Z3324,Z3324⟩⟩,⟨⟨Z811,(R Z4606 u112 112),Z7392,Z811⟩,⟨Z1886,(R Z5523 u26 26),Z1886,Z1886⟩,⟨(R u36 Z2657 36),(R Z6223 u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3616,(R (R Z6884 u74 74) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z6912 u82 82),(R u1 Z18 1)⟩,⟨Z937,(R (R Z4660 u106 106) u112 112),(R Z7478 u122 122),Z937⟩,⟨(R u40 Z1928 40),(R (R Z5571 u26 26) u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2719 49),Z6284,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3907 u84 84),(R (R Z7049 u74 74) u82 82),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),Z4838,Z7692,(R Z1259 u26 26)⟩,⟨Z2104,(R Z5799 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z6564 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R (R Z7166 u74 74) u122 122),(R u65 Z449 65)⟩,⟨Z1480,Z5129,(R Z7811 u122 122),Z1480⟩,⟨Z2328,Z5968,Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z6715,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,(R Z4442 u106 106),(R (R Z7291 u82 82) u122 122),Z711⟩,⟨Z1729,(R Z5263 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2526 113),(R Z6118 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z6825,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z6971,Z35⟩,⟨Z990,(R Z4712 u112 112),(R Z7611 u122 122),Z990⟩,⟨Z1944,Z5631,Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z6416,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3998,(R Z7076 u74 74),(R u86 Z281 86)⟩,⟨(R (R Z1337 u74 74) u122 122),Z4875,Z7724,(R (R Z1337 u74 74) u122 122)⟩,⟨Z2141,(R Z5822 u106 106),Z2141,Z2141⟩,⟨Z3092,(R Z6599 u122 122),Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4244 u84 84),(R (R Z7187 u82 82) u122 122),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1527,Z5163,(R (R Z7848 u118 118) u122 122),Z1527⟩,⟨Z2352,Z6010,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z6739 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4494,(R Z7330 u118 118),(R u15 Z737 15)⟩,⟨Z1809,(R (R Z5295 u84 84) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R Z6159 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,Z6843,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,Z6993,(R u1 Z92 1)⟩,⟨(R u86 Z1110 86),(R Z4761 u106 106),Z7644,(R u86 Z1110 86)⟩,⟨Z2016,Z5677,Z2016,Z2016⟩,⟨(R Z2881 u24 24),Z6482,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4042,(R (R Z7117 u74 74) u122 122),(R u15 Z309 15)⟩,⟨Z1382,Z4897,Z7745,Z1382⟩,⟨Z2189,(R (R Z5849 u106 106) u112 112),Z2189,Z2189⟩,⟨(R Z3123 u122 122),Z6662,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4354 u112 112),(R Z7234 u82 82),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1549,Z5191,Z1549,Z1549⟩,⟨Z2368,(R Z6031 u74 74),Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R Z6759 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4540 u112 112),(R Z7352 u122 122),(R u79 Z757 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5439 u112 112),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2619,(R Z6200 u82 82),Z2619,Z2619⟩,⟨Z3560,(R Z6872 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R Z7029 u118 118),(R u36 Z160 36)⟩,⟨Z1174,Z4802,Z7673,Z1174⟩,⟨(R u40 Z2039 40),(R Z5728 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2966,Z6536,Z2966,Z2966⟩⟩,⟨⟨(R Z374 u24 24),(R Z4162 u106 106),(R (R Z7135 u74 74) u118 118),(R Z374 u24 24)⟩,⟨Z1424,(R Z5072 u84 84),(R (R Z7768 u118 118) u122 122),Z1424⟩,⟨(R u36 Z2244 36),Z5879,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3177,Z6691,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4396 u26 26) u106 106),(R Z7254 u82 82),(R u79 Z660 79)⟩,⟨(R u88 Z1643 88),(R Z5236 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6082,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3345,Z6781,Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4616,(R Z7396 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,(R (R Z5535 u26 26) u106 106),Z1894,Z1894⟩,⟨(R u36 Z2667 36),(R (R Z6230 u82 82) u122 122),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3620,(R Z6890 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R (R Z6916 u82 82) u122 122),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4672 u106 106),Z7567,(R Z966 u84 84)⟩,⟨Z1932,(R (R Z5581 u26 26) u112 112),Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z6302,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,(R Z3946 u106 106),(R Z7053 u74 74),Z247⟩,⟨Z1267,Z4850,(R Z7696 u122 122),Z1267⟩,⟨Z2109,Z5805,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4210 u84 84),(R (R Z7171 u74 74) u122 122),(R (R Z480 u12 12) u26 26)⟩,⟨Z1494,Z5136,(R (R Z7817 u118 118) u122 122),Z1494⟩,⟨Z2338,Z5986,Z2338,Z2338⟩,⟨(R u63 Z3242 63),Z6725,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4456 u112 112),Z7297,(R Z718 u74 74)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5267 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2530 113),(R Z6131 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z6829,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z6977,(R u1 Z39 1)⟩,⟨Z1023,(R Z4720 u112 112),(R Z7631 u122 122),Z1023⟩,⟨Z1968,(R Z5643 u112 112),Z1968,Z1968⟩,⟨(R u63 Z2824 63),Z6439,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4006,(R Z7097 u74 74),(R u86 Z285 86)⟩,⟨Z1341,(R Z4879 u112 112),(R Z7730 u118 118),Z1341⟩,⟨Z2145,(R Z5832 u112 112),Z2145,Z2145⟩,⟨Z3096,Z6612,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),(R Z4252 u84 84),(R Z7196 u82 82),(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),Z5169,(R (R Z7852 u118 118) u122 122),(R u86 Z1534 86)⟩,⟨Z2356,Z6016,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z6744 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4502,Z7334,(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R Z5301 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),(R (R Z6166 u74 74) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,(R Z6847 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z6999 u118 118),(R u65 Z116 65)⟩,⟨Z1141,Z4767,Z7649,Z1141⟩,⟨(R Z2025 u104 104),(R (R Z5689 u106 106) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R Z6490 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4122 u84 84),(R Z7122 u74 74),(R u79 Z328 79)⟩,⟨Z1392,Z4901,Z7755,Z1392⟩,⟨Z2218,Z5854,Z2218,Z2218⟩,⟨(R u63 Z3137 63),(R Z6667 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,Z4362,(R Z7238 u82 82),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5222 u26 26) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6040,Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4550,Z7359,(R u15 Z766 15)⟩,⟨(R u36 Z1833 36),(R Z5499 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2624 113),(R Z6210 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R Z6876 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3875,(R Z7033 u122 122),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4817 u26 26),Z7679,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5737 u106 106),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R Z2987 u26 26),Z6546,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z390,Z4172,(R Z7142 u74 74),Z390⟩,⟨(R u76 Z1436 76),(R Z5103 u26 26),(R Z7786 u122 122),(R u76 Z1436 76)⟩,⟨(R u36 Z2253 36),Z5943,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3195,(R Z6696 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z682,(R (R Z4406 u26 26) u112 112),(R Z7262 u82 82),Z682⟩,⟨Z1655,(R Z5244 u84 84),Z1655,Z1655⟩,⟨(R u40 Z2465 40),Z6088,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3373,Z6788,Z3373,Z3373⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4628,Z7428,(R (R Z885 u22 22) u26 26)⟩,⟨Z1901,(R Z5553 u26 26),Z1901,Z1901⟩,⟨(R Z2694 u100 100),Z6248,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3639,(R Z6895 u74 74),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R (R Z6900 u74 74) u122 122),(R u1 Z6 1)⟩,⟨Z917,Z4644,Z7441,Z917⟩,⟨Z1920,(R Z5560 u26 26),Z1920,Z1920⟩,⟨(R (R Z2699 u84 84) u100 100),Z6262,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R (R Z7038 u74 74) u82 82),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4823 u26 26),(R Z7684 u122 122),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5750,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4182,(R Z7158 u74 74),(R u1 Z408 1)⟩,⟨Z1464,(R Z5114 u26 26),Z7791,Z1464⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5958 u74 74),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3213,(R Z6706 u122 122),Z3213,Z3213⟩⟩,⟨⟨Z691,(R Z4420 u26 26),(R (R Z7281 u82 82) u118 118),Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5254 u84 84) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6096 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z6817 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z6926,(R u65 Z27 65)⟩,⟨Z974,Z4692,Z7585,Z974⟩,⟨(R u40 Z1937 40),(R Z5601 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2774,Z6330,Z2774,Z2774⟩⟩,⟨⟨Z269,Z3979,(R Z7064 u74 74),Z269⟩,⟨Z1283,Z4857,(R Z7710 u118 118),Z1283⟩,⟨(R Z2131 u106 106),(R Z5812 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4224 u84 84),(R Z7177 u82 82),(R (R Z485 u12 12) u26 26)⟩,⟨Z1500,Z5146,(R Z7839 u122 122),Z1500⟩,⟨Z2344,Z5995,Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4470,(R Z7305 u118 118),(R Z723 u74 74)⟩,⟨Z1765,(R Z5284 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R Z6146 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,Z6982,(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z4730,Z7637,(R Z1048 u22 22)⟩,⟨(R Z1975 u118 118),Z5651,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2841 127),Z6454,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4024 u106 106),(R Z7109 u74 74),(R u86 Z290 86)⟩,⟨Z1357,(R (R Z4885 u106 106) u112 112),Z7737,Z1357⟩,⟨Z2150,(R (R Z5839 u106 106) u112 112),Z2150,Z2150⟩,⟨Z3115,(R Z6623 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z601 76),Z4326,(R Z7216 u82 82),(R u76 Z601 76)⟩,⟨Z1539,(R Z5183 u112 112),Z1539,Z1539⟩,⟨Z2361,(R Z6023 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3268 63),(R Z6749 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4518,(R Z7342 u122 122),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),(R (R Z5309 u84 84) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2570 113),(R Z6186 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3539,(R Z6854 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z7012,(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z4775 u84 84),Z7657,(R Z1154 u24 24)⟩,⟨(R u40 Z2032 40),Z5706,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u49 Z2932 49),Z6514,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R (R Z7127 u74 74) u122 122),(R u79 Z344 79)⟩,⟨Z1403,(R Z5062 u84 84),(R Z7761 u118 118),Z1403⟩,⟨Z2230,(R Z5864 u112 112),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6679,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4376 u26 26),(R Z7244 u82 82),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u112 112),Z6063,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),Z4600,(R Z7387 u122 122),(R u79 Z787 79)⟩,⟨(R u36 Z1838 36),(R (R Z5517 u26 26) u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2636 113),(R Z6218 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z6881 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R Z6906 u82 82),(R u1 Z12 1)⟩,⟨Z934,(R Z4654 u106 106),(R Z7451 u118 118),Z934⟩,⟨(R u40 Z1925 40),(R (R Z5567 u26 26) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2706 49),Z6278,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R (R Z7045 u74 74) u82 82),(R u65 Z227 65)⟩,⟨Z1247,Z4830,Z7688,Z1247⟩,⟨Z2083,Z5793,Z2083,Z2083⟩,⟨(R u63 Z3036 63),Z6560,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4198 u26 26) u84 84),(R Z7163 u74 74),(R u1 Z426 1)⟩,⟨Z1471,(R Z5123 u112 112),(R (R Z7796 u118 118) u122 122),Z1471⟩,⟨Z2319,(R Z5963 u82 82),Z2319,Z2319⟩,⟨(R Z3227 u118 118),(R (R Z6711 u118 118) u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z705,Z4436,(R Z7287 u82 82),Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5259 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2522 49),(R (R Z6103 u74 74) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,Z6821,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,Z6940,(R u65 Z31 65)⟩,⟨Z984,Z4706,(R Z7595 u118 118),Z984⟩,⟨Z1941,(R Z5621 u112 112),Z1941,Z1941⟩,⟨(R Z2778 u22 22),Z6410,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3990,(R Z7070 u74 74),(R Z273 u22 22)⟩,⟨Z1315,Z4871,Z7720,Z1315⟩,⟨Z2138,(R Z5818 u106 106),Z2138,Z2138⟩,⟨Z3087,Z6592,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4238 u84 84) u112 112),(R Z7184 u82 82),(R u15 Z531 15)⟩,⟨Z1516,Z5160,Z7843,Z1516⟩,⟨Z2349,Z6000,Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R Z6736 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4484,Z7322,(R u15 Z731 15)⟩,⟨Z1785,(R (R Z5292 u84 84) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2540 113),(R Z6155 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z6839,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z6990 u118 118),(R u65 Z68 65)⟩,⟨Z1075,Z4756,(R Z7641 u118 118),Z1075⟩,⟨(R u40 Z1980 40),Z5660,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2855,Z6460,Z2855,Z2855⟩⟩,⟨⟨Z295,(R Z4034 u112 112),(R Z7114 u74 74),Z295⟩,⟨Z1369,(R Z4890 u112 112),Z7742,Z1369⟩,⟨Z2154,(R Z5846 u106 106),Z2154,Z2154⟩,⟨(R Z3120 u122 122),Z6655,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4344 u106 106),(R Z7229 u82 82),(R u76 Z611 76)⟩,⟨(R u86 Z1544 86),(R Z5188 u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2365,(R Z6027 u122 122),Z2365,Z2365⟩,⟨(R u63 Z3272 63),(R Z6755 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4530,Z7349,(R u79 Z753 79)⟩,⟨(R u36 Z1826 36),(R Z5419 u26 26),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2598 49),(R Z6196 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z6862 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7024,Z141⟩,⟨(R u88 Z1161 88),(R Z4781 u84 84),Z7662,(R u88 Z1161 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5722,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2956 113),(R Z6530 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z4156,(R Z7132 u74 74),Z364⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5069 u84 84) u112 112),(R Z7765 u122 122),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2240,(R Z5870 u112 112),Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z6686 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4390 u26 26),(R Z7248 u82 82),(R u79 Z657 79)⟩,⟨Z1629,(R (R Z5232 u26 26) u84 84),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,Z6776,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4608 u112 112),(R Z7393 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1891,(R (R Z5525 u26 26) u106 106),Z1891,Z1891⟩,⟨(R u36 Z2664 36),(R (R Z6226 u82 82) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3617,(R Z6885 u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R Z6913 u82 82),(R u65 Z19 65)⟩,⟨Z941,(R Z4664 u106 106),(R Z7485 u122 122),Z941⟩,⟨Z1929,(R (R Z5573 u26 26) u112 112),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R Z6286 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3915,(R (R Z7050 u74 74) u82 82),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),Z4840,Z7693,(R Z1260 u26 26)⟩,⟨Z2105,(R Z5800 u106 106),Z2105,Z2105⟩,⟨(R u127 Z3050 127),(R Z6566 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4204 u84 84),(R Z7167 u74 74),(R u65 Z450 65)⟩,⟨Z1490,(R Z5131 u106 106),(R Z7813 u118 118),Z1490⟩,⟨Z2329,Z5970,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z6719,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R Z4444 u106 106),(R (R (R Z7292 u82 82) u118 118) u122 122),Z712⟩,⟨Z1730,(R (R Z5264 u84 84) u112 112),Z1730,Z1730⟩,⟨(R u113 Z2527 113),(R Z6122 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z6826,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z6972,(R u1 Z36 1)⟩,⟨(R Z993 u24 24),(R Z4714 u112 112),(R Z7622 u122 122),(R Z993 u24 24)⟩,⟨Z1955,(R (R Z5634 u106 106) u112 112),Z1955,Z1955⟩,⟨(R u63 Z2815 63),Z6430,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z282,Z4000,(R Z7078 u74 74),Z282⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R Z4876 u106 106),(R Z7726 u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨Z2142,(R Z5824 u112 112),Z2142,Z2142⟩,⟨Z3093,(R Z6600 u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4246 u84 84),(R Z7190 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1531 86),Z5164,(R Z7849 u118 118),(R u86 Z1531 86)⟩,⟨Z2353,Z6011,Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z6740 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4496,(R Z7331 u122 122),(R u15 Z741 15)⟩,⟨Z1810,(R (R Z5296 u84 84) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2544 49),(R Z6160 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3512,Z6844,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z6996,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4763,Z7646,(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2019,Z5678,Z2019,Z2019⟩,⟨(R u88 Z2892 88),Z6483,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z314 15),Z4044,(R Z7118 u74 74),(R u15 Z314 15)⟩,⟨Z1388,(R Z4898 u112 112),(R Z7746 u118 118),Z1388⟩,⟨Z2212,(R Z5850 u106 106),Z2212,Z2212⟩,⟨Z3124,Z6663,Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4356 u112 112),(R Z7235 u82 82),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨Z2369,(R Z6034 u82 82),Z2369,Z2369⟩,⟨(R u127 Z3292 127),(R Z6760 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4542,Z7353,(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5440,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2621 113),(R Z6202 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,(R Z6873 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z7030 u122 122),(R Z162 u12 12)⟩,⟨Z1181,(R Z4806 u106 106),Z7675,Z1181⟩,⟨(R u40 Z2040 40),Z5729,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2976,Z6538,Z2976,Z2976⟩⟩,⟨⟨Z380,(R Z4164 u106 106),(R (R Z7136 u74 74) u122 122),Z380⟩,⟨(R u76 Z1426 76),Z5093,Z7770,(R u76 Z1426 76)⟩,⟨(R u36 Z2247 36),Z5915,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3186,Z6692,Z3186,Z3186⟩⟩,⟨⟨Z669,(R Z4398 u26 26),(R (R Z7255 u82 82) u118 118),Z669⟩,⟨(R u88 Z1646 88),(R Z5238 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6084,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z6782,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4618,(R (R Z7397 u118 118) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,(R (R Z5538 u26 26) u112 112),Z1896,Z1896⟩,⟨Z2669,Z6234,Z2669,Z2669⟩,⟨Z3632,(R Z6891 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z6919,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z4676,Z7568,(R Z967 u84 84)⟩,⟨Z1933,(R (R Z5582 u26 26) u112 112),Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6310,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,(R Z3947 u106 106),(R Z7057 u74 74),Z249⟩,⟨Z1268,Z4851,Z7702,Z1268⟩,⟨Z2121,(R Z5807 u112 112),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6571,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4211 u84 84),(R (R (R Z7172 u74 74) u118 118) u122 122),(R Z481 u12 12)⟩,⟨Z1495,Z5139,Z7833,Z1495⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4458,Z7299,(R Z719 u74 74)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5278 u84 84) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2531 113),(R Z6135 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z6830,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z6978,(R u1 Z40 1)⟩,⟨Z1037,Z4722,(R (R Z7632 u118 118) u122 122),Z1037⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5647 u112 112),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z286,Z4008,(R Z7101 u74 74),Z286⟩,⟨Z1343,Z4880,(R Z7731 u122 122),Z1343⟩,⟨Z2146,(R Z5833 u112 112),Z2146,Z2146⟩,⟨Z3097,Z6616,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),(R Z4314 u26 26),(R Z7198 u82 82),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),(R Z5173 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2357,Z6018,Z2357,Z2357⟩,⟨Z3264,(R Z6745 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4504,Z7338,(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R (R Z5303 u84 84) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),(R (R Z6167 u74 74) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z6850,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7000 u122 122),(R u65 Z117 65)⟩,⟨Z1142,(R (R Z4770 u26 26) u84 84),(R Z7650 u118 118),Z1142⟩,⟨(R Z2027 u104 104),(R Z5692 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6494,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4123 u84 84),(R Z7123 u74 74),(R u79 Z331 79)⟩,⟨Z1393,Z4902,Z7756,Z1393⟩,⟨Z2219,(R Z5857 u112 112),Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R Z6670 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4366,(R Z7239 u82 82),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5223 u26 26) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2394,Z6042,Z2394,Z2394⟩,⟨(R u127 Z3299 127),Z6764,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4592,(R Z7361 u122 122),(R u15 Z767 15)⟩,⟨(R u36 Z1834 36),(R Z5509 u26 26),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2632 113),(R Z6211 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z6877 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3876,(R Z7034 u118 118),Z194⟩,⟨(R u88 Z1217 88),(R Z4818 u26 26),(R Z7680 u118 118),(R u88 Z1217 88)⟩,⟨(R u40 Z2044 40),(R Z5743 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2988 u26 26),Z6547,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4174 u112 112),(R (R Z7144 u74 74) u122 122),(R u88 Z391 88)⟩,⟨(R u76 Z1439 76),(R Z5104 u26 26),Z7787,(R u76 Z1439 76)⟩,⟨Z2254,(R Z5947 u118 118),Z2254,Z2254⟩,⟨Z3196,(R Z6699 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z683,(R (R Z4408 u26 26) u112 112),(R (R Z7264 u82 82) u122 122),Z683⟩,⟨Z1659,(R Z5246 u84 84),Z1659,Z1659⟩,⟨Z2477,Z6091,Z2477,Z2477⟩,⟨Z3375,Z6789,Z3375,Z3375⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4632,Z7429,(R (R Z886 u22 22) u26 26)⟩,⟨Z1905,(R Z5554 u26 26),Z1905,Z1905⟩,⟨(R Z2695 u84 84),Z6254,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3641,(R Z6896 u74 74),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z6901 u82 82),(R u1 Z7 1)⟩,⟨Z922,Z4646,(R Z7442 u118 118),Z922⟩,⟨Z1922,(R (R Z5562 u26 26) u112 112),Z1922,Z1922⟩,⟨Z2700,Z6270,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R (R Z7041 u74 74) u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),(R Z4824 u26 26),(R Z7685 u118 118),(R u88 Z1228 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5751,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u63 Z3024 63),Z6556,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R Z7159 u74 74),(R u1 Z414 1)⟩,⟨Z1465,Z5116,(R Z7793 u122 122),Z1465⟩,⟨Z2295,(R Z5959 u74 74),Z2295,Z2295⟩,⟨Z3219,(R Z6707 u122 122),Z3219,Z3219⟩⟩,⟨⟨Z692,Z4422,(R (R Z7282 u82 82) u122 122),Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2517 49),(R Z6098 u122 122),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3393,Z6818,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z6929,(R u65 Z28 65)⟩,⟨Z978,(R Z4694 u112 112),(R Z7586 u118 118),Z978⟩,⟨(R u40 Z1938 40),(R Z5604 u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2775 u22 22),Z6334,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3980,(R Z7065 u74 74),(R Z270 u22 22)⟩,⟨Z1285,Z4858,(R Z7711 u122 122),Z1285⟩,⟨(R Z2133 u106 106),(R Z5813 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3080,Z6588,Z3080,Z3080⟩⟩,⟨⟨Z512,(R (R Z4226 u84 84) u106 106),(R Z7178 u82 82),Z512⟩,⟨Z1503,Z5147,(R Z7840 u118 118),Z1503⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6732 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4478,(R Z7306 u122 122),(R u15 Z727 15)⟩,⟨(R u36 Z1770 36),(R (R Z5285 u84 84) u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2536 113),(R Z6147 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z6836,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z6983,(R u1 Z45 1)⟩,⟨(R u86 Z1051 86),(R Z4751 u84 84),Z7638,(R u86 Z1051 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5654,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),Z6455,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,Z4028,(R Z7110 u74 74),Z291⟩,⟨Z1363,(R Z4886 u106 106),Z7738,Z1363⟩,⟨Z2151,(R Z5841 u106 106),Z2151,Z2151⟩,⟨Z3117,(R Z6624 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z608 76),Z4336,(R (R Z7226 u82 82) u122 122),(R u76 Z608 76)⟩,⟨(R u86 Z1540 86),Z5185,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2362,(R Z6024 u118 118),Z2362,Z2362⟩,⟨(R u63 Z3269 63),(R Z6752 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4522,Z7343,(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5310 u84 84),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6190 u82 82),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3540,(R Z6855 u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,Z7013,(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z4776 u84 84),(R Z7658 u118 118),(R u88 Z1156 88)⟩,⟨(R u40 Z2033 40),Z5707,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2952 113),Z6518,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R Z7128 u74 74),(R u79 Z346 79)⟩,⟨Z1412,(R Z5064 u84 84),(R Z7762 u122 122),Z1412⟩,⟨Z2236,(R Z5865 u112 112),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z6682 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4378 u26 26),(R Z7245 u82 82),(R u79 Z647 79)⟩,⟨Z1606,(R (R Z5229 u26 26) u84 84),Z1606,Z1606⟩,⟨(R Z2399 u106 106),Z6064,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4602,Z7389,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,(R Z5520 u26 26),Z1871,Z1871⟩,⟨Z2645,(R Z6220 u82 82),Z2645,Z2645⟩,⟨Z3614,(R Z6882 u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z6907 u82 82),(R u1 Z15 1)⟩,⟨Z935,(R Z4656 u106 106),Z7476,Z935⟩,⟨(R u40 Z1926 40),(R (R (R Z5568 u26 26) u106 106) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2707 49),Z6282,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3895,(R (R Z7047 u74 74) u82 82),(R u65 Z232 65)⟩,⟨Z1248,(R Z4834 u112 112),Z7689,Z1248⟩,⟨Z2084,(R Z5797 u106 106),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z6562 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4199 u26 26) u84 84),(R Z7164 u74 74),(R u65 Z446 65)⟩,⟨Z1478,Z5125,(R Z7807 u122 122),Z1478⟩,⟨Z2326,(R Z5964 u82 82),Z2326,Z2326⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6713 u74 74),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z706,Z4438,(R (R Z7289 u82 82) u122 122),Z706⟩,⟨Z1712,(R Z5260 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6106 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z6823,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R Z6945 u122 122),(R u65 Z32 65)⟩,⟨Z985,Z4708,(R Z7596 u122 122),Z985⟩,⟨Z1942,Z5623,Z1942,Z1942⟩,⟨(R Z2779 u22 22),Z6411,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z275,Z3992,(R Z7071 u74 74),Z275⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z4872 u112 112),(R Z7722 u122 122),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2139,(R (R Z5819 u106 106) u112 112),Z2139,Z2139⟩,⟨Z3089,(R Z6595 u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4240 u84 84) u112 112),(R Z7185 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5161 u112 112),(R Z7845 u122 122),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2350,Z6006,Z2350,Z2350⟩,⟨(R u127 Z3256 127),(R Z6737 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4486 u106 106),Z7324,(R u15 Z732 15)⟩,⟨Z1791,(R (R Z5293 u84 84) u106 106),Z1791,Z1791⟩,⟨Z2541,(R Z6156 u74 74),Z2541,Z2541⟩,⟨Z3498,Z6840,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R Z6991 u122 122),Z88⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4757,(R Z7642 u122 122),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1989,Z5661,Z1989,Z1989⟩,⟨Z2859,Z6470,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4036 u112 112),(R Z7115 u74 74),Z300⟩,⟨Z1370,(R Z4894 u112 112),Z7743,Z1370⟩,⟨Z2155,(R (R Z5847 u106 106) u112 112),Z2155,Z2155⟩,⟨(R Z3121 u122 122),Z6659,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4350,(R Z7232 u82 82),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1545,(R Z5189 u112 112),Z1545,Z1545⟩,⟨Z2366,(R Z6028 u122 122),Z2366,Z2366⟩,⟨(R u63 Z3273 63),(R Z6756 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4534,Z7350,(R u79 Z754 79)⟩,⟨(R u36 Z1827 36),(R Z5420 u26 26),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2609 49),(R Z6198 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,Z6870,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z147,Z3863,(R Z7025 u118 118),Z147⟩,⟨(R u88 Z1162 88),(R Z4782 u84 84),(R Z7665 u118 118),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5723,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4158,(R Z7133 u74 74),(R u40 Z366 40)⟩,⟨Z1421,(R Z5070 u84 84),(R Z7766 u118 118),Z1421⟩,⟨Z2241,(R Z5871 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z6687 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4392 u26 26),(R Z7251 u82 82),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z5234 u26 26) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6078,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z6777 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4610,(R Z7394 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R Z5531 u26 26),Z1892,Z1892⟩,⟨Z2665,(R (R Z6227 u82 82) u118 118),Z2665,Z2665⟩,⟨Z3618,(R Z6886 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z6914 u82 82),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z4666 u106 106),(R Z7487 u122 122),(R Z964 u84 84)⟩,⟨Z1930,(R (R Z5577 u26 26) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R Z6290 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3931,(R (R (R Z7051 u74 74) u82 82) u118 118),(R u65 Z239 65)⟩,⟨Z1262,(R Z4845 u112 112),Z7694,Z1262⟩,⟨Z2107,(R Z5801 u106 106),Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z6567 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4206 u84 84),(R (R Z7169 u74 74) u122 122),(R u65 Z452 65)⟩,⟨Z1491,(R Z5134 u112 112),(R Z7814 u122 122),Z1491⟩,⟨Z2330,Z5979,Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z6720,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z713,Z4450,Z7295,Z713⟩,⟨Z1737,(R Z5265 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2528 113),(R Z6126 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z6827 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z6973,(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R Z4716 u112 112),(R Z7626 u122 122),(R Z995 u24 24)⟩,⟨Z1957,(R Z5636 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2820 63),Z6431,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4002,(R (R Z7080 u74 74) u118 118),(R u86 Z283 86)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z4877,Z7727,(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨Z2143,Z5825,Z2143,Z2143⟩,⟨Z3094,Z6607,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),(R Z4250 u84 84),(R Z7191 u82 82),(R u79 Z550 79)⟩,⟨Z1532,(R Z5165 u106 106),(R Z7850 u122 122),Z1532⟩,⟨Z2354,Z6012,Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z6742 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4498 u112 112),Z7332,(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R (R Z5297 u84 84) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),(R (R Z6162 u74 74) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z6845,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z113,Z3817,Z6997,Z113⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4764 u112 112),Z7647,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2022,Z5679,Z2022,Z2022⟩,⟨(R u88 Z2903 88),(R Z6486 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z317 15),Z4046,(R Z7119 u74 74),(R u15 Z317 15)⟩,⟨Z1389,(R Z4899 u112 112),(R Z7747 u122 122),Z1389⟩,⟨Z2214,(R Z5852 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z6664,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4358,(R (R Z7236 u82 82) u118 118),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2382,(R Z6036 u82 82),Z2382,Z2382⟩,⟨(R u127 Z3294 127),(R Z6761 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4544,Z7356,(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5490 u106 106) u112 112),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2622 113),(R Z6203 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z6874,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3873,Z7031,(R u76 Z172 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4809 u112 112),(R Z7677 u122 122),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 (R u36 Z2041 36) 40),(R (R Z5734 u106 106) u112 112),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2977,Z6539,Z2977,Z2977⟩⟩,⟨⟨(R u88 Z382 88),Z4166,(R Z7139 u74 74),(R u88 Z382 88)⟩,⟨(R u76 Z1430 76),(R Z5095 u106 106),(R Z7775 u122 122),(R u76 Z1430 76)⟩,⟨Z2248,Z5935,Z2248,Z2248⟩,⟨Z3188,(R Z6694 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z671,(R Z4400 u26 26),(R (R Z7256 u82 82) u122 122),Z671⟩,⟨(R u88 Z1649 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6086,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z6783,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4620,(R Z7422 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R Z5541 u26 26),Z1899,Z1899⟩,⟨Z2678,Z6242,Z2678,Z2678⟩,⟨Z3635,(R Z6892 u74 74),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,Z6920,(R u65 Z24 65)⟩,⟨Z969,(R Z4678 u112 112),Z7573,Z969⟩,⟨Z1934,(R (R Z5583 u26 26) u112 112),Z1934,Z1934⟩,⟨(R Z2750 u118 118),Z6311,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z256,(R Z3959 u112 112),(R Z7058 u74 74),Z256⟩,⟨Z1273,(R Z4852 u106 106),(R Z7703 u118 118),Z1273⟩,⟨Z2122,Z5808,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6580,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4212 u84 84),(R Z7173 u82 82),(R (R Z482 u12 12) u26 26)⟩,⟨Z1496,(R Z5141 u106 106),Z7834,Z1496⟩,⟨Z2341,Z5991,Z2341,Z2341⟩,⟨(R u127 Z3248 127),Z6728,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4460,Z7301,(R Z720 u74 74)⟩,⟨(R Z1761 u100 100),(R (R Z5281 u84 84) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6136 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z6831,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z6979,(R u1 Z41 1)⟩,⟨Z1038,Z4724,Z7633,Z1038⟩,⟨(R Z1972 u104 104),(R Z5648 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6445 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4014,(R (R Z7106 u74 74) u122 122),(R u86 Z287 86)⟩,⟨Z1344,Z4881,(R (R Z7732 u118 118) u122 122),Z1344⟩,⟨Z2147,(R Z5834 u112 112),Z2147,Z2147⟩,⟨Z3105,Z6619,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z557 79),(R Z4316 u26 26),(R Z7199 u82 82),(R u79 Z557 79)⟩,⟨Z1536,(R (R Z5174 u106 106) u112 112),Z1536,Z1536⟩,⟨Z2358,Z6019,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z6746 u74 74) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4506,Z7339,(R u79 Z746 79)⟩,⟨Z1817,(R Z5306 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2549 49),(R Z6170 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,Z6851,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,Z7004,(R u65 Z118 65)⟩,⟨Z1145,(R Z4771 u84 84),(R Z7651 u122 122),Z1145⟩,⟨(R Z2028 u104 104),(R Z5698 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6495,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4124 u84 84),(R Z7124 u74 74),(R u79 Z334 79)⟩,⟨Z1394,(R (R Z5059 u26 26) u84 84),(R Z7758 u122 122),Z1394⟩,⟨Z2223,(R Z5858 u112 112),Z2223,Z2223⟩,⟨(R u127 Z3151 127),(R Z6671 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4370 u26 26),(R Z7240 u82 82),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5224 u26 26) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6050,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3316 u112 112),Z6767,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4593 u106 106),Z7367,(R u15 Z768 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5510 u26 26),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2633 113),(R Z6214 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,Z6878,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,(R Z7035 u122 122),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R (R Z4819 u26 26) u106 106),(R Z7681 u122 122),(R u88 Z1218 88)⟩,⟨(R u40 Z2045 40),(R Z5747 u112 112),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2989 u26 26),Z6548,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4176 u112 112),(R Z7147 u74 74),(R u88 Z393 88)⟩,⟨(R Z1442 u84 84),(R Z5106 u26 26),Z7788,(R Z1442 u84 84)⟩,⟨(R u36 Z2256 36),Z5954,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3197,(R Z6700 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4410 u26 26),(R Z7266 u82 82),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6092,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,Z6790,Z3376,Z3376⟩⟩,⟨⟨(R Z887 u22 22),(R Z4634 u112 112),Z7430,(R Z887 u22 22)⟩,⟨Z1911,(R (R Z5555 u26 26) u112 112),Z1911,Z1911⟩,⟨(R (R Z2696 u84 84) u100 100),Z6255,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3642,(R Z6897 u74 74),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33707 ok33707)
