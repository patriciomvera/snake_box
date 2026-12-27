import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163272884248) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1135007169977434136) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1004384089891045384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 945837291111645204) (lf 16577880279) (lf 16577880279))) (node (node (lf 79791760605869320014209030) (lf 107214061338670) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8929043885775664726162) (lf 819740899725983772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 122609640030264) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067569) (lf 108862657576996) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731940489) (lf 1080981571400237142) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 1117002666804314152) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 7969795155348894924808) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 945849387484594218) (lf 3162419) (lf 3162419))) (node (node (lf 12550643867) (lf 9298059812248247402512) (lf 12550643867) (lf 12550643867)) (node (lf 13490512009) (lf 1135006070466052148) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 9395699724) (lf 16175194343) (lf 16175194343)) (node (lf 3342691) (lf 9003002007648207601732) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1080976068271767576) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327403610133) (lf 1004410478438940684) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 9932996628) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11476787339) (lf 107214463991860) (lf 11476787339) (lf 11476787339)) (node (lf 12148170901) (lf 9298077833243826683932) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 14967046232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 6567806593440074252326) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 927820693310210064) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 1080983764853276712) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 120955406614536) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 134152364916786) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 837755296490422296) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 1080963973643927606) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 115458116829196) (lf 1974511) (lf 1974511)) (node (lf 3506553) (lf 9003002010946742485066) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 107214463729704) (lf 10000343173) (lf 10000343173)) (node (lf 164933992267812) (lf 1135024762163740696) (lf 164933992267812) (lf 164933992267812)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 7969741127546529169444) (lf 16846250171) (lf 16846250171))) (node (node (lf 112710479126669) (lf 1135007172595253302) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 918829986595848232) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 7969624018563054534664) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389))) (node (node (lf 98966516703364) (lf 810727101253877776) (lf 98966516703364) (lf 98966516703364)) (node (lf 125907840344261) (lf 1135002771931168814) (lf 125907840344261) (lf 125907840344261)) (node (lf 16711999689) (lf 666609717912698892) (lf 16711999689) (lf 16711999689)) (node (lf 3162443) (lf 108858899480632) (lf 3162443) (lf 3162443))) (node (node (lf 188431) (lf 5637472280) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 1080973869248577608) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528306159701) (lf 7231862348601457147924) (lf 66528306159701) (lf 66528306159701)) (node (lf 107212047581200) (lf 1098999263142969436) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13355786375) (lf 119859854393384) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1116978477548240924) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426865689) (lf 122606553235492) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056891) (lf 7969795170742057713700) (lf 1056891) (lf 1056891))) (node (node (lf 13892722831) (lf 1080976073842098252) (lf 13892722831) (lf 13892722831)) (node (lf 66524279021593) (lf 100061195714600) (lf 66524279021593) (lf 66524279021593)) (node (lf 193522637176864) (lf 7231862342004387381256) (lf 193522637176864) (lf 193522637176864)) (node (lf 3211559) (lf 9002812842170206535722) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846101) (lf 7600869285471334072336) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466157489772093634) (lf 8855337974269622157364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 91268860657676) (lf 16846250187) (lf 16846250187)) (node (lf 3277145) (lf 108864805060676) (lf 3277145) (lf 3277145))) (node (node (lf 270353) (lf 918833285130780696) (lf 270353) (lf 270353)) (node (lf 1504262753983447054) (lf 9298140910026889052236) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104933028021) (lf 6567806583544469602324) (lf 139104933028021) (lf 139104933028021)) (lf 1080971122617221136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658683621400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1116994970222805016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610195) (lf 122604673761288) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 1098959680723943444) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174032212100) (lf 981891932828155950) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579237) (lf 837755298235498524) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 1004418178778546244) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 118758262374436) (lf 1056881) (lf 1056881))) (node (node (lf 5570207763) (lf 1117012567442522202) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 981896874993221672) (lf 2072763) (lf 2072763)) (node (lf 1990819) (lf 9127264264) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 1098971775352274986) (lf 3375413) (lf 3375413))) (node (node (lf 14698111115) (lf 963849490866536464) (lf 14698111115) (lf 14698111115)) (node (lf 972888033719779464) (lf 9150566944242804670516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 1098955282677432332) (lf 16040943791) (lf 16040943791)) (node (lf 3457393) (lf 120959567364166) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 927848736091652124) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 963883575726948376) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 1004418175020449804) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 945837292856688660) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 1116991671687872547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148056213) (lf 9298086840443081441308) (lf 12148056213) (lf 12148056213)) (node (lf 8389369947) (lf 16376389748) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 765703203366191142) (lf 3457297) (lf 3457297))) (node (node (lf 83417800140907063963435012) (lf 1080943082922508304) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1614019) (lf 1135039055815114792) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 8117540244724680163336) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 9003001997752602951730) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230797) (lf 963856087935844376) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634004080183119200394) (lf 9298276005921082507318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219)) (node (lf 3391869) (lf 120960775323736) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 107214866432040) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 1117024657037197336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061472918) (lf 1004393987374891044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 765702100364902436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 918820095555379338) (lf 107214866645050) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252212596886) (lf 1116988373152940072) (lf 135252212596886) (lf 135252212596886)) (node (lf 139103053652125) (lf 6567707497755597504520) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522845) (lf 9002893904764476096550) (lf 3522845) (lf 3522845))) (node (node (lf 5838659603) (lf 79170474672144) (lf 5838659603) (lf 5838659603)) (node (lf 1026930679425286276) (lf 8855256909476329340980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081609) (lf 738667308461096972) (lf 16712081609) (lf 16712081609)) (node (lf 3457359) (lf 14496235576) (lf 3457359) (lf 3457359))) (node (node (lf 1269911) (lf 136347495235608) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 927853679062138956) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528306045013) (lf 7969732111551181389844) (lf 66528306045013) (lf 66528306045013)) (lf 783715955024183312))) (node (node (node (lf 13355901063) (lf 138549404860456) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 783712102706954268) (lf 16174669969) (lf 16174669969)) (node (lf 66526426767385) (lf 1004410480452206634) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007727) (lf 11006312484) (lf 1007727) (lf 1007727))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289616048152) (lf 1135007169977434152) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 942183) (lf 738665112927502344) (lf 942183) (lf 942183)) (node (lf 3375401) (lf 972870983906426922) (lf 3375401) (lf 3375401))) (node (node (lf 84628054144109948558278664) (lf 9150395787665754980368) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486466157489704943750) (lf 8043699249423435006004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194667) (lf 765688906225369100) (lf 7584194667) (lf 7584194667)) (node (lf 3490139) (lf 909834884116725828) (lf 3490139) (lf 3490139))) (node (node (lf 1351843) (lf 981883680853491736) (lf 1351843) (lf 1351843)) (node (lf 1071978770998050958) (lf 1080977167783460942) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863540) (lf 765693307761541140) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 10939072536)))) (node (node (node (node (lf 1335429) (lf 136350381572120) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 963880277192015896) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 14966390792) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 8117450179329202356244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 109960827576454) (lf 1116999921649516590) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 8855337961075482624028) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 14966898758) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 945846088949710884) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 2072757) (lf 113255335444520) (lf 2072757) (lf 2072757)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 3473719) (lf 972875381952938034) (lf 3473719) (lf 3473719))) (node (node (lf 15944730714125) (lf 9150566924451595370512) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 9298276004821570879540) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 8117450174931155845132) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178869) (lf 115462277578826) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 117653516222488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104419557713788950) (lf 1004392886789505044) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 9002983966861419020308) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946296333) (lf 878304194132918326) (lf 1946296333) (lf 1946296333)) (node (lf 1098977826827436180) (lf 1116978477548601372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 122610042896472) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 801732000385220646) (lf 3277077) (lf 3277077))) (node (node (lf 83418980840616371656237060) (lf 6641530507245635469328) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1613893) (lf 819750795330633774) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 6272559594774731063308) (lf 1892519) (lf 1892519)) (node (lf 3195205) (lf 945863679390810168) (lf 3195205) (lf 3195205))) (node (node (lf 14832345237) (lf 1134992876326060056) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688581) (lf 1080966172667183162) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 972854492574449676) (lf 16443662547) (lf 16443662547)) (node (lf 3506557) (lf 134155183489116) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 112163272884264) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 819740897712603164) (lf 11745452199) (lf 11745452199)) (node (lf 5973401673) (lf 1004410480049553444) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227553884) (lf 7748398213060121411620) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973579) (lf 1116999922454822970) (lf 1140973579) (lf 1140973579)) (node (lf 31339772813337) (lf 918833285130780712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135028616763637916) (lf 7748299118475156291592) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490079) (lf 11140956198) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 1116971880478474256) (lf 12282159239) (lf 12282159239)) (node (lf 56630687948871) (lf 837768492375031860) (lf 56630687948871) (lf 56630687948871)) (node (lf 136354878750920) (lf 7748371178268217606156) (lf 136354878750920) (lf 136354878750920)) (node (lf 3293523) (lf 972892974139195448) (lf 3293523) (lf 3293523))) (node (node (lf 1826967) (lf 95663149137944) (lf 1826967) (lf 1826967)) (node (lf 990904631520952460) (lf 963882476215369804) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389300) (lf 747678905762365460) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 837759150552727568))) (node (node (node (lf 22541666230281) (lf 819750800632234030) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 7527082315773431414812) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564376776) (lf 1099000916034355242) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 90167201693732) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 1135020368882270286) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 981886979388424232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 107763548586026) (lf 3457325) (lf 3457325))) (node (node (lf 84628054252200188107194376) (lf 9150404794865009737744) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964745) (lf 927840484922605620) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 7969759128750899150860) (lf 7584194637) (lf 7584194637)) (node (lf 3440993) (lf 13154222148) (lf 3440993) (lf 3440993))) (node (node (lf 1351717) (lf 900819985864507416) (lf 1351717) (lf 1351717)) (node (lf 50033618231379) (lf 1117010363385823316) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 97866467393556) (lf 2023543) (lf 2023543)) (lf 98966985670680)))) (node (node (node (node (lf 1335431) (lf 107212853018652) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1135017065582231576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672078421) (lf 1099000913752653832) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872496543863466033208) (lf 111060607123476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9597722763) (lf 878301994975412276) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 1004418179181199434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 9002983975657512042532) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 819734300642705424) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 131948912214056) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 882803390747803698) (lf 3277113) (lf 3277113))) (node (node (lf 10478164982626875818004) (lf 85764591550488) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113813212455051) (lf 918834385179476022) (lf 113813212455051) (lf 113813212455051)) (node (lf 202317723713644) (lf 111060070252556) (lf 202317723713644) (lf 202317723713644)) (node (lf 3375481) (lf 134153975529546) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 7315218469) (lf 138546787287064) (lf 7315218469) (lf 7315218469)) (node (lf 119311441748119) (lf 1004410478975811604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 6272640672762163413028) (lf 16980598971) (lf 16980598971))) (node (node (lf 112709673787531) (lf 107214598209590) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855654) (lf 9298239962830412316700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 6051162634893771505672) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 945847186716295206) (lf 3408153) (lf 3408153))) (node (node (lf 85771907383428) (lf 702640712344371216) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926090784102505085681668) (lf 9150503890549486485550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 1098986069003108408) (lf 3162439) (lf 3162439))) (node (node (lf 270359) (lf 102258474024984) (lf 270359) (lf 270359)) (node (lf 51132458688525) (lf 9298276008120105762874) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 1098955282677858316) (lf 16846315731) (lf 16846315731)) (node (lf 3408255) (lf 9003002015344788996178) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4765048839) (lf 13086916648) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 927827290380107804) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 14966620196) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599029) (lf 9002776810074652622884) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301985295) (lf 112163272949836) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 1116991671687872552) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 6125057697579801018376) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 972868786225610790) (lf 3260709) (lf 3260709))) (node (node (lf 48929945346069) (lf 6715425569931664982032) (lf 48929945346069) (lf 48929945346069)) (node (lf 113812943986823) (lf 7527172400960118521908) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 9002749775282748817420) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 1098997064119550008) (lf 3424599) (lf 3424599))) (node (node (lf 2214830097) (lf 1135002771930857496) (lf 2214830097) (lf 2214830097)) (node (lf 120960037978252) (lf 1135019264605585484) (lf 120960037978252) (lf 120960037978252)) (node (lf 112434676557187076642734132) (lf 7969741118750436147220) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 927848735286345744))) (node (node (node (lf 79790579942186610048679940) (lf 918841538044854318) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816619602099) (lf 8855247889082935050268) (lf 102816619602099) (lf 102816619602099)) (node (lf 16644776136) (lf 1099000916571226162) (lf 16644776136) (lf 16644776136)) (node (lf 2023647) (lf 7969876235535350530084) (lf 2023647) (lf 2023647))) (node (node (lf 1224996691971784712) (lf 131954482479188) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16845856947) (lf 918844280247222312) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 93467615510536) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 891806191956049962) (lf 3408175) (lf 3408175))) (node (node (lf 3959644179) (lf 9297996761853464100880) (lf 3959644179) (lf 3959644179)) (node (lf 13490512069) (lf 963869282075836468) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 97865930522636) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 9002956971651933814852) (lf 3539297) (lf 3539297))) (node (node (lf 125356406513826) (lf 963870381587218456) (lf 125356406513826) (lf 125356406513826)) (node (lf 133605092909203) (lf 1117024657037197396) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803)) (lf 102265520603160))))) (node (node (node (node (node (lf 155653) (lf 113262784528408) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 918836583665713176) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 1004392885984198664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 972858889278521364) (lf 16577880247) (lf 16577880247))) (node (node (lf 79791760605869320014209028) (lf 963865988708352046) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8929061900174174208146) (lf 9150404801462079504412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626072694859) (lf 122610042732600) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 891802893421166628) (lf 1056893) (lf 1056893))) (node (node (lf 79724123619464) (lf 1117010366271782998) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126002723126591642) (lf 1135017065582231592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 801715507710803976) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 972870985248866346) (lf 3277107) (lf 3277107))) (node (node (lf 14698127515) (lf 918813494458548240) (lf 14698127515) (lf 14698127515)) (node (lf 14564270277) (lf 8855401024664405458996) (lf 14564270277) (lf 14564270277)) (node (lf 16175194319) (lf 972854491232010252) (lf 16175194319) (lf 16175194319)) (node (lf 3285391) (lf 1098986069003436100) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 878304192388087836) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 1117004865827602456) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045637) (lf 1004411577950584844) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130777) (lf 134150351650836) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476885643) (lf 963877534721294388) (lf 11476885643) (lf 11476885643)) (node (lf 16443154611) (lf 927827290783072284) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 765703199876530214) (lf 3375377) (lf 3375377))) (node (node (lf 46731190542357) (lf 79170474541072) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 1117012562409111592) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 9127690248) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 9002956961756329164850) (lf 3440955) (lf 3440955))) (node (node (lf 10537361557) (lf 918820090991050776) (lf 10537361557) (lf 10537361557)) (node (lf 129206509461643) (lf 1116992771199762486) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 118756651761676) (lf 1990771) (lf 1990771)) (node (lf 3187075) (lf 1098989367538319434) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 100066497314856) (lf 11074084997) (lf 11074084997)) (node (lf 164933992267788) (lf 1080983764853276696) (lf 164933992267788) (lf 164933992267788)) (node (lf 9076798002144061571270) (lf 1004421474092253204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 747687705345048612) (lf 16846119099) (lf 16846119099))) (node (node (lf 112710479093893) (lf 1135014320695902262) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 927837185984806952) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766861) (lf 630578721870413832) (lf 139103053766861) (lf 139103053766861)) (node (lf 3391773) (lf 7748515307749944885286) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 819734300642836496) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 7379517383576880857140) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081637) (lf 6125057699778824273932) (lf 16712081637) (lf 16712081637)) (node (lf 3391821) (lf 13556596792) (lf 3391821) (lf 3391821))) (node (node (lf 516119) (lf 117653515862040) (lf 516119) (lf 516119)) (node (lf 59929625468941) (lf 1117002666804412488) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329415253) (lf 7305649324896429572116) (lf 68727329415253) (lf 68727329415253)) (lf 878287698908119056))) (node (node (node (lf 11208351879) (lf 131952334995496) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1134992876326158364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120901705) (lf 1099000915631702052) (lf 8120901705) (lf 8120901705)) (node (lf 1056887) (lf 801730900873592868) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 1117004870861127756) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750364200) (lf 963870381587218472) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 193522637144096) (lf 90169080578056) (lf 193522637144096) (lf 193522637144096)) (node (lf 3260711) (lf 882798990016839722) (lf 3260711) (lf 3260711))) (node (node (lf 31338296188937) (lf 810727103401459728) (lf 31338296188937) (lf 31338296188937)) (node (lf 7896134315035445444742) (lf 9150485879449511854132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 7748380185467472363532) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 111063828348996) (lf 3359067) (lf 3359067))) (node (node (lf 303139) (lf 927840484519739416) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 9298276018015710412876) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 765693304271880212) (lf 136905641205941) (lf 136905641205941)) (lf 1116999919636250640)))) (node (node (node (node (lf 1106053) (lf 117660831105048) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1135009369000722456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369429) (lf 1004410478170505224) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 107762072190996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 900799099506311300) (lf 1080959579020197934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 8855274910680699322396) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 1004421477313478724) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 11006738468) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 1135026965952036954) (lf 5570453523) (lf 5570453523)) (node (lf 16980074677) (lf 1080976068271767592) (lf 16980074677) (lf 16980074677)) (node (lf 1597603) (lf 972852292208754696) (lf 1597603) (lf 1597603)) (node (lf 3391797) (lf 882803388063350834) (lf 3391797) (lf 3391797))) (node (node (lf 14698373275) (lf 1080943082922999824) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 9298140896832749518900) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 13288439878) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 85767544397852) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 1080977167783411736) (lf 129204361715851) (lf 129204361715851)) (node (lf 102762974726248130400632852) (lf 1004421473555382284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615731) (lf 9002956945263654748180) (lf 8389615731) (lf 8389615731))) (node (node (lf 1155085) (lf 1116991671687995444) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 963856087936303132) (lf 16443154597) (lf 16443154597)) (node (lf 6241869853) (lf 1004421478253002834) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 801731996895559718) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840616371656237074) (lf 1116971880478343184) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1630403) (lf 1135043453861691432) (lf 1630403) (lf 1630403)) (node (lf 1958119) (lf 972852293551194120) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 891820483057057848) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 981870486713761816) (lf 14832345243) (lf 14832345243)) (node (lf 8634058123378647646346) (lf 900822185693216826) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 8117513225325939146764) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 14496399448) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 109962102112296) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 1135039055815114776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 1004396186398179364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 7231889378995314442276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 918820095354028164) (lf 963877535123947578) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212498582) (lf 819754091852234792) (lf 135252212498582) (lf 135252212498582)) (node (lf 138553297944780) (lf 666607515399782408) (lf 138553297944780) (lf 138553297944780)) (node (lf 3359007) (lf 108862791794726) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 963849490866176016) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878448541828) (lf 9297978767246163886132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664420122824) (lf 7231862344203410636812) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539279) (lf 14764703800) (lf 3539279) (lf 3539279))) (node (node (lf 1269903) (lf 138546786926616) (lf 1269903) (lf 1269903)) (node (lf 121509793849485) (lf 8855365009061525962828) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 8117306064141126238228) (lf 66528305913909) (lf 66528305913909)) (lf 878297594512916496))) (node (node (node (lf 13356032135) (lf 138551552344104) (lf 13356032135) (lf 13356032135)) (node (lf 1974417) (lf 9150368772665060474908) (lf 1974417) (lf 1974417)) (node (lf 103972048106303450790821912) (lf 1004413778987139114) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974959) (lf 945846087204667428) (lf 974959) (lf 974959))) (node (node (lf 7600842263877932630150) (lf 981897981551394894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 900822184887795752) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 9002749773083725561864) (lf 942187) (lf 942187)) (node (lf 3522857) (lf 990885382684344362) (lf 3522857) (lf 3522857))) (node (node (lf 84628054252200188107210772) (lf 9297969740255699828752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 8855355988668131672116) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 7231889365801174908940) (lf 8389501035) (lf 8389501035)) (node (lf 3318163) (lf 115461874925636) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 1080962874132037656) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 1135020364117213262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498612) (lf 9002776801278559600660) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13086556184)))) (node (node (node (node (lf 1597573) (lf 136352529055768) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 981894675969933336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515480) (lf 882786898073387028) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 109960827576452) (lf 1135002774548742190) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412501) (lf 9298059818845317169180) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 1004421477447696454) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 9002956954059747770404) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 2072733) (lf 1117005965339246632) (lf 2072733) (lf 2072733)) (node (lf 7315693605) (lf 7748515291257270468616) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 97863783088178) (lf 3506487) (lf 3506487))) (node (node (lf 51129237020685) (lf 9150666003643397701648) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233316286277107722) (lf 837769591886659638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 882782500026875916) (lf 1974385) (lf 1974385)) (node (lf 3277173) (lf 118760812511306) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1409392645) (lf 981891931620196380) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 119852807913496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104419557713690646) (lf 1004393986301149204) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599027) (lf 990873289130475540) (lf 16980599027) (lf 16980599027))) (node (node (lf 5167521805) (lf 900827140072210486) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 1134992876326518812) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 1099000919121363032) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 882796790993584166) (lf 3293461) (lf 3293461))) (node (node (lf 99516339626131) (lf 7379400270195359711248) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042086981) (lf 837765193840148526) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 6567707499954620760076) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 972885277557686328) (lf 3260741) (lf 3260741))) (node (node (lf 14832345229) (lf 95660598951960) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710789) (lf 1135009369000935482) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 9002983962463372509196) (lf 16443662515) (lf 16443662515)) (node (lf 3539325) (lf 16375513196) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 113260637044776) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 837755296490520604) (lf 11745452175) (lf 11745452175)) (node (lf 8120901719) (lf 1004411579561197604) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675347548) (lf 7969759141945038684196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1140973575) (lf 1135014320964337722) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136309) (lf 98961684070440) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297830044) (lf 7969660047360073564168) (lf 138553297830044) (lf 138553297830044)) (node (lf 3522847) (lf 134151559610406) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 1134986279256391696) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 8855274923874838855732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855944) (lf 7969732107153134878732) (lf 136355549855944) (lf 136355549855944)) (node (lf 3424597) (lf 990907372917112888) (lf 3424597) (lf 3424597))) (node (node (lf 1826959) (lf 963865983540641816) (lf 1826959) (lf 1826959)) (node (lf 112713499443340) (lf 981896874993287244) (lf 112713499443340) (lf 112713499443340)) (node (lf 112434676557187077582258228) (lf 7231871355800711905300) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 878304191582781456))) (node (node (node (lf 40133852274697) (lf 878301994572759086) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319406406334308386) (lf 7600869292068403839004) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16644776150) (lf 122607492333618) (lf 16644776150) (lf 16644776150)) (node (lf 2056431) (lf 1098968476816965668) (lf 2056431) (lf 2056431))) (node (node (lf 10035172900632860393480) (lf 117660831105108) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957843482) (lf 1080966172666970152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 7969741112153366380552) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 7969876238833885413418) (lf 3506477) (lf 3506477))) (node (node (lf 1269787) (lf 7527109330774125920272) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 8043708256622689763380) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501005) (lf 8117333081340843999244) (lf 8389501005) (lf 8389501005)) (node (lf 3473761) (lf 134153572876356) (lf 3473761) (lf 3473761))) (node (node (lf 3557105701) (lf 918834384642424856) (lf 3557105701) (lf 3557105701)) (node (lf 102158438002440724053245970) (lf 1135024762163740756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 7748434233061047418900) (lf 8121147479) (lf 8121147479)) (lf 107214463729688)))) (node (node (node (node (lf 1597575) (lf 783715955829489692) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 927853678659469336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076821) (lf 1004392886252634124) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710259286072) (lf 115458653700116) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10403029131) (lf 918841538447507508) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 8043699236229295472668) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 122609103372362) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 990882085223497764) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 837748699420622864) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 136347495596072) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 111059801817096) (lf 2007269) (lf 2007269)) (node (lf 3309881) (lf 9002893911361545863218) (lf 3309881) (lf 3309881))) (node (node (lf 10478164982626875817996) (lf 783712100156669976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314784459) (lf 8855355989767643299894) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 7969903243938975268876) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408249) (lf 972888577434910794) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 95668450738216) (lf 4630683653) (lf 4630683653)) (node (lf 7315218445) (lf 981902372551442456) (lf 7315218445) (lf 7315218445)) (node (lf 119311441649815) (lf 1004411578487455764) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 747687701855387684) (lf 16846315739) (lf 16846315739))) (node (node (lf 112710479093899) (lf 963877534855512118) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 6272523563778688778248) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 972868784883171366) (lf 3424537) (lf 3424537))) (node (node (lf 98966516703378) (lf 8855139796094808195088) (lf 98966516703378) (lf 98966516703378)) (node (lf 97926681079912863791333380) (lf 963865983540953134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 7748299120674179547148) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 13288128568) (lf 3260743) (lf 3260743))) (node (node (lf 270351) (lf 109955994943512) (lf 270351) (lf 270351)) (node (lf 59928551710733) (lf 918844280784126024) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 6125057704176870785044) (lf 16846315699) (lf 16846315699)) (node (lf 3473791) (lf 1098993765584830546) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9597689991) (lf 117658683621416) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 85767544438812) (lf 16040452239) (lf 16040452239)) (node (lf 5973385289) (lf 1004418176631062564) (lf 5973385289) (lf 5973385289)) (node (lf 16980599005) (lf 801730897383931940) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956875) (lf 963882483530252364) (lf 9731956875) (lf 9731956875)) (node (lf 31339638497305) (lf 1135006070465789992) (lf 31339638497305) (lf 31339638497305)) (node (lf 193522637176920) (lf 6272631650169745866760) (lf 193522637176920) (lf 193522637176920)) (node (lf 3309861) (lf 9002983976757023670310) (lf 3309861) (lf 3309861))) (node (node (lf 31337759301641) (lf 6862999522521609830416) (lf 31337759301641) (lf 31337759301641)) (node (lf 127008023060679) (lf 900818887158333492) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 6272640659568023879692) (lf 7181262891) (lf 7181262891)) (node (lf 3473751) (lf 120953527566392) (lf 3473751) (lf 3473751))) (node (node (lf 270365) (lf 819754091852234776) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 8117315071340380995604) (lf 139104933028083) (lf 139104933028083)) (lf 107212048072720))) (node (node (node (lf 79791760533807327459983364) (lf 927837191689322542) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617462112403) (lf 9150395794262824747036) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 122608834625592) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 8117450188125295378468) (lf 1958111) (lf 1958111))) (node (node (lf 1224996691971768328) (lf 136352529055828) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550758555) (lf 109956800512040) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 7969759126551875895304) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 118758665027626) (lf 3440943) (lf 3440943))) (node (node (lf 6107389979) (lf 7527172381168909221904) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 981883680853753908) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 882782497342423052) (lf 7449960527) (lf 7449960527)) (node (lf 3162467) (lf 972885278900027460) (lf 3162467) (lf 3162467))) (node (node (lf 125355399856260) (lf 981884780365135896) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970954113218) (lf 1135039055815114836) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 882786895388934164) (lf 16712130791) (lf 16712130791)) (lf 107214866432024))))) (node (node (node (node (node (lf 155655) (lf 10939432984) (lf 155655) (lf 155655)) (node (lf 25841275035655) (lf 102260219002904) (lf 25841275035655) (lf 25841275035655)) (node (lf 51133264076883) (lf 1004393985495842824) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 990873288056438804) (lf 16577781975) (lf 16577781975))) (node (node (lf 110510650499207) (lf 963877534318641198) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273685835922) (lf 7527109337371195686940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191374874) (lf 134155384815672) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658034801) (lf 9002902910864219226148) (lf 8658034801) (lf 8658034801))) (node (node (lf 1204243) (lf 1135024766928781398) (lf 1204243) (lf 1204243)) (node (lf 1532085) (lf 927853678659469352) (lf 1532085) (lf 1532085)) (node (lf 1925283) (lf 9002812823478508863496) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 990885383758381098) (lf 3309875) (lf 3309875))) (node (node (lf 12550627475) (lf 8855355968876922372112) (lf 12550627475) (lf 12550627475)) (node (lf 13490495625) (lf 9298122882434240004148) (lf 13490495625) (lf 13490495625)) (node (lf 16175194287) (lf 990868890009927692) (lf 16175194287) (lf 16175194287)) (node (lf 3375473) (lf 115462009143366) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 918823944650850332) (lf 1597587) (lf 1597587)) (node (lf 1333096278779019300) (lf 1135019264605519896) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114393) (lf 7969939277134040809492) (lf 16712114393) (lf 16712114393))) (node (node (lf 13624369291) (lf 981891933230809140) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573477) (lf 8855364982673246896156) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241869909) (lf 884799) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 93469628776486) (lf 3408145) (lf 3408145))) (node (node (lf 46732801155093) (lf 963849490866044944) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 1135026961187029032) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 972875383295377458) (lf 3473723) (lf 3473723))) (node (node (lf 121506572230805) (lf 927827290380009496) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478226456770) (lf 8855401025763917086774) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255348851) (lf 120955675049996) (lf 8255348851) (lf 8255348851)) (node (lf 3219847) (lf 118761349382226) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 107214597963816) (lf 13221568645) (lf 13221568645)) (node (lf 164933992218636) (lf 1117012562409111576) (lf 164933992218636) (lf 164933992218636)) (node (lf 8191327264458147414166) (lf 122605479493652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 9002758795676143108132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 702640716170477700) (lf 918841538850160698) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617260679318) (lf 95663149137960) (lf 100617260679318) (lf 100617260679318)) (node (lf 121510733389981) (lf 6051198663690790535176) (lf 121510733389981) (lf 121510733389981)) (node (lf 3473693) (lf 7969876236634862157862) (lf 3473693) (lf 3473693))) (node (node (lf 3691192343) (lf 900799095143464976) (lf 3691192343) (lf 3691192343)) (node (lf 1026932878649893058) (lf 819754093865517108) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175112393) (lf 6272631652368769122316) (lf 16175112393) (lf 16175112393)) (node (lf 3359055) (lf 111057922768952) (lf 3359055) (lf 3359055))) (node (node (lf 516111) (lf 119852807553048) (lf 516111) (lf 516111)) (node (lf 12249124504285601153036) (lf 1135017065582329928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867093) (lf 90169885884436) (lf 68727597867093) (lf 68727597867093)) (lf 89619861667856))) (node (node (node (lf 13355835527) (lf 131954482479144) (lf 13355835527) (lf 13355835527)) (node (lf 1433745) (lf 6641611578635998052380) (lf 1433745) (lf 1433745)) (node (lf 5973286937) (lf 122606687027238) (lf 5973286937) (lf 5973286937)) (node (lf 1056879) (lf 882795691481956388) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 1135019269370642508) (lf 13892706443) (lf 13892706443)) (node (lf 11511308765289750364184) (lf 1080963973643681832) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843877) (lf 7748371176069194350600) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 891806189405798442) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846089) (lf 8043591143241168617488) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486430125394151096454) (lf 9298059832039456702516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 7969741114352389636108) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 7969903274725300846660) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 98961684070424) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 93468420816916) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135014318145765392)))) (node (node (node (node (lf 1138821) (lf 119859854393368) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 918844280247222296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 1004411577682149384) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 7748515297854340235284) (lf 2039929) (lf 2039929))) (node (node (lf 900799099506311300) (lf 1080971124630487086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 7527172387765978988572) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 122608700719172) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 134151425392676) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 1117024662070427760) (lf 10134659219) (lf 10134659219)) (node (lf 16980074653) (lf 1117004865827602472) (lf 16980074653) (lf 16980074653)) (node (lf 8929278100447367282850) (lf 74774038904840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 891810587452309554) (lf 3359031) (lf 3359031))) (node (node (lf 8043618171440365453450) (lf 1116971880478834704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 9150666023434607001652) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023)) (node (lf 3506545) (lf 134153707094086) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409359877) (lf 85767544659996) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 1117005965339246616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 122604942622732) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8117540251321749930004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957195) (lf 1135014320561684532) (lf 1140957195) (lf 1140957195)) (node (lf 16443154581) (lf 981870486714220572) (lf 16443154581) (lf 16443154581)) (node (lf 51133398294557) (lf 122609640243282) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522833) (lf 97867675353126) (lf 3522833) (lf 3522833))) (node (node (lf 83418980840614172431630340) (lf 1134986279256260624) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1663171) (lf 810743596075876398) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 9002983960264349253640) (lf 2023655) (lf 2023655)) (node (lf 3547567) (lf 909834881834975288) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 1080949679992307736) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 8855337977568157040698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 945832894810177548) (lf 16577896691) (lf 16577896691)) (node (lf 3441021) (lf 134154915053656) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 109964249595944) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1135043453861691416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 1004400584444756004) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619436) (lf 7305676355290286866468) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 918820095555379332) (lf 981891933633462330) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986125593821334) (lf 837768490630152232) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510666272924) (lf 7231790284410349322248) (lf 121510666272924) (lf 121510666272924)) (node (lf 3408159) (lf 115459861659686) (lf 3408159) (lf 3408159))) (node (node (lf 12282159251) (lf 981863889644093456) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 7379535397975390371892) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 7305649320498383061004) (lf 136355549855972) (lf 136355549855972)) (node (lf 3162451) (lf 884792) (lf 3162451) (lf 3162451))) (node (node (lf 1826971) (lf 810743593928343576) (lf 1826971) (lf 1826971)) (node (lf 121509793800333) (lf 9150512914241415659596) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 738671709997269012) (lf 68727329169461) (lf 68727329169461)) (lf 878300893047848976))) (node (node (node (lf 1122313) (lf 810743601377476654) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 6862999529118679597084) (lf 16107552912) (lf 16107552912)) (node (lf 136903762043081) (lf 1004418177033715754) (lf 136903762043081) (lf 136903762043081)) (node (lf 909375) (lf 972867685371543588) (lf 909375) (lf 909375))) (node (node (lf 1187857) (lf 1080977173353726030) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 918836583665713192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 6272640657369000624136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 93465736577066) (lf 3375405) (lf 3375405))) (node (node (lf 84628054252196339615170568) (lf 819734302656217104) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 48933166964805) (lf 9150503893848021368884) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930637) (lf 7305676342096147333132) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 118760409858116) (lf 3375457) (lf 3375457))) (node (node (lf 1400995) (lf 1116991671687872536) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 981902372551442516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 801722101290909716) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 95668450738200)))) (node (node (node (node (lf 1138823) (lf 138551552344088) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 1080973869248479256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734814781461) (lf 1004421473286946824) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 9002893894868871446548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5033271307) (lf 1135014320159031342) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 7600977378459460927516) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855771) (lf 122608834936902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 8117540260117842952228) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 79167521751056) (lf 12013723795) (lf 12013723795)) (node (lf 16980025501) (lf 117653516222504) (lf 16980025501) (lf 16980025501)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 107764085456946) (lf 3522871) (lf 3522871))) (node (node (lf 10477894764999764770828) (lf 9298239956233342550032) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410416455883) (lf 8043618185729653817398) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723052) (lf 108861046964236) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309941) (lf 120959835799626) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483134469) (lf 1080971123422527516) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 131948912214040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748167) (lf 1004400583371014164) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 9003001981259928535060) (lf 16980599019) (lf 16980599019))) (node (node (lf 5167620109) (lf 918841538581725238) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 134155384815724) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 891803990382542886) (lf 3326229) (lf 3326229))) (node (node (lf 99516339626117) (lf 7526974222785304559632) (lf 99516339626117) (lf 99516339626117)) (node (lf 46734412128261) (lf 900815588623450158) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 666609714423037964) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 990899676335603768) (lf 3293509) (lf 3293509))) (node (node (lf 990878240020267148) (lf 98959536488472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336231399437) (lf 9150566947541339553850) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 990868891083964428) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 9002984000946279481426) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617319431) (lf 113262784528424) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 900805692213231644) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 1004413778584485924) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498824900700) (lf 8117333094534983532580) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3154255887) (lf 918844288233209928) (lf 3154255887) (lf 3154255887)) (node (lf 31339772715033) (lf 981883680853491752) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 666607518889443336) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 945847188461338662) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 6641611572038928285712) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 9150422829054728552500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549839560) (lf 8117306059743079727116) (lf 136355549839560) (lf 136355549839560)) (node (lf 3359063) (lf 1098993765584617528) (lf 3359063) (lf 3359063))) (node (node (lf 122056126677134) (lf 1080959575597105176) (lf 122056126677134) (lf 122056126677134)) (node (lf 120960038027404) (lf 1080976068271833164) (lf 120960038027404) (lf 120960038027404)) (node (lf 112434528969722038816768052) (lf 91269397528596) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 900827137522073616))) (node (node (node (lf 40134926016521) (lf 837765199141748782) (lf 40134926016521) (lf 40134926016521)) (node (lf 92487031301390908245950482) (lf 810733700471226396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354006221000) (lf 1004410480989077554) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056415) (lf 107763145932836) (lf 2056415) (lf 2056415))) (node (node (lf 1224988445433233416) (lf 119859854393428) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12550824107) (lf 1116994970222805032) (lf 12550824107) (lf 12550824107)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (node (lf 3522861) (lf 882798992701292586) (lf 3522861) (lf 3522861))) (node (node (lf 3959660571) (lf 7600896307069098344464) (lf 3959660571) (lf 3959660571)) (node (lf 1477229061188665352) (lf 8855364995867386429492) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 7969939303522319876164) (lf 3490145) (lf 3490145))) (node (node (lf 88255274414891845003001860) (lf 927841584031383576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020455122562727954) (lf 1080983764853276756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 7969795161945964691476) (lf 8121147447) (lf 8121147447)) (lf 100066497314840)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 112155823800344) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610181) (lf 1004393985764278284) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710125068344) (lf 118757188632596) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 11476770955) (lf 927848737702264884) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 8855355975473992138780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 1099000918181838922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 9003001990056021557284) (lf 3260681) (lf 3260681))) (node (node (lf 14161436819) (lf 900799095143333904) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 138546787287080) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 115457848393736) (lf 1876165) (lf 1876165)) (node (lf 3326265) (lf 108863597101106) (lf 3326265) (lf 3326265))) (node (node (lf 10478164980977407000588) (lf 810733698323546136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410282221707) (lf 9150503894947532996662) (lf 120410282221707) (lf 120410282221707)) (node (lf 202318730371182) (lf 8117477196528920117260) (lf 202318730371182) (lf 202318730371182)) (node (lf 3424633) (lf 9002983996548232970314) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 107214061027368) (lf 4630814725) (lf 4630814725)) (node (lf 7315169293) (lf 1080981565829988376) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415255) (lf 9932627988) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315707) (lf 7231871364596804927524) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321394720901) (lf 1080963977066709046) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407757334) (lf 810743593928343592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 630578718380752904) (lf 68725718556749) (lf 68725718556749)) (node (lf 3473689) (lf 91266713321510) (lf 3473689) (lf 3473689))) (node (node (lf 98966046916740) (lf 9150287701274697891856) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681115941660810297348) (lf 1080959575597416494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081639) (lf 7969660049559096819724) (lf 16712081639) (lf 16712081639)) (node (lf 3293511) (lf 945864778902454328) (lf 3293511) (lf 3293511))) (node (node (lf 221207) (lf 112155286634520) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 9150503904843137646664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 6272631656766815633428) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 990910672525819992) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10134560903) (lf 117660831105064) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 981870486713860124) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901717) (lf 1004421475165995044) (lf 8120901717) (lf 8120901717)) (node (lf 16980549853) (lf 7231925407792333471780) (lf 16980549853) (lf 16980549853))) (node (node (lf 9731956871) (lf 981896882039767116) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119913) (lf 900819985864507432) (lf 66524279119913) (lf 66524279119913)) (node (lf 193520221224992) (lf 6567779555349635563528) (lf 193520221224992) (lf 193520221224992)) (node (lf 3326245) (lf 9003001991155533185062) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 7379508356586416799760) (lf 31337759285257) (lf 31337759285257)) (node (lf 118210990497927) (lf 7896107282434980642868) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 6567788564747913576460) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 1098999263142838328) (lf 3490135) (lf 3490135))) (node (node (lf 2214797329) (lf 837768490630152216) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 9150548943038434689100) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320629) (lf 747678909252026388) (lf 136905641320629) (lf 136905641320629)) (lf 963877532305375248))) (node (node (node (lf 79791760605864921497911300) (lf 927848737299611694) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6863008549520194945170) (lf 9297969746852769595420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 516152) (lf 51133398278219) (lf 51133398278219)) (node (lf 137455464202462) (lf 882795694166409252) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 9731956877) (lf 138551552344148) (lf 9731956877) (lf 9731956877)) (node (lf 16845856939) (lf 963880277192015912) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 765686710691774472) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 11409391658) (lf 3457327) (lf 3457327))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 10537361555) (lf 10537361555)) (node (lf 14564270279) (lf 1080962874132299828) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 891789696731381772) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 9002983993249698086980) (lf 3195235) (lf 3195235))) (node (node (lf 1026919682161262724) (lf 1080963973643681816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981902380672499858) (lf 1135043453861691476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 891794094777892884) (lf 16712130775) (lf 16712130775)) (lf 109964249595928))))) (node (node (node (node (node (lf 155659) (lf 13086916632) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1080966172666970136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369477) (lf 1004400582565707784) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 81371108671508) (lf 16577781943) (lf 16577781943))) (node (node (lf 110510650499205) (lf 981880387217866798) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 7600896313666168111132) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 1004411581708681284) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056889) (lf 115459727441956) (lf 1056889) (lf 1056889))) (node (node (lf 3422724115) (lf 1080983770423492698) (lf 3422724115) (lf 3422724115)) (node (lf 1532061) (lf 112155823800360) (lf 1532061) (lf 1532061)) (node (lf 1990851) (lf 882780298319167496) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 9003001993354556440618) (lf 3326259) (lf 3326259))) (node (node (lf 14698111123) (lf 9298077826646756917264) (lf 14698111123) (lf 14698111123)) (node (lf 14564270217) (lf 8855419039062914973748) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 76973062160396) (lf 16040943823) (lf 16040943823)) (node (lf 3408241) (lf 118760544075846) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 918841536836894748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779002888) (lf 113255335444504) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 64327672045589) (lf 9395757068) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437720) (lf 8117513229723985657876) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13624500363) (lf 1080971125033140276) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 9150512887853136592924) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869901) (lf 1826924) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 7969759143044550311974) (lf 3440913) (lf 3440913))) (node (node (lf 46732801187861) (lf 981863889643962384) (lf 46732801187861) (lf 46732801187861)) (node (lf 680003) (lf 1117024657037197352) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9002956938666584981512) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 9002983983354093436978) (lf 3506491) (lf 3506491))) (node (node (lf 10537361549) (lf 85767544340504) (lf 10537361549) (lf 10537361549)) (node (lf 8043708269824413548682) (lf 9150666024534118629430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 9396125708) (lf 7852679251) (lf 7852679251)) (node (lf 3375485) (lf 134154512400466) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 102265520603176) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1135026961187029016) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 1099000914557960212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 6567806592340562624548) (lf 2072701) (lf 2072701))) (node (node (lf 918813498284261508) (lf 927848738104918074) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252212596902) (lf 1080959575597105192) (lf 135252212596902) (lf 135252212596902)) (node (lf 139103053766813) (lf 6124985639985762959368) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 882796793678037030) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 918813493921382416) (lf 5838675991) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 7896026217641687826484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 6567779557548658819084) (lf 16711983305) (lf 16711983305)) (node (lf 3408207) (lf 14093533240) (lf 3408207) (lf 3408207))) (node (node (lf 10551816850932691550222) (lf 131948911853592) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 121509793849541) (lf 9298239987019668127816) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 7748371182666264117268) (lf 68727597867061) (lf 68727597867061)) (lf 107212047712272))) (node (node (node (lf 11208417415) (lf 136352529055784) (lf 11208417415) (lf 11208417415)) (node (lf 1974447) (lf 7527055294175667142684) (lf 1974447) (lf 1974447)) (node (lf 8120901657) (lf 1004410480183771174) (lf 8120901657) (lf 8120901657)) (node (lf 1007735) (lf 891802890870915108) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 113262784577614) (lf 13892706439) (lf 13892706439)) (node (lf 94300641405253634983526424) (lf 1116992771199516712) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 942181) (lf 7969732104954111623176) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 11408965674) (lf 3326247) (lf 3326247))) (node (node (lf 84626873552489231146975240) (lf 8855247882485865283600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466154191170060422) (lf 918833285667848244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764498567338) (lf 747674511205515276) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473755) (lf 8117477227315245695044) (lf 3473755) (lf 3473755))) (node (node (lf 417827) (lf 963869282075574296) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 981897974504915022) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513076) (lf 7969759133148945661972) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107212852920344)))) (node (node (node (node (lf 1204357) (lf 131954482479128) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 109956800512024) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 1004413776705437704) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122617) (lf 7969876226739257507860) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 109960357789828) (lf 1116988376039227438) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 900805693018800156) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 1099000917779185732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 8117513238520078680100) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 1135039060579942512) (lf 10403094675) (lf 10403094675)) (node (lf 1482909) (lf 1135019264605519912) (lf 1482909) (lf 1482909)) (node (lf 7852630117) (lf 1098953083654176776) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 11945836594) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 1134986279256752144) (lf 1286173) (lf 1286173)) (node (lf 58829174317131) (lf 9298239976024551850036) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040714415) (lf 7969876222341210996748) (lf 16040714415) (lf 16040714415)) (node (lf 3539313) (lf 9003002008747719229510) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 107212853379100) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 1135020364117164056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48934106587207) (lf 1099000914021089292) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 972858890620960788) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140957189) (lf 837769597188259894) (lf 1140957189) (lf 1140957189)) (node (lf 134702322458773) (lf 1080949679992766492) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718605853) (lf 1099000918718709842) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178773) (lf 7969795171841569341478) (lf 3178773) (lf 3178773))) (node (node (lf 83418980840616371454885892) (lf 702640709391581200) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 9150395804158429397038) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 6051198665889813790732) (lf 1892551) (lf 1892551)) (node (lf 3178821) (lf 13153894456) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 1116978477548142616) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 918836584202731578) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 9002956940865608237068) (lf 16846332147) (lf 16846332147)) (node (lf 3473789) (lf 14764834908) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 112161125400616) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 810733698323644444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401685) (lf 122606552809508) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227619420) (lf 93469494558756) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 900818886352863272) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944732) (lf 81372987424776) (lf 138553297944732) (lf 138553297944732)) (node (lf 3473695) (lf 118758396592166) (lf 3473695) (lf 3473695))) (node (node (lf 14429642899) (lf 1080943082922639376) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 7527109350565335220276) (lf 47834058006599) (lf 47834058006599)) (node (lf 131956832239816) (lf 90169349013516) (lf 131956832239816) (lf 131956832239816)) (node (lf 3277139) (lf 16375513144) (lf 3277139) (lf 3277139))) (node (node (lf 1237135) (lf 918829986595848216) (lf 1237135) (lf 1237135)) (node (lf 120960038027460) (lf 9298086866831360507980) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434676557187077582389332) (lf 9002749779680795328532) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878301992559493136))) (node (node (node (lf 40133852209159) (lf 878300895061114926) (lf 40133852209159) (lf 40133852209159)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 122606955888682) (lf 136354006221000) (lf 136354006221000)) (node (lf 14093889000144529899582) (lf 990882084149461028) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 9346855575561) (lf 1117005970372755534) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909034) (lf 102260219002920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1098971775351849002) (lf 3391789) (lf 3391789))) (node (node (lf 84628054252200188107210760) (lf 8855256889685120040976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 9298077846437966217268) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 93467883945996) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 120959433146436) (lf 3408225) (lf 3408225))) (node (node (lf 1466531) (lf 1135006070465789976) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1080981565829988436) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 7231925398996240449556) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107214061027352)))) (node (node (node (node (lf 1204359) (lf 89620666974236) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1117002666804314136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 122604674187272) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 108861583835156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5033517067) (lf 819754099167117364) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864357) (lf 918820091528314908) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 14966931530) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 972867686713983012) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 810727101253746704) (lf 14161207443) (lf 14161207443)) (node (lf 138550948823196) (lf 119852807913512) (lf 138550948823196) (lf 138550948823196)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 7969876243231931924530) (lf 3211577) (lf 3211577))) (node (node (lf 85837127537679366701088780) (lf 9298275985030361579536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509478091) (lf 7896107283534492270646) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200723052) (lf 891789699281633292) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342709) (lf 13556875338) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630618117) (lf 1116999920441557020) (lf 4630618117) (lf 4630618117)) (node (lf 2885984269) (lf 136347495596056) (lf 2885984269) (lf 2885984269)) (node (lf 135804250415315) (lf 122605479067668) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 1098959680724369428) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321394720907) (lf 927848737836482614) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508519) (lf 9150666010240467468316) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 5460866824533992112136) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 11140530214) (lf 3375385) (lf 3375385))) (node (node (lf 810733704834072708) (lf 7600761199080276983824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115943860034904130) (lf 7896107279136445759534) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 7231790286609372577804) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 107759387836472) (lf 3342661) (lf 3342661))) (node (node (lf 270363) (lf 100059182333976) (lf 270363) (lf 270363)) (node (lf 59929625469003) (lf 9298239979323086733370) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 9003001976861882023948) (lf 16577880243) (lf 16577880243)) (node (lf 3383707) (lf 990907373990936658) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 10939433000) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 918820090991149084) (lf 11745419407) (lf 11745419407)) (node (lf 48934106505241) (lf 11006369828) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245789) (lf 765702103854563364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301739535) (lf 927853686511222860) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 1080962874132037672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 9002677715489687502856) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 9002956955159259398182) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 783705505637187600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393167559) (lf 9297996781644673400884) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 738667311950757900) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 118754504278072) (lf 3408215) (lf 3408215))) (node (node (lf 2214830105) (lf 1116988373152940056) (lf 2214830105) (lf 2214830105)) (node (lf 990904631520952460) (lf 1117004865827668044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 7748380189865518874644) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 918841536031588368))) (node (node (node (lf 40134926082057) (lf 900827139535339566) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031319405306755432466) (lf 8043591149838238384156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354006221000) (lf 1004418177570586674) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023663) (lf 7748515306650433257508) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971784716) (lf 131952334995540) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550824091) (lf 1135009369000722472) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 765686707202113544) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 108863060230186) (lf 3359023) (lf 3359023))) (node (node (lf 6107144219) (lf 8855274904083629555728) (lf 6107144219) (lf 6107144219)) (node (lf 119310502125765) (lf 9298086853637220974644) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 801717703244398604) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 8117513256112264724548) (lf 3514795) (lf 3514795))) (node (node (lf 98967120789636) (lf 100061195714584) (lf 98967120789636) (lf 98967120789636)) (node (lf 133605361377491) (lf 1135026961187029076) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 801722104780570644) (lf 7986667575) (lf 7986667575)) (lf 107214597963800)))) (node (node (node (node (lf 1335435) (lf 878300893853155356) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 963882476215304216) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 1004396184787566604) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130805) (lf 120956211920916) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624254603) (lf 98966985932852) (lf 13624254603) (lf 13624254603)) (node (lf 12148170917) (lf 9150503880653881835548) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 1098968476817391652) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 918813493921251344) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1135024762163740712) (lf 1597507) (lf 1597507)) (node (lf 1876133) (lf 118756383326216) (lf 1876133) (lf 1876133)) (node (lf 3359035) (lf 115460666966066) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875768844) (lf 819740897712504856) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129206375243915) (lf 963870381587464246) (lf 129206375243915) (lf 129206375243915)) (node (lf 202318730371180) (lf 909804097791148044) (lf 202318730371180) (lf 202318730371180)) (node (lf 3449251) (lf 990902975944425546) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 98966985670696) (lf 9463472261) (lf 9463472261)) (node (lf 164929563033612) (lf 1117010363385823256) (lf 164929563033612) (lf 164929563033612)) (node (lf 135804116164807) (lf 14966489108) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 91270471270436) (lf 16846250203) (lf 16846250203))) (node (node (lf 112709673787525) (lf 1080971125167358006) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 819750793317302312) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995575837) (lf 76974940848136) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490073) (lf 1098969576328593446) (lf 3490073) (lf 3490073))) (node (node (lf 810733704834072708) (lf 9297861653864642740240) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115943859833552900) (lf 1116988373153251374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175128777) (lf 8117234002149041668108) (lf 16175128777) (lf 16175128777)) (node (lf 3424585) (lf 972886377069330488) (lf 3424585) (lf 3424585))) (node (node (lf 221199) (lf 113254932480024) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 963880277192114248) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 738671706507608084) (lf 2007157) (lf 2007157)) (node (lf 89619861536784) (lf 1098997064119713880) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 11208302727) (lf 119857706909736) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 1080949679992406044) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385241) (lf 1004423674189283364) (lf 5973385241) (lf 5973385241)) (node (lf 139105000128732) (lf 97867541135396) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745239183) (lf 1080976071694614604) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119897) (lf 918834384642424872) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337443753328672) (lf 738665109437841416) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3162407) (lf 97867943788586) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 7527082309176361648144) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393151111) (lf 8043681235024925491252) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 747674507715854348) (lf 16040943787) (lf 16040943787)) (node (lf 3211609) (lf 134148204101688) (lf 3211609) (lf 3211609))) (node (node (lf 270361) (lf 900818886352863256) (lf 270361) (lf 270361)) (node (lf 1504262753983479822) (lf 9298122895628379537484) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104933028069) (lf 9002758786880050085908) (lf 139104933028069) (lf 139104933028069)) (lf 981891930814890000))) (node (node (node (lf 79791760605869319544422404) (lf 95668451049518) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061901273753084066) (lf 7527091322972686172188) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978123) (lf 1826872) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067577) (lf 9002893903664964468772) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956873) (lf 981902379597906006) (lf 9731956873) (lf 9731956873)) (node (lf 16845856923) (lf 981894675969933352) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 97865662087176) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 134151828045866) (lf 3506479) (lf 3506479))) (node (node (lf 10537361547) (lf 7896107262643771342864) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125705) (lf 1116991671688134708) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194347) (lf 909804095509299212) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 990899677409542212) (lf 3309923) (lf 3309923))) (node (node (lf 1026919682161262724) (lf 1116992771199516696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1089988771729391762) (lf 1004379691844468744) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 9932570644) (lf 16712130743) (lf 16712130743)) (lf 112161125400600))))))
set_option maxRecDepth 524288 in
private def p29651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402a819c1ef20651d3e027874ea1fb1eac3d4864ea1f7010485a8136a1f3146c2f350f7836204ea87ac16b21e71dc435dc79f0d7543c62598b7ea1df14c410c42178a76085a366c6cd038d1ace3b586b302591d763bb875c8e1f1e7c38750ed8baa43ae19e87958e6a1e526efc1072121374e6e98ddea1d3094c05082308dd31bdc37450e7a1321e527bac06b0a760da219ec32106793b0e00984f503f5389627e801b20a9375e6eb8409084210747064dd79bae105c2098e0e9baf38942148f7487ff0cbc1ff4dd39ba6375c2148ec29ba7105c2098dd2a1cb07a42988fe500160862871c17503313dde20b8f768eaf1a1c86c83f10ec61d943db87ab0eda1d5c84390e1837210c286fc68708ba12d486990dd83b6436e3bc81990d931cb436450d982f618c486bc3f1090942ae8558e771b82104473d4349808a0d222c0c5310aa115fe2c0857f0a1943563b8879d8f3e1e72869c1db096a137a868c5310a99433e0208088a19b0944117508f8a4a423a865ce151efa102c7bc50c99c6a3e0420a8fb8a1230c8401d812d21220cf21ffc5bd07fd3b5e26b860506b611226efcddf1dae105476443ff823a0ffa4c6cb1b146e01c44c650c790ce204c03887e2a18b0cb42b2850ca187011c04950c189fa006c10c500f8096403a85fc04300be02221a5c051069542f60898400a177004c00d8088a173010409c90b5802e022262fd0b518bd42de26b8472a16b316c2028c5ca167017c10c50b189aa135c1fd50af8a7214d433e427583ce09d2856c32f02260ffa855d0ab1b8e10346e550ab884a105474750a9865e0ffa34fc76b0d3d429e020808ea14b0cac1be852f06c9428e0f585310429428606a824ea13f159405382329b3f19fc2e3864e8b1b16342c4850c86730c8419c4d9d92f602c45464d91935e02c44954d359b2205940af8d349b23360c0ae8d3c9b17362c6ce8d91076636d26cecd8b1b3a0ec46c94d9d876e362e6cf8d9d077a362a84eccf71bc6057c774509b87720ed47bf41ff83d207fa39ac76b0e6907f6292805103f942663b586b2a12f168433e41f7809207da84ac2e10ba907fe02481fea12719742f450918e6e1ad639586b4a11f01440fd508d89f213ec322508b89e213cc3224fcf8a763f3a844c1270331421e22e84dea10b15e4841c7730f161e242ce50818af20c7406a824ca0ff1ea43d58786a0fb15e42b7859aa0f71a24270507583d20abc83a50798b521084083812d04ea1c0435750778c6619f2380c7a30e0141d602681fca0e703840814eb39d66088c1108e3c9d673acc10f8e64a0e341c428b85131f0541c673e850f1cfd41be8378f710a2a3eca837c50f0a223dca836c11d08050aee18d82ba80f700c419d807b20d71a6c3985069889e115450e506780620cea10bc1eb00d6096410b5065889e115451c50639eda0f046d15061813e0e9a82fc4d71fae009c0be81d48def1edc37b505d89c2065c82dc76f0d871eac36150598d1215dc1f090578b3a3f9e7f387448c6718d4319850c819b15742c840c981920034066505583d6085a829c09f07513f3e0f58fcea0a3413c7b890471ec5413e82783b50766369a827cf9707823662826c56107520e9400f863b0a19412e10f8e8a9a37344469183b31a3541260bb8486a08f0eec1d98d8ca08b15e42ce43e989b203a41f450439a22348c1e08cbea08341047b883bf1b4d41061de83c31b1940fe6d28faf07823dba3bac7770ee940f628f903b809207ea81cc63102f60bc281bc641206b15fc33e50338b7a047414050318a5201641aa502f80fa40b636b869b8f4a1a6a815c101011140a60889027808e06b409b50258c6e197a811c68d0e5d408606281a103a9407e17d81d4a03b164c136501b89ee13c411850198c12055416450179dd2360c11d8f56a02b0054006808ca02700840068348a023145401d8429067d403e1e6834aa01b105c084812ea01718240aa8446a013076c0e384df0d961edc3b650078db21ac63c186b0a00b187c33e5003828e17cc0b7861b0d7f1afc3bb87a0a0030e1c0484fff8c6e12720a0c51f03f104ee0a0800f0275024e04e80c48123024c00580909ffb188c33e4ffb865a159405383a89ff30aac7044ff786520e0c1a44ff5813a09441184ff3826e0436087810d03a90fa62c783e89fe313642c783ec9e8b07bc1538f448dcf13641f446938d261b9a7f7c6e50e7b1dac39e4fed8b26153a7f5c66f0b3a1ed47f3c7b70f091d063d187408e730ca41a5468d8d1a1ce23a7c3291fcd1c76349871c8d1f1a3c3a747038d1e1c0a7f4c32906911b863d286e09fcf14841a541fb83d207ea36fc7a30dbd3f960f4851f03f53f8e0f481fe9fc307a428f81fe9fbf077c0388fdd89c23f6e07d8fd98ee61aa63c586a89faf053c0a980269fab05440a680269fa718dc0c1849c9fa3035407c4fcf80d608620e2c1c5037e18bc17986510d2f1c7c3db87a68d2b15e434480d503c213843b687730d2e1a543b186a90f12121c07b83bb0b3517be05880f08bd317bc27985e89f9b07ac12e822c947f117c22e844f147d3d1608885b305012f76511845517b93cb67e68f4507823cb27e6c3bb076a3cda7e5c423081a3d527e4c06300ce07527e3c047027d3f16190841f067100ae7e18fc5005600bc6974fc59f86331401a8cb69f8700b401980391971) (ReplayFast.packedGroup 6 0x1944843c6690b3502b60568313210d44be114824ca25b43fc895d05b0335421e53d9121210d447e06b83dea10f2b6453d89ed223e25a40388b7f0246421a894c6a901f1449e88d859ca24b05d40cd511f94f6447c890c4b516fd447e88f8a7b015a4484184826516aa2cbc114912503ee02e41168e54a24b0f541ec909f03fa3952891c09f0195447e4f68a7b015a128c88f912196da02d40ed830904d62d545c681750d12066c82d84e0a23f128c0ed84c317122dfc0bb812308be0664361876f09be1a241358b8c8d731b0c35c40ad972243c4056511d823e06d288dd11309c5445e0df82f2a223081404640ad97221a0c4f681df015a119426f87730d521dbc3c98ad900ee44441838b550c5e19442b78b8d222e099c4b48fd1165d435e0bb862d21ad44662bb859ca22f1a0c1358265171a2cbc3d284e122271dd43c6511194f62e448899110a22b1d143515111815a2b644f68a7b17221a0c0eb846509be1dcc3c486a903ae149c4b4826b04ca4442889c4c116fd44465c69045165d443e2be824ea21b14c4859510b8a5e1542375c6eb0f1d442607c91078d5a1672882c0fb21fb1aa436250cb8d1e1cca5b1c62d090916562bb85948c5741fc32840ad82822d8c0568b9113da432c0ef90f10c552d8e0a08b628c571a0c315844d09be2dfc3b785c321f9440e26f91018ca243be3c9876ea1db43fc866cfd901f1428606081b49fbb01347f048ab87b20f4c1ca84ce9153117c5bf40ad828202b2368c77d0ed915ae348876c8a4f01c405880fa8a1f07840598fdc815b2d8c5c88ad913da432c87880ac840b016c02e81d4815b11341838b550c5e22ac45490a112d20774038868309be1db43b787730dee1c7c3c986a90a1e19442b7856b171a099c59780d50452093412480f105e6149c10280ad015e05e4004c0090da1428613590a10d022e32865c9ed172243c40ef8683060e2d5431790a112d22dfc22f8e9509be06cc3b6876f1aa61c7c3c980b30ca22db411d84c505e605ec5c450a18c5e09941358b2f171a08a42b782410ca21bd43d94fdb9fb643fa843c1db0162067c36286c30d521dbc2f790ff01aa2e341338b2ea0cf03dc2cd86ad8d5a1e3a5b1cb63210e419a84dc58307d5421e1c389ed14f604ec5bf812308be372283ec03f018a41e600a8088a0cf2e444f68a7b15b204ec5bf8123198a01c44b4826b171a15bc6e6505d8a2a43b2826c2031c7541061ab8448a07f035c07c503580863f82810c683200712ec26f47298e521de27fac11d0b7a0a0a7e2c00b002e04fa287c64f0a1e19423dec04720411a5625386948f7707ac87747578be61d5a3dcc1e720f11ede0ed905c80f70c8403d47b588b2400a3d5cdd721951ea634390868f4b1a0483e47a3a08240fa2f7c1d90bdd1e7e1dd909a8f1718d481a477783d643323b5c31d21411da619090668e5b0cb4826435583da3fd2126c31d04990bbe1918354857b0c6c15e420b83ca082a104c1e50411081e0f28206841b0794106424f863a093a124c31d04910ae618d82b884970c6417741f5863a092a0f1c1e303e909de0f3827684e7079c139433b86420cea1f9c03b1f890cde1908336867f0c8419f4327864e0fca1a9c32306a51b2e39686ca8e531cb439447158e5a1c5237ac72d0de91bae39686ea8d5b1cb435641c78eee071a363c7770d8d1cae3bb87688d571ddc35546dd8e561b72350c72b0d411c1e395870680131dac00447518ed61d423c4c78b0f111d263c587488dfb1e2c37e46f18f161bc23a9c79f0ea51d663cf87588e7f1e7c39f47938f561ea23b2c7ab0ec91d0e3d587428e431eac390470b8f561c2a377c7ab0ddd1df63db877c8d231edc34847638f6e1d8a3aac7b70ea91d163db87448e3f1edc38f470d8f6e1c323c1c7830f251d863c187608e331e0c38c475f8f4a1d7a38bc7a50e2d1dee3d1877a8d171e8c345474d8f461d32337c7bb0cdd1e063dc866e8eff1ef4337477d8f6a19ba276c77d09d91dee3bd84ec8da71e0427646d18efe13b20e3c6d1038d1b3e36781c68d971b4c0e346918d96071a004c69100111a2e345800887270f641d542ed86320bb2178c31905e10bce18c82f2864b0c941c943f5864e0fd2874c1ed21d10d2619483489fff13547ff50b383d642ca807c329201d0d2e194834aa18b07b486250bd865e42f20fbc1e903ed43fe0f0907aa0c30cb4830506d8b7a41b2808c321202140e618c9038828307a40a05053865a414a818c3232061430628e8ff69fa7131c7e941f983d207e21f6c4d907d908b60f6822c846307b4118422f83da08ba1a3c329068d126626a8498868b0ca41a243ad865a0eb21d3c32d074d0e9619683a487cf13641f343e589b20f921f5c4d907d50fee19783fa843307ac10c421583d6085210dc1eb043508ce0f682329f9b02847e6427d83de09f2140c1ef0501100e197840287fb0cbc1fe421383d6084a1b3c32b06cd112e26b844a8893135c224444789ae111a142c1ef050909fe0f7827e850707bc141423583da08d21b4c32b06d10d96195836486c30cac1b0436386560d8a1d4c32d07510eae19683aa88030cbc200444389ae110a222c4d70889128626a84a0893b135424e449b89aa126a24fc4d5093d3dd61958f74a1630cbc858509f83da427a285c50b218141d6291907483fb07a40fe500b89ae)) (q (ReplayFast.packedGroup 6 0x494616a82d7249f04b487385d49f8f06bc7e3524d813a08b2925c039025a401c0f15249886a42b2923c43506fa14bc1b352458b56042c1935243822604f2920c5d50f061b6291fc4f3001e3f8a1a4c385069148f62d485d4869314741a4523b8b6242f291ccfd9242d484622c9210a46f0c64317877ca46b0fe422545b78b7616da919c5f504e20b4c15c52318c5e1942917cdff1e9e0a6c734516981b245a2916c1bf01f1471e0f080d7238e138a3adc0d70eb61d543a4876d07c2199490b522b805e088c28b8297245301fc816d02d03c5489e02a803100fe41ac19c52258316190c24e51b98d0646e2911c1df00e645c2910c0db01ba009a90fc175243b18bc178521b8d0612a42705219894e0e347ca518783c2461a90bc1e109c548562fb814b0579456e114915aa42712ec0cd5211828e17cc21847238e1e1c8a3c0c7210f01483e4e5856f138d483625d8b1ca417146419e5209a1de195213dcfd5004e09ec16452079a1a057c703520583b605dc255912ba256137a8efc1db23bd3e7e16c8f9ea4070b640a285f5057947be8f78a3708b6285a870c5f323ee1e843ba875d21c2138a900c56f0ca947fe0aa844aa29f077c8a751fd895226c28fdc62d220147e60ef816ea3ef17cc30b4f9f828a47aa7b3cd8b0f3e3d9c1e08f9ea3eb119c5ee411b8236045c0ea4f9b9f3636c41da8f7aa3e715c452551f1a3e212dc25d89a2a3e3289425c89b09787119422f8bc2a3df118c22e8a0ea3db12dc25c84b1156547ae34381df08ce453a8cac0e70b0646528f4c1830736127a8f3c6890ade18b425486508f2b163c07483ea8b9f145419d87950b9d4796027813ca3c71c7c1794b6d8c622db28f0c177095a4222840c6312101477e0ba863109560bcc8d6819a8aab1df48b945538aa613bc2aa51dd81ae07648c651db9fb203da8c1c68903c2460a367c6cf01ed05660f080f90d461aa4348877302b2138a8ecc03f0189441688281948ad711540a3856b09c5475e02a820aa3ab01cc0b751d38ac608ca8e8c1bd05e5473e09081d7033147368d68198a39712ec25b8a9ea393053416251c787be47163a48772a38709c481c51bb8966077c8dd51c1822209f28dfc155089146f62599130a377117c8dcc4df21de193a0e2c229038944063419100a3570cbc196849aa10308a484091ab05e546de35c8194a36b1a040ec856f236702c4833474b8d961d2a8a3d14702cd46c624f81cb0dcd46be317862d176946b63638726a3571c8437c46c982ea18bc364819aa26315bc89851a98b3e193a8d3c047018946960e5849ea347043409e51a180820814013519f840a02228ced0ef09bd0d661ac83e6a2df076c22f812322de434a8cdc0410279466627885010bd5465e29181f894f708c4116856514f5406e7f081f9001a406a8cac35907d5464e3b987892281464628d85eaa31f048c0cb518d81ee1aa43b9915ca3173f648af47658eca1dba8c4c1dd00e203e28c3c0d701ed4616890833ca30715dc06b9066a3030e2c1f4517f8eaa1db4271517d8eea138282fc0bd20bd05f60be817f004d45ee2b8859aa2f316c4856517783aa0afc13146cf8d521b3a8bac20105951d1e3b28746a2e71e142cd517189c645be87981708d2b05ec3188694a2db180433e516b871a45a62be83de8b6f16dc33e51678afa09328b2d0ff22c71dcc3c48598a2c31dd4271515f81aa03da8aec4bb0d0613828adc1750c5e0bca8acc5211fd1455e11482f2a2ab01cc07c512d830644b28a9d11b0b3545460f0807308ca453e27190f302dd3a960588ea4a28f1aec35351218dba1cda88fc07308ca03ec87ecfd909c53a9606a822901ee420437b86a29ae318c41c684869adf3f541654b9189762e225c6c64309412e260ed80b121fe421c3b981bf0d5203da5aac4d3093d2cbe228834f0bee052c2194ad98aee447a53dc18b093d1ece36186cc8d9319442cfc6c90f6502b62cf8313015925a611e8d6e8d8b05ec31882f281e335c411e8f02815b29ec8a389692242076c5c6859f015a2b64184826716aa2cbc058817501aa08a40cd86c10d8a1bdc3548249043e03c25bfc19b21fa03da5b6c17b090d167e5c88b8d15b202b42cf830716aa18bc135826712d22cbc0f08229229a2db45bf8b891dce088c10e8cf91d4a44ce298913296ff128c5bf513380be41525c4c22d213e02ec1ea4b7f8c5e1a0c2628b8916fe05ec17987270e3e1dd439587a709be1214204864e8b3f2e348a3896914f62e4425d8267165e03540f0868315b244cc2f786a90ee6167c26f514d8d0612dc2b99101a20213828a5c6370c1219f28a4c53120a9451e1358b8ca28b060c24f51438aee0f7a8a0c56f0b3144ee0e58102a1e305dc257862d090d2e368788313171944b61ca849e971b2e3453d508783b644b25c6c0ad171a43c41848b552242076c344817509c21dbc3ba86c3033608f411b87270f1a421c17950f1971a2e4489d830716aa15bc88b8b2f04ca25a48789130a27f0e541f451318d0244c487f51178c5e1e942bc82290f0a1bdc38f9117049907163178651038a1e9c89ec6f7049944ee5c68b910d0229ec25d81db09c215bc8985139872a44de0c58643093d27b6091819891530d5c1f586770891167e45489ec8b33167c3328598a26b076c27051318ede1dcc3c98789226144ce03889eca263) (ReplayFast.packedGroup 6 0x4df696d84e2a6f300c49bc537b8702018495b537980fa4dde8358768a6eb4354271425f84be16429b9c09d018d1a2e345812ea6e32c2c2b98b28a6df041c992536d802a08c267ed2c119f91e4614c8790a2e3077c8b850e188a643822b5c1df0ad5447e0ee911e8a4f0764293435d8c020d7286cc4a521b14a261109288a3fb19fc8fe51fb895247ea911c4652445499e14a9266a4031a04900521383b6484a8ddc68323751d5e22987568f730a4c3dc5365883a4d92405c1db10154cee0f0933aa65f12ac997531b820247628bfc45322fd498e01c931aa2d70c749314bc388ce2f0a86bc0d922d535c60bd8d70895b12b486b53678a324d9a91ac601246947a626291e8a2bb076c8ae512d898a44b29b5c0431fc94da6070909a9fa713547e95367807a0cea71ece451b7610a471e512380960f248914a47882e291a9b2c51506e60cf29b1c48907550d7628485071fae009c1ae8448a6c30e6407283e6a14f01841bf90a6a37f18248df535f8a5614b433e46d3843a0a2436952a98a624aa21a3c51d068d47f622e91fc857717d415d535d852a0a6467543f78c760fda9adc06906c54d660e481b487ef060c1fb84c509394d5e2ae83aca6ab01940ea5353a6a6116c2328922a6a7247422f897ca6a34d445e2845f14314d4622d846514714d3e09e81b4a69b03740ea534b997e4d26691823d19c54a86950828f05363c82950d2a11c454d1e567934588b62b4a9a1c5b705054d0626c80e103a9202e25584de90132024405850ca64f114c993490388aa240a558c9af024a2ac299fc45f096a38b299ec5870a194cee06a91db21fd4ce62b786810b350f8606b857707c14cde052848f07554cd604e8232a667030483953318aee4b1a997c1772651436622790d90eca1372996c1db03314cae0f0921aa653076c0cd53278d0e47da1a5c5250695291e01c829b148d327664e92d318e14c962d48274a2ff1a1c0ef917f24214c8e14d829318994c862179244a63f041c1479090a18706b4861531d8a460aac0fc531b852a078a98cc68724090fd617a8316812b11f41fa8094a62f135c26a90b107fa13cc98ac00f1fd14c36291930ca627109c20d8cb2a3eb00b48fa52e989ae13649744c6789ae136463353119386113c4e0530f835a469a986c04303f54a06084840b2501175620b85d4a61700fc080808ca61306b409d52e3808a4b8a983c45516f14c1601c812c980b135c26c8c0d1eea301260ec4d709b230728c2c03d23094c0e04e8230a55f10341d892aea4530154914530188a6119c4f352ff80be40ae01f902aa5fb135426c809f07594bee0258fe8984b135426c83c920c1307e60f92d318493f6e0f08fda9937326c23e8caca5f301340fd52f7803a003409c52f58b4e1752979c287027531be11e823718dd4bc602090b502794bbe0d884d525994bb61548fe0a5d717d43be52e998923dd462952e789ae11c23a5c74b07bd4b9606b81e121fb43f407c4c6798ce3dd464352e380be023a961c4d709aa4b0a970c1110505444e889859aa5bf16cc08882a7050540361e5906086a701642948352948f169c523900ca5bb077c34384df25b7435430d47b585c21ed296cc4f104654b5e26a83cd0366133294fd29f0e6d4b5626a8ab309562fda969c4d509b24b46053856507594b3e2d98282a59b197426752cb802a03121d3c4d509b20e9c1d2800d09e21ce20ffc52303fd439e26a92caa0db135c26a906c948f439c2eb49ab935612ac25d8a46a59728cc25589a6a59316cc2f6516781b2459a3afc1db21061382398c75f0e614b1e344908321fd1e06318878123854b1626b84d50b46169c61492c38226100a95fc4d709aa4afa960c5b121614afe08983fca57b1834239506d865e41b2611c29b03c530766118f7518394aee3418654a5732acc941c4a9155947f625985c50f52435430b49aba3fa26aa67ec11b21511d4684c8751025a116419343b980b2082204ac09507724a0a664c23719f913ae275829105263312275ccc9053633721fac4eb07e94ade2978364a56b19cc24c52b38ea21c12958c63709314abe23e8bd2a55b181428652ab97ae119c50e52a984a24152953c00d04614a96265818309a54a8e0c184a0a5430a446f8529f8d6a04b294ec3c1067547fe30491fea537146c2f646d3856a0b9a13bc2770e0e1b4a94cc489074d4a5e0898138a52b13c428085e4a527146c2f246938d261cda948c4e904e91a2e34586aea51f1b7c104528d801e0074063528b802a031a944c05502ba01e2943c4f309f61542942c4130ba94a0e23e8324a5030584096527f8b6242a293ec109025949ee0f19121067549e60d680caa4ef18942a55275a0d60cf2939c031067a41ac03e5271885a42a2350c6a100fd49861179261045949be35f816aa4db16a4935c7830ba9377e2148ddea4d3015c03f5267807205741119228a4cb14042f35185a30a078a8fac05702ba01fa8b0c565014e08d25eecbdd23ea287a5eec42d08a62f7239dd1610e251a3e347873aa4c703640e3526189f2005410d525f82ca01fa92ec43524b701841b352598706154a807c521201d495e36c87830ba149561c183458a3a0d12929c11d0b7a0a121a3c385008a0d1a860c04f21814946117822d09e200340fd5095809a3f923c8c5a9020e494413a87050e0242643c890950259))) (q (q (ReplayFast.packedGroup 6 0x78aa4fc51120e1527667b823919bd526e77182391cc9526602b80551d952ef65dd8a0d08c22ef28f7c689210547160ed91eea2d347148b4549784523bb2a4ac4ab17a5523e344948ea9271c9437e9166a9232a5c22f89a2a91f15c48a94e278452459a708ce2708263842a46c17709564cb2a08d41108e52e560bb81751729522e8b19202a823504426650dba1b6137aa44c2bd0e2207d299fc123267d463e0eb918ea90f1e242cb4bf197e2115451b54858bc2189aa37c39507cd4f4e05c80bf1fa94dd60e78102a3c30cac1948388830b19cc0c2946f0605167e2cf865096ab061c5aa45338a664f4a8d6d039235a47827b4c4b709c13d9e343845326ea4c9a15dc2bb037a0bc26c5c5c508ba12cc8dc479f9b163d9c3cf83c3077e3da2a41cff523fd520602c820a93db13044f650038cfe119c801547f85be119ca184ed79dae1432a3ec35708951efe3e087bf1fa91c4637e8710a8f71e4c3255479a8de009a9bec6870be6114c9be5477823a1002a3ad391052e51ce7b98f8d06de3492a38c03f01154e2e0eb81212715518e68f94631e9150463398677282147be0ba93288cf719ec33b82cd03aa51bc8f7447582aa11d28cec4bb233951be33d81151e5950be195942ea8db37341498e62a8d716cc140542f865a50bca34c0e107cd519e1488df6a8cb347c7b6836f1f0d518e0ae8e1ca8c313bca304fa9824e28da30ed4190c393e4e7c98f6d1f4a4abc7d4546189e216425dac17702ea2ed2a2fc51126f150be27e942ea8bb15741d4545b813602640ea54598096031280fc67b2886504c80f427d82320bdc13e545780ca0d92a2ac55f0461514e25c8b06a8a3028c0ea544f9f7e0a5c74b544d88a628c2065c00b002a032a937c2d924dd512e33f8467096e137a9e1c12309821a0c22f93c2a37718bc8dd544988be12d49fd54478e460bb29c2d3851015511625b84a916d1367e2e386871b3d4fce25581772011484e25d93f32425510e2af822ea88301740ab526f8cfe49baa1fc56f0ae22dba937c1d708c2048c2e2926ea87b048c569543b8cc606f486fc12321bd50e6295854ea86f13ec2808590a4df05142fa926ea86b05d48b5543385920b1c0a89054a8631a0c09084bb278550be2818590a85b05d4844542b86ae110aa14c1eb03de0b1aa13d0d50c314f0e0eb84df0ee21dbc35d86c3278605aa6cfcd9f09bd5096295854ca39b487c0ba91cca67b162c99e542382ba3712879d0f302d1508600980210195507e7ab8f330782360aa0ec4cf07ad506e0238138a8330cbc1958442a82f07bc19785bd0a191e6e1498e608cc7117c0ef812321ea434a30ecfd70891186630e86630c311c2e34194168e1303ac0ea429d84e217d414e870b0e1206f4a0c470b853a1c24385871f0f360bc43308614a8331c3415d5417896e136aa0ac5cb0b8e2c726cfc7710ede1e743c986170cce367a994d32909b9477e11491dea69f11249a78442a827028411850d797c6172c5b747479ae21d1c86b541189420724225540f824a296aa06c1750d864cb2a05c5c50b8e27922cfc59f033150262e680aca80f456c0ba86cd8e421b32a02c62f049546768ce9230a8070fc47d35401824605c28a2c4c722891ae63b6871f22b5059e35c8166a4df49bc30b53ff85ea08ba32ac6870ae6171c25b8654a7fb1a1c27153fba1ea13729fcc15505994aee8ce92baa7ef052c2185209897648248ae53f5a7ee4fd453c53f78242048c5be53f5824a2aba3c0c31b0f01437686e84e0a7e7416c26f53a78d0e2c9a950d2a11d1a37141498e5ea653416c99444eb89d64e9a9f8c30527df0a1415853ed86120c441415395a72a0ee2558c12115614fae34184b309bd4fa60ef93d4a69f053c200417f803a05fc9a753e7828a453a9f2c0b509724f8e0ed9124a7c3127c24c818721511cee343873aa36f04848db53df8be610ca39dc1df0e754f7634484e2a78f05140b552038d12136a8dbc1d7236e05aa816d3c70d6d1cee90184670e7501e68168078a7b711545f7433f807a0cfa9e5d3cb1a454f660868156a7af17d416c861aa7ab1a248a953d386ae1642796c11903a935fe7968d871af60ecc6bf46bf82de1afc30b53d182aa0b2a9e7c03d03c54f362329216a7973dc41b78f8a877314a41dc53c99e5e34241b78f3a9def3bc477b836f19f14f1e38682bc9a0b04648f744eb83e213ac66b828f1a094f169d0849e833f0e1c047419d85ea0ac20b8c19d036e067a0b6c171037205b29e1c1bd03314f060338218a77f0a4c6de539781364e5a9ded335060e024a9ddcff505994ee64e3845f16314ede5ea856f17b14dfe343937ea2ff0fc48bf53b58986197a9d9ce891cea0dcc67146f58dea1e3a9d2d3a51492117c5fc53b183160c0a9d7c06b20a94eb68358082a75715bc2b88b0ea75301549bc53a789d633aa9c8cce3272239d25d2c147028a2e929d2c46708ba28d29d1c1b301894e860c58183062d10ee034843b06cd47be17b828297872f0c8f7539f8c5a46ea9cec571016a35029cdc00d002a023a9ccc68703be119c27152cb80164b2a9cbc1a701894e0e0239382a72b1b9439e9030a727026c0d380caa7230dbc740538f85f608ca9c6d0f509c54e2e0b581bd03294e260888280a70f06cc06453858c621b429c1c1ad026e4e0600e80c48807046c201537f88c6) (ReplayFast.packedGroup 6 0x3da388c68922f91c3e11680a128a11be6114862f04921bec37c870f0e42474415e42b98e220ae2919ce4b08ce11348ae8a3906120c4450289e502ea099ca2389d1138248cc4fb514785b601c40ee8121228e149aaa5c46509c555262bc95478d12420ca714ea583b23a92848c0972121551658785c51619550627c8501050650caa78d5411b515026a0480ad05c22b42a04c2db05be2c3286bd4f12812435aaa1c5bd23fd200627d84f30a991ffe40087ff004d48461f8921084eb042c13a55419ee60f047d953d9a7b2075278dc1f10a763c6c1478e149ea33ccc7a884151c0554fe2b8857317f554f627c84f10a9954ee27e84f50a9954e627f84f70a99535e0f694d6aa6f402c7e75447a37e48d49d74f2d829a3cb477ac5ff059139f628e852f06f21542375c6eb1dea39f411b8d92a46709c41018229288e48ca292ca9709762f62237c62508dd01460288524aa1f135c26c83792a314aee00a950e9e470ab409d4df38d064aea3ccc7991bf2104c6f94799885210547914615938e297c0908ad685770b4c13885f50c5e19fc2e382bb0f32185215dc70d0e3e0aeaa9ac5fd088544ae0ed912a83130a8c80c41878312061aa93d52707d554cea8f850d0742127aa98c62508f146a626091a913d954be0d28138aa5b451409d4187830e009aa95c4450886073c33b83eaaa530f941f386772a4f073c225552583961282a91c637094154862c19438a34b0f941f3867323492e360c58b8caa3f18ec31f850caa3b03841f5551b809e3fa2a8cc52f06c1496e297925aaa2f00440118138aa2b094491a525d848e4e521bfc37f24b94ab630092acaa27005c09c437b808a0deca67545787c6515aa88c1b1054204eaa87c00d011154360d791a6aa17026404f86e69daf010c047455786520d0476b42758b5609d2192c557064954262bb9507896a1d7a8b0d44322c21b9aa82c5db0bbe4cf2a81c5ff0cf954060f9856f1ce11ed60ee80710f690d9603583649f93150c29e850c9cbb3f2410d453b9cba0a6c1488dee86cb14ec1b254ff80ee01d448b54fd8c0a11228e9c2fd23a539766e082931cb953ee27c84f10aa153e62db827ea9ef01d427554f5a9ea23f448885cb115953d6a0488fb0b8e2282a04c5c5281116d62dc85b50cf953ce300867d0b72112a73bc40f1ced3a3e2098e8ea9e32f645b385c717ad1a5e34b82f295f31a5c327497b941a25ec0388af88b5b16bc2d6867ca9df0764058819aa56716a4085932525660c9a8d9c1d92365443e06c910e9907320c0ea476b8afa080c3b545fb8bf617e428654ed869a1e52a75c577221153a62fe83572082073c1f553df828e11649ef54e781d2163ca6a83e8a9cb446c82251d583ba4752319c5410c65538e34492168c67151c31954e186ae1e52a6fc685242e1dc43b9879d0f12184c335859ca9bb34bc1498d46a77f4efc723408384060af2040c5fd089100060418001010107fe15581fea9b7012ca6cc51d1fd15056a0a94d88a4b14947f454d9815a2c6c2e68b2aa9af07ac13154d5a13e098a803c6850b3904a601c81e3200e04a2a69c32d06520f3aa68c5b107f5533e030808c874b15841d254cd8a7e151431951278d0a449a9ddc155237e402c91a93ba8263150c29e863282570e1497140038262000c09553d18a5e0e042a7475f8d121d7a523c517148d4a2601692888eaf12943ab425f8abe097a9b2c03126c9451631b9144a75f18249e852358a764eba8f4c14f246909de31f91e883cf079c13b475182121d428f7d1ef27b9531e7a68d8107823cbaa26c23b1dcd43ce11e8e4897e31a1c26f4a3f83be43ca481ca3f1c962fc2408d44d12062042a26c46708a62022725c467289935ae4b494c71b4e08dc74546eb8dd608f411d8e4a8dd735ac11c8d4a844f1bac11354cb8a561642a64c7ab1bae107c2038e2aa4f7146401e927aa9675324a598dcea993104c2148dc69b6300ec01e8dc4841b01641064cc98a2a00ec21490eb0bb132ee6648cba81e303c46d84eed9dda361aa63c9691df92bc60bb817515e1531629a8214a7b74f6c51a844f14794f6e22f93daa2271a2488984e0a98728fca60c9c108ce2c6a12fc53504bd5126295904b8a3e153a776ce49047635224b4ceed047225a2776cd4f0476393a729c51f2849361e7388d87046e3bb266dc1db0246512265cccdb197103c60788e530476354a781ced12096348a66dc23b047a336a6d8cf031b6208dc74b54bf84065222a5ec0b514b552ee211905ca973057415a89b69d7f088c10f8ebea96f08847224dcb9d1e372c20b8e9ca96b1fa422a885aa12337ec70484131c01349e08484152121344e29a905499af14d412c9054812f025c21484151ea9025e79c84171e61002602c81e5012e0022668cebd04723a8a666cd13199a33442098cd69a27344c21484151a4d344e68b84171a2552ce20a8e92a94f087ca5354b19cee370420b8e7ea94b087ca5254af89724ca60ed9328a95b342c736821f1d7552aea5594a9a95a52a467154ad8442088c71f54ab9d6e39a410f8d08a95308746784cc988c611944e44cbb9602117457d4cb9997608e465c4cc39986332467454a780aa40ba078c23901e1529602a8513205d528e6e4815d1cd940be017902f03c54eb63b48031275951e60f79478a8ef00ec214905c8b7b16f4a3b54a18a26)) (q (ReplayFast.packedGroup 6 0x166a3adc58f2ae50d3e1a78b2f08a21d6aab9c32b065a03a41f6557186560cb42c183ecaadf18948c851ab830646aaab6c329065a0f44194832d0f3e2362ab5c58307c9558e195832d01aa035cab1556788ce1154ab388fb0bfa23caab4c32b065e05140a39564aacf113422a941911e53fc60748ff0aacb22e48ff88f2aac7239c7f888809fff4b3c7fa81191ffd55862ff82c9058e07440a88cd70cf9557e2ff82c70a6250ca81cc17503b61a1c229880b0ee21db43b7879d0e3e1b0c81c819905160a4c8fb4abb95760b844d8555d9cfe3ce414a8e14aab7003c00681ab0319556633e84932295555e231846713bd55560ba84b9016a44aaaa9cf6d1f5a10a470e50dd83b612ac86e55519c4610547d34aad894e12e42588aacaa9f12ec0ed9100aa9b158c17e82349e3712dc2588b1c8a7714ec78d553788ce051416c91f8a9ef12cc5874709a8b61c226f9c5cd08be37caa72c5b10bd953067188dc9052237d2a41c45d15a537ce2598df2a8a31174a605415a7ea26b409389eaa8172c644e3933f14bd4ff69f089c6a7f31224267526589e2499208ec11d2015111e1d98f428747053c22340e581ca0e8a9f1c5db0bbe14329f0cb2705be2b5a9ddcf3108123ce271bd3bb1c5e107471b53bb883e10a47df50eb836204fa2ebd0eb0bad111e2fe8446a6fb2d5426843f981c2036c1d4435b86560d6c0a7844707f214323a8c40b0ea10e8e1d186e6a30b14648c253239fea406239fc1db095613821bad3dd0ee21cfc1ba525f8d121194a72524f83c24ff2220c4410c9548ce30493f89e373c6c73f51d1891216f2391cf5f0e4636228d8c16524d145ce02a9172a30354dc7ba51738442497a8b6c5430bf5458605385650461452e2da8400874b12341d2501d8b62392e244840094670a1ca0a4a31a9064062513c0c51fc635aa502c22d01ca4582176c1750eda1dbc38f86c327c608ec17649f789e214042f648a989ae45b23b3d1e30d811d262db8284897f12fca1643df871a18c40bd8d7104921d9c0dd874907bd20160ba82ec8df3169c084924e8deb095c82a448785ee0a1207dc0e111520d5c9ba8389079251a207ac0f5037603ea14ec31b028a1b2a124c4e10eca121a0fac1f51246270412489a701621bd451a829d146e07642a48a0f012201d407d86a90ee6457451c831113ca05040f98ce28deb07d480e81f5124609244d386f5172228e237ac1f5124609244d380b103b21bd450e8571097241ec8c1876f144e1d0c1e2d18107891bd614e8a370492269c40288070dea128c2558a3309aa18dc32f85df0bb6163433e85fd0bf60e6c9f046f583ea248c1248b89134d0a760fa89230492269c37a8a3517121bd451a89c103ea248c12489a7172228e430684a3095628cc31b865f0b7e0c2418894df140a27942268e4b17860b740f9829d13ee46fc1a68357144e035c82c46f583ea248c12489a70162076437a87730d52457c13389d08deb1a1c91984e284830e54261858323610896110861a83eb07d4112826513a208a41828a04844b09941128a3903ea274411491d0844b09041124245816a15cc122424184ca27442bc82490ade1a0437c813b04821106a4387ae848315bc4e089e503e648040a08dcd053254020fac1f514721be413289d104d6270451a86810af215bc0e28a05060a27940f9824083eb09940fa42b998624c8c63141f583ea270412482b9062217fc09d89e503e60c2422086fd02821bd237ec22d045e0074aa046f5989636f472495030532196472c44418492269c1848a0502ea27044f281f3027617fc4e88805100e510c2958141286636f4724826f05320bb472c87252a0a1bf48b38a26857308940fa82b9062228dc2ba867708811ba61ab9468888309244d381db0d0a27044f282dd0b3a4df43c68a310eea4f74184844d27750ae64e88249134e09ac51a85790572135451984ab0ebd0ae651b826b146a07d44e089d10af209244d3831113ca0b740ed875f26fa12ac518914b1465090612086f50b2d07d60fa822584d628d20fac441147227dc18889e513820b3c0f9940b057219ac8b9820303ea1ba4112540b8622279413891d18612281215cc441147227044fb831113ca0b3c15c917384ca274215cc57904060ae40fa46f9849212ec4d3444184d628d42b7868113ee270413289d1040615e40fa86f722e5092e317820304521be4125866b0e4a1bf40fa4249a3a228dc1878313088228d41358267060e05044e88a050452248c06a89e5138207cc124822d045e003400a801d09e214042a48089027a17b414194f7141d092651c8a050c5e27444e089e51c920b3c4fb85ff049209bc14694331cb244b627784fb0bd90926625824b1c8e1c9437e8249049a08042ba82cb029a4d0a220c31314720c1c5028441222e2742220c3131472474451b8307140a18bc18c8265124615bc34081e1226212dc25484a3143a28cc0c1940b015606d42208a270aee16549ea87850f0e11343be87930be219342df86268883060c26a858f01d244b41ca81d5021a18ec24d83ed088242a2a05d183227e289a8e8c30f23a11e3e05591828e2b1c543c751d1862628e44f2940b0c1a17a44e081f305ba39cc7f081f703f20c1c0068d8909e208cc7af872384763bba37cc62f04521be40df81c105e61c8c15e513d837644f43c2472183c2) (ReplayFast.packedGroup 6 0x65ea698909090a132441b81db11f61294a0c84dd02ee076c47d84a50ede1b0cad28329065a065c409c0ab07a51216484850709ea179448884cf04d612122e1c329065e3dac2148fa6890b0cbc31688fb094a50643f1932b0ee21db435d87632b5212140de88132b0e3e9c47d85c30b9a11e4194832f06d6386ca3b8f6a90271f8c0f09419023e204c8638168ab530ca419695a92b5706bc1e955a991f60ca4ad48417082a3dcaad4c8fb0652569e71184131c15569609188129eff104c6d4456d8a0e13d42f288e3121a23ec194832f122212f42b68fb71efe104c7e05039895640e2414c0d701aa20a43ad881cab4715e42bb87ef0eb6200aacfc32b065e17ccacf4deb9b7a37841488dea90cf568c43382df0fd5202628384f50a0613f4195832f0be617d440491ff0fed167e2b7859eab47568440982dd0fe5568616d82e10159512e0ef944aa19b078486648cf865a0cbc46751a9875e0ca419691a8916f0cac19788b723fe23a23e7c32b065e1f3aac1c32b065e051c0a29582a64f1a1ca0c832b065e185c993959f8bea560a439c32b065e21cc8ff8884a8f70cac19785f30bea20c29ddd47b0edd1c46388878c9eab4eec20e84071ea956662ba83e48e631cc419c5567819e558aa0cd5672831563606b80d52b195066acc959f089a506422f845d1025567e4038467089a506447d559991e6141c27a850309fa5662acec54904d9566e3ad8880aacf113cab38806ab33117c40455978af223b2acac5ff0c4d4f3e7398eef046e3622942c31d056e21ba875c1cd0cf942ee15690ea9f3b08f46c14f9b8042140c1188ec323c203c408090ba8e0f14649e742758a2a16a413a87070f2e4a127bec5ff058d3d9615b88809b370ca41968f9d1ef90eee7cd8d9b1eca0eec6c74f119e220a447ac4d9b8766366aac9c6832425366e1e08d9aa3c30ca419594651a3e3b0c8f08f49109a56461118e88a1d7009400990ea9f3b36cc1da8f9cab1f15e42bb958d90f21d6c46b558b8af215dc477875b11214dde9bb807eab1319c431354818a525202ac3c329065e375c7be8fb59c6210547da558586de3652ac1c8c323fe24123a3c4a70e8d55ee261889aaa470cac1969468a9d70cb41979522a9931134a6451db83c21d968ed84e0895b12ec0ed8683089e12b43b284dea353508482847dd86560cb4ab546c983ae22b4a7a91a911410ade13282b68c8b0ca419680c109920f5a220c68529d50ade36482b70c8a11043ee831104ce55ecabfc30f106955ee3ad957b061e20a2abdd57b2afe0c3c40c55818ade4f52abfc1dd00e253aaabdc681061e20e2a75c0d729d51f7615b86c9088255ec36482b70c8a128c3ad830f105220e413388350aee4ce43c6877521fd11063ee957f2b0213d413380131fc6128c3ad8507004a06c41838283100620543fd87f30fd6203c0f9856f0c5e1a042bb946d0881560627a8013103e099c7f18819106a20e40f9856f1d1555fe3ee957b8fce009400d80210652004c19684c9018e41443ff4a2786261f9a3eec6450fba42ec27a80131fc60094189881f026e206403882db1996337c14d865d1a1d1f76abd84f500263f8c32290bb0fba21ac0f9807105b6337a3eed57b0c8a128c3ad90bb144e01c442a881904ce0c1c43288490d0215dc3ee87d2944f13d40098fe30042140cabf881904ce06cc1838a2710c955fe27a80131fc60b6c0f98cdeaaf713d40098fe30c8a0084281881f115a42ec420807104ce06cc18388a7144f08cc2b78cc28d930adc51386c8aadb051c22a914e8d93099c36448cf901a2e343fd46c98c8a02c40c78021002603140ec84a30eb60cb419786c911da035c07b86a50d8653bc8928177119e2e3448346c98c8a02c40ec84a30eb655b436488f111a6035c0ba8b7e8d9302c40ec86810ade1b24abd88c6aadb0cbc1968b8d031e0ca419683d309a1289e0c78021002613d42818309062208cc513508391b60a748ff88b48fbb41fc99c46458c8a099c3f047d38ade48c23e7c7cf23fe1f72322c4a30c8a1f0c3ad87d90aee1d7a3dfd3990f81191613384a30c8a1f3c3e3830f0f9a0b3c27a80131fc61d6c3ec832d0fc215dc34487bf09920c348a287d70fa60f7c3ef47bf8fca54043f046458a0e009427a802100261f1c32287e3061e17fc3e68fe304ce0c4c18387e10fca0a0ca8082c905b61efa322c645061e1f32322c32b065e47fc3ee85f308a61a1c3e382dd25b6136a15bc2b704ce1d6c3ec87e10f821a242bb81df0b3a1e343ba907b0c8a1f6a413d08309b51e0627a84fd0a9d191625a84a50f8646ac3ef42b7856e209a285c6870d12243215bd1ab0eb6141c01284f50a060ca41978ec304ce0c4c183830f0c8a17b4141953b2ac2142cab6957f215642446e9821d10aa2194420886b10c2211442485770d020adc3c0557f804a004c09e556d9d86216445088f9117223f41679500a5630ecc7ca48278042004c0628826913b226444e87f301ae0a72418c82123fe20c28dac0b123b9226e196832f256121462bb93d4904f1d6c194832d065e0f5c3cf885111ae209c06b826711c215dc76180b1236a2394188889b03e635546a88d4b081a55b2abec89b103e229405680b3263155ee06b8577236955e625d84b3105d55de23694198bfa5062893c463224d55d63c6859caae713148d54b2f8ada)))) (q (q (q (ReplayFast.packedGroup 6 0x50643ab87df8f7e1b4447387c30efe1f5e2be8f648f871dd426d46d1a8321d6ca9187dd11021f6c47c94e30af21b423abc6c9032e1714195832f23fe0acc33f862f0eae23fc0bd864f0f4e0adc38f915710e51d5e36481970eae17cc2e2867f0c5e362c32781e10f4e1f7c15b92372a4622242be88ea8d930f7c25f88390f86065cacf88fd06320cac19686870fae242c25287cb0eda1df42ba86c907ca23c23ebc1970d0e0f7c25f88390f86567c18c941923561f5c25188f109b61db43be86c98afa1b223ebc3df097e20e4196832f254619cc19583e48f971ea40ef88148f870cb419786290c624a8c48544bf897e0f7c0cb88fd02ea437c40a46c9856e225225fc18f2af212fc40384bf1eca55a40eb817522b61c9c363916b29de15ae47395230fb512fe0cb867f0c5e063c28384f507be179401280130b8a193c3d3871f243e09bc09c84bf032e17141ef867f0c5e193c3d886c70f5a1e740ba94190ad6473c43388090c2d15ae36487f2897f3b0c15843df87be55ec44d84a3097e15ac1359523065e3f4ca108329065a099482888d710f223842be875e8ad70f7c44d84a329d60cbc7e98319032e20bc40c86872832136c3b887790f3a1a1ca3d817328321f9c0ef829d05c2070430b938d0b7e105c2e144bf87be226c25194eb02e60cbc7e98319032e506425f87c30d0e078426f877910521f9c14ec32b065e15ac14e8830897f00841ef957b002653ac0b98319032e5064012801b0f9612fc3eb868703b6434cac687790ffe1f66195832f0ad6420a25fc311004a0cbc1ef8fd3002604e43e5889b29d6072c0b9957b032e506428384f506560cb42f59587282211cc1f691ff0d0e076c869876f0ef21b0c25f889d0f991f2e1ef889b094653ac0e581730632065ca0c87db2ac61a1c8049569100d1efe0cb832b065e1f8a285cd8d1efe36821efc19707be142c343941906520cb428788dd0fba23ac3df87df07a619141e780ab1066128c0ba912a8f7f506490b876d0dee0adc71388888a1f506413587df0f7e0adc444450b87be09ac0cb83df0a161a1c2b682b70a1e065ca0c8507004a13d41948013065e0c4c18884cd0bd604fc86485cb2afa1f323dfc1e1249e02cc8c5450f80420bac281823500262364440822904d61f6c06388591d86389428780b31a8a087c6ad456d894a129c46c450b87be0cb419483cf09920f4c010801304d603121efc19706560cb4197850b07be15b447c89070eae24043df82b7111a15f4a9488ec8f7f0cac1978757120247fc45f85f50c62129418c9419270a1df441a876d0f52078432287e08adb0f7c28594190ada23d43df88eb0eb6548c44847bf8f7e1bdc2bb82b71112036489747bfa8321db486994e3106619143ef469587e24fda2b6c50b0d2a1efca9187cb0aee15b23e5c50b032e0cac19787cb0fb21f8e2f985f52ac91f6618c9419270a0c4c41747cb8a161294a0c88268f7f18c418c81970fb61d5c3e785f50f961df43b687be8f9715dc2bc87d90eb61f2a34ac17b0c620c640cb941903c2538c3b686950be643643f14695a832538c3b6819706560cbc34a88f323fe22e42fa87e38efa15dc2bc959b11cd1a56a0c94e30eda129434a87e30bea1df42bb857911d21d6c44247e390264b1a34ad41929c61de43b681e106560cbc34a88130efa17c422581430d96035406b87e2902715dc2bc87e3916e1d6c4394695a832538c3b685f50efa15dc2bc82b706560cb4197952910f90f7e2858319032e0cac197883707be2364470958f11ba1f5c3ab84a50c6243fc40988da87bf065c195832d065e0f7c3f1869511f2241c3ab952912011a561ef87e30eb62344318875b0a160c640cb941906560cb425384db0eea1a54acc877e8d2b17cc2fa88730d2a1f3a468d41911232224aa487de87bf142ca0c8329056e22442bb83df11ea22243ef84b103c2471c99d91130156411a448c9070e8e223241bd5230fc620dc15b8891116b15dc2be888c9123142ca0c83df11ea241c25892030ee61e248bd48378a160c640cb941906560cbc46c88e12b1e23743ab84a50c62236c9018813a3fe1db497588b487bf129c1ef47e38a160c640cb941911ce23b44758757094a18c445b84db0bea1dd43bf856d8af20adc43e4197832e1f8c46841979122065c196832f171a204c265856c90270c3440947e3a832065c4718891121a23ec25892030eda1d8c40987e3065a20dc4889145121235c48634837a832065c4718891121a23ec25892030ee61e24ac5850b165d204e3f1819711c60cac1969213099a24244099369243223ba409c837242624240bb881311f6065c47184b10a1656943db5213906e065c4719419065a0cbc5c688d11122142caaa489184d61f8a409c837032e02d447147e38fc6065c47188fb096250640f084dd0ee61aa4059915f11221d6c8c388ee890b0cb419784a1254a12620cbc8fb06520cb40cb890d090a242425282b71122484c3f188132675484e15b889124261dcc3c4876d0dee12144848197121a562c28594192a4623bc2cd91670ade08ec48892050c8a20da909c8fb090a242425281970a16506426d50c7aa4623ba242c4852ae620da242d57b12220cbc1968b8d11a2065c2859419065212120cbd41906520cb41978197171a55ec46889110d06534c2628837090b076c0ba88132425) (ReplayFast.packedGroup 6 0x11c2045c08b04d622fc16a88648723042c012850707220a14a0c835123c200240098ec3061e04e431282b087230e4415b808b06a20e34004952309ea38940a4937520760304a54886510aa2164a84881887230d44004808b056e3894187814928424dd21c6c54900110d4604581011d86042c0108503046635aa19ad5770011022e0458009056e5672199c33310820b44422433385b60b5444c423581ae43f2045c0210216140c15b82350036004c045832906560ccc424884d107a08a477b4333856e3b0c71280210216140c11a801b0026022c194832d1e060c7c063833320a22352199c0130042031c03b8cb8863f00841948013065a0f3c9d183d284eb0a3413a42eb9972330a0f3c7170dad065e100824e829317fc165410b860e042c417832f065a2e3415b8309060e042c182814903ae065c16d812103ce21840bb82eb2b0622543f2831d01aa02c434886c103290bae0eb8177095e473c3609569071a1f6cab3869084f31a0c26f41e784d621ac4308865095e18b40bb86810b3d065e0eb832f065a2e3419591ff001217fc1828309056e13f445688a510de4a1445184af02ee051c0cb87cd04d63894a1982cb05f20744a179502832f03543d994ee829322e416a82d11081042e1828309065e0cb45c6832b021647fc0a4812505b6009400981390a0e13d42f6886b06520cbc2e695a71c550526456881f114a12b4451410b8a0e0c2427a85ed004a004c09c82b700360ca427e832f0502086c6e9810b05a20ad440f8799024637ba085c507004a0a0418484f50bda004c09c88c3104222642e681231bf20a247f18dce801309e4197832d00122e3408581e703be065c3439419029220bca3d82eb25b61ea2004c10b0012208c0a4c3130291042e0cb868703ce0524085800928320c7c46488c521a655ec3b888cd0eb20cd433182d924220cca19ac1e7001205140a38332863f0cbc1968b8d032e1a1c0f39419056e09e418f838d11ea55a444093f301aa03642b5431f832e1a1c0f3941906560cbc86987710f3a198c8b7814300da4784239844b0be2186a13cc1e70012065c17082df04f10bae25284b51065079e00487fb061205220cdc03126ed0526a0c819707a2066c25982eb0ede1e4c3b8879d02921a1c0f3861284f32124182884083cf199c327419b8292065ca0c83d1065e0cb400488d3171a242c25282eb0ee21e74993850709ea1794195819b118647fca01890483370b5c4354149832e1a1c1ef83d100125064194832b065a0cbc2e285cb0b921704a7a88d32b3e2e3448584a505d61dc43ba875903360e440a488c306361a5448281e70826120c7b083dd0efd079e1e8850709ea17940cb85c306690526197832d11a62e344859419063e0cac8ff8279120a0fc47c284311e3e0d440a481e687bf0f4428384f50bca0024a0c8329065a0cbc1ef84851ee63e9c7d6840d082a3ec4ad384bd118e2e34ad584ce897b0cac196832f2a5211ca242c3d1032e50642e288f10eb6548c3ee88950fca552448743df87a2141c27a85e5021600240cb832d065e23144728b8d0b8a12cc2658fb087a300240cb832d065e1efc46488fd171a19fc47a862d071a0f4436888e687a350640cb88fd065e0cb400488c9171a23d425482eb0cfe1db431687bf071a1f5c3be438d863a3d9219ac32b065e47fc4619419102a1f2c0ef958305b243d2175c68709b5042e08582eb06520cb41978f631f22066c20a840d1f32386485d8f9483370ca4196832f1ec6104c7c8410b85d612c419a810b065e0cb45c680091fa6208c0ed94eb02e6065c343941909b61dbc361832f065a2e3441180b50335042e0cb8009065e0cb419a8b8d0d0e506417583af0a0e13d419485e5090a234c31485c502163dca19ad53b00121f7419a8803071a233a19ac1972a761f74175833507a20e348bf88b687a3065c287953a866b065ca0c868709b61dc43ce93d686670cac19788cb23fe22c2175c2eb11fa0024464830d23510bae197832d001223245c688f50f7e0ebc0cb80210652004c33f857305d609ac063905085d723e431682b711020c742bc855480130f7c28384f50bca12fc36481970cfe0f4400482eb29ea0c3c41742eb86520bac2b98f8285d718bca0c810b0ae60cb47d1410b896e0ecc9dd870a80130f44364850709ea0f7c2f282eb032e009400d80210a060c7c19484fd06560cb419785c5097a15b414282b7046a086c3e18fa11f723e047c78f291e0e3b742d5810b06660cd4294855b001115b61e886c9097a065c2e2850709ea0f7c2f280250652004c197856d0d2e46ac09c90c88d2f0cac19791ff07a21b240cb85c5075e141c27a83df0bca134c23994191b3606bcac3456d87a21b2425e81970b8a141c27a83df0bca0ca4196856d1f423e041d98fc08adb0f441d783df09950f461e884bf032e1b2441785c52af219fc317856d1b16193c0db86968adb12fc15b822910390f463e191ab0d92065c2b683d111ea12a43ab88b905760c3c45043d1832e1b2428384f507be1794194832d065e171425990c9035a0f422b6d1ab0d92141c27a83df0bca0bac0cb80210a06236446e856d0b8a0adc11a887904523c1a3e1c4a3032e1b2433f862f063250643ef81970f861b223f1c8b52b2e21f23e1c4a30c5e171433f94190c9e1f0c3d84757832e1b2433f862f0632)) (q (ReplayFast.packedGroup 6 0x9943e2416d865e04dc0b6885301ae099c43186890aee0cac18980ed03d2007c0f68011018a205c4b491b28657218c4298869065615bc3c743d188ba4faa1c8c0d70aee0e3e34481e122110cd672f8e6905163712197c32f066700640f481eb00220224a55432f84ca04da196c1e903da0baa195c1e903da35aa190cd5f1a92087c65e431f843a361a0b6c0e90b1e535a0b3c07102d904de41d87ed026e21c4195831f10ea008c0f481ed05aa0c8419a886d061e206c0b3832d28364f3a0b3c13710e21fb416a832f061e206c1888893028a0c7c43a81eb055a21fc09184c11ba2087c0b3432f861e206c3f6832b03d239cc15683331b7d0c86190813710e20c7c43a833510d90c86447813710e21fb4188830f11260c8440d41378fda07bc0f592331106051c18f8875004607a40f680111efa0b1c162888f0be219dc0e78459065e224c1898311103604dc436817502420b7c6df91b7046e378a197c7ed111e11640a3832b063e21d4317867f071e222c1c687ed063e21d418c87ad0f4e1d643be93df0aee0d34197438f8fda0cac13587c91076077403882e10d7d0e36340856f0c990cd613883348667048c43f432b866621b419588930b8e223c18f887503de07ac7be887104e220ec19ac1ef03d20b3c0f98e5a86570cac189881a86670cac187881a865f0fac43d432b8656224c197831110d90cbe3f6832f111e063c0118011050e0b7c090813703de07a46f682911b7d0cbe2df832b11260c4418f8875031e008c00887ed026e0cb2195c18f065621fa196c1ef03d207ac7be82b110e221b41688271024237b2195c5bf03de07a42e69517056221b2194c6810fa5059e0eb816721c50c7e182831e864349bc43f431f90da0c1c40d8021110e05dc01180110612224c257862d0fda04dc8e781210d8e1ec4449886d0a1207bc0f484f703da21fc2f685cd1bd6373c11c86528043062c010431b8b12098a15bc4671b3d0a760048131212d09ce0eb921f09761c9c8e6877502c209e2105c6f10e4905e610584e904e5056e2d4836f0a521454018832100aa079414682b529021b9437186e10e7a1a7c39a870309da0d4c934807d06764c94139857b071e035c0b1815b02f21d2a134c03b0a2a1e42085c9eb0ade27ba047c6210cf902366eb87ab29923ed2041d465004b020c012836d1a31022e004863d0c823f22041cd11004b0dc41b98f60804307bc0f686430605004e25d86508013004c041808b00421a2401283350012210442e8859061e051c331881880130adc712800900da3b0ca5540098106164c27a84fd0a9e0adc7128021066a0022012c4f509fa3fb4041402180261fcc04195a328320c3c18887e7102a076cac0401b9cda3d5c11c8ee88027020ca0c808d0d12004c0ed87e70036136c25191ab101a1294403401b811a004c0ed8083056e1fbc3b987890f4a289c40a4013811a020ca0c82b70fde55243e086892b46009400d802100264f748a9948f0eda1dbc2b787ff0dee1b0c40a95230c8a55ec40187e7101a459c11d932e811b020c0459419056e077c9ee87710eda1dbc3b987790d761bdc36187890d1202340e081bd038605140a3881310e655243d2824d22a6523c3e7958304761f649c58645053902360ef941901064f743b886bb07a2506404181df27ba1dcc3c4859306560cb4a3487e30b390026041808b0012506434493e7229e050c0a381491175020e041838d01060ca400d801304d60232041c781021622fca0c8335011e0ca40458901101e17dc0a591f9056e1adc446870d01050236046831e811f0ca40858865108a023c3e38391109a1fac0459419028a47540ee86bd0d5203e481f80cf2ae22152047c31b01165064195936904d2215441e80d9011e0cd442e87eb028e17dc8fc81df10b21adc35d87550d221dc434a817327d62184a75886a811f006c009808f063d0ca6a0c806d0216022c199833507220f741c6880f11f22e940ef832911c212c49fd8125024655fc4534329871a203ca0c91e10012077c19a810b174a23e404580250652004c1978625012e42440b581390d7619143b893eb121d0f761c6880f00e21f821c8c0090a922192199c10b07221e041ee833301160ca41b78f2e87bb006c27e821904d2022c0108503109a22cc43b82031d8608c46688e3a87230f743f583910ff90f761ee87d500e221321eec07700e61f1a1e8c08b283205bc0b5812510b201c43ed439180ea1f02199c08b06563cea18fc08b1a11042e00482b7021617fc28380250042140c27e823106663894a198ec30292073c9f6839104d60084009831f018e35aa1c8cec31c4a022c004802506520cb4197886504da243c78186250ae6238408183cf11f206cca0d909086a3527468643338216006c009819e8217506415b8f9a8117022c085836b0f01022e15b8e25002609ac00d810b06d6023404587eb1d8652a2085c10b01161ff40048549011650643e0880f29c61a243b990850f121fbc3ad91191005042e045810b0fd61fdc16782b70fe61fbc1358311101e0c1419988148217022c0048507004a0adc0858e2504d6052440793ed0fde074440a942f2a060be4199d1170ff5042e00485ff09fa0d42045c10b0012141c01284fd01160a0c19985ff06a30adca19408b8722022c2c9878081170e44a0c835123c20cac197808b23fe) (ReplayFast.packedGroup 6 0x200e18989f68fff08e418989f725fa4ef463541ff8946073420c81b503fe31623fec4a3039a10640da81ff08fe0c3c32389f725fa1ff462a47ef9fc6316223fc47f18b20c3c25181cd083207dc0da44818ff21fbc989447f88fe12cc23f84a5061e135424081f309aa0c4c592448186262e2a23fc7fd0ff61ff43fc830f0572128c0e68419036a030405584d908fe1204183831317022fac4c78bb3051e0bc439386ab230d1ff618784d509522dec0f98b168ff713541898bf68ff3106461f47ef88321fe42138411084a32bc3f78c8e8ff3311c2078423188230e43f7c383262d1fae2d185a70b5242c463b441989ae19e40d6909508320a1c15687eb0fde189c4818c5d0fef08f465847eb89ae306c61792c50fd643042398471184218341b5803d29751fae26b8679185611f631389028833106484a92bf035a11f43f547f5801a007409e47eba12a13545bd8b1703e6316220cd2bf035a0ae42518419080a103c3f58c2b196641d4658823d18bd106695f81ad18521fbc6558419195e41d4656823d18b51fbe15c84a30fd743041ec47e789662f9a3a7c4d70c4a11ca366c5f30d0a3faa23ec47d0d9a4b4c6378c610476312a366cc9b047a1b3223ecc2d183630a411c847d183d1b3662a847d18b50ae615c87e6876f0c6406c834b8d9a455a15cc2b9062a1fe215cc4d5076e1fec3f784d90fea0d2c0a082b90fee4b4c83083a798c2312c11d8c1a8573135c26a92bf20da534415c434b876e128c33a84d5074e0d2c62a865f25821d3c62d87eb18611fd63fa84a503e62c223fdcb69094a2d9a3fcc3b709aa1fba3fbc4d518b631449578c548feb07cc58347f3a0d2287c22f8bd08fdf1fbc25984a517c11fbe5ec84a917a51fb6a228b6e8fd711f42088bd28fcf0edc26a87e58fca12d4a4a47e59536129454b43c380164a2a1dfc5a70b5232248368c74876f0efc65383b7192d0efe26a84d920c20e9c1df8c8d078630821dfc3bd077e30b22c5c6770b16161c3f1c7d70c4d1f86341915080271a042b780128fbf51b414d94668fbb350414d8d568fb736e411b8f088fb300fc8cf47d78bc6177428647d5a8a22c6c22f89c88fa70a640ae86f8864f042420a83268baf146401e84130bad1f461e593868043004401047c58daa5282126c24d0cd2455a25ec0b12319008601084bd10d100860108311107d12f63f48021107e12f41878816897b1f140ee84bd026e0354010883f063a0c14a0388468f9f00443f447cd9a9236241488d768f970a6c6f647c98c6e4ed23e3c5fd0c4d1df6723823b1cc512be11d8e9e890b05dc2424021826e07bc0f481ed00221f1406a877d0452211c0108309060e217c434881702ee12bc0ec80b116fd1f0e05891c48f83004442747bf8d8653ba3d9c2292926456a3d6c4c5030642823d5cb5d089e2d6a3d2c06926a91e3e2a385410a191e0634491348eff12dc83d477d9dbe1d6e72782891dcd1d5e2548afe8eab05dc0ed82488e970784876473d8172040a392c04f24851c5e7f783b8801300249f1470d801245b2381c0092a651bc6004951e8dcf002495641878012061a371c00920bd05f6004817c8c6700243194131801204c22fdc0090bf51b860048d6e8da30024a8246c98012533235fc0091f911af600494788d6f00249e9469780124cf234ac009244109ee004827a8b1b00242c64691801246822bfc0090afd194e00490768ca300247ea464580123f5a013c009004d1436004850c89ff4c0405644f7a9ba356225fc395097d11661be854e86671734259864e863f08e411e8d5a833f144403d40118666067c008831f02020cbc09b81eb03da199c32281f319a2080c44b431f8666067c008826b065e0c7a196cd43047638e20cfc32d002207bc0f484f703d613fc0f6826b0a9a3df418f819f01e10cb600881ef09ee07ac27f810104d615347be831f826e07a40f586911e060c7c10186531c750c7e09b81e903da225c45e87f50ade0b6c4608e49061208a44574011863e04dc00c81e903da00441828311065a0224080819f04d61914078832f08b219441018229117a23042b78e56865b0c3c1888305063e04dc0f781e909ee07ac27f8f03065a09ac2a68f7d08b2080c45e856f1181116609b81e903d607b471d8e3904521942196c13703d2007c0f581ed0022031422c832d0c8a08a41108e38863f0064008831f01121a4218fc31f02021a460f481eb03da3c0c11c8691043e088c668469183d607b467b821d19d90c7e0f581ed063e08e411e8d69043a356a18fc1e903da0c7c0f581ed0cff3aa411b8d668ccf194c3fa82db112d194e16a82cf0fe1194645782d50ff119160f481ed1dd913d627a83d28b3f076c2cf45c983b6564a2e2c1df2a95170e0ef925e8b8311b4a74456d84aa15b2243c119090d16ae04e91d281cb161c072459f8d0646722bdc1d713d915b62af901e8ad71a1ca1d455b8d064822287c5b119f9141e34390e08a07075c80144fd847233ea27ac3d9098a0eb20cfc0190022067a276c17b210112fe07086e6897b07bc0f58145028e210c919885a895b02cc2b89066890b12bc8e7448383de07ac7be44598fa21fe4038832c87bf0884720423583c201c411a43dda46611ca197c1ef03d648cc28484f70a0a13fc7be881086571a242bb9107230d05b66e6828b1cc504de197813702da))) (q (q (ReplayFast.packedGroup 6 0x88c09f81ff1946135c26a8903099a32cc3fc818f0a2e1a6c0e98c4324560014094469b83fe06c465145d78b4e175a347c68f009207fc65188070d36403c3a787f6900f135c1b584710ff11a6e0ff8ca318fe0124111813f09aa1a6c93d83af0daf1974265469b8d1e1d3c645468f90421134347804918fe05940ff8ca32582088c017813f09ae19e426a8903100e521426583af24f620a4807950f0d3645cc8d88c1d047a325234dcc7f0092088c017813f0d3a1a6c35886d7294231149408cac905304fc644882918721a743589280905345cc8d88c66904f135c33c847c8093012462c480fa5a608ec63444d983fe328c26a84d920191fde3fb8c2a8ff30dac3fc880f192520261b58808903b2ffc40cc23d182d10660248c03181600f420c48098ff22024606481582ee4372409c3890a5e15323ffc7ff102304fc26b8b7908aa201a3ffc45f100d1ff6227845f14211fee5df8455141d1a3e1b583710ff232421f8c02f043e48a2157c5151039074e0b287fe839b0a7c0a04049855e3f74157813f03fe074c26b84d90a3e1a3c85b84710a923f8c0248103039a2dc44b1933116f907360e683f11032135c26a82af0a3e1a3c2388fe3001e0ff41c19091199a327c0ae841318710fc626b84d5055e147c7f1800f07fa0fc464f468f855e073409f84d70cf2189c4818cb318861ffc4f2842903fa322a2f5cc191826104c60542af83fe328c26a831103a30c3c26741cd83a607440e692c10d1e32043fe82af0e9e30dc64187fb0bd51ff634781d303a207343a78c83100e41d43fe468f8e9e0aac34792c119560fc483a87fe87e304fc26b84d513ca27a41f889e68d1f1a3c0b282ab100f04fc26b87a793ca113c4f3468fa0ea4b0460987fd180217ae20581f48b9f13ec2f54419827e302c82e8c18874f00bc02a821f00fd04fe09f85cf190a0e9c627829b083119d600e82328b9f04fc2e7882f18e5173e2e7828f052609bc09f828703a607440e686790592321462792c10a4632043a78c83081619d463287a70f7519d609f8287206a30249608c810d1e19d463d468f850e148c34787a780163f8a33ac3710ce9173e09f8419986e07fc65181b125e504fe09f83a7850e050209fc13f0b9e1d3c408813f104204fc96087a7074e201c20c829509ae13644148f75188210bc61d480789b2088410e8c5b180610bc9bd8c528f4f0e9c16782db03a2135c33c87a704020b2c4fc47a7827e16fc1d382db03fe328c26b84d509b2197451d8a29148218b4341864f0f621e9c3ba86f72656443c492826513a5173e410813f850e209c4098111233604fa20ccc5b085e4ba209fc827102604441d382dd050e07fc65185cf180608840d881ff1946135426784cd027e191c1d78029009e201c20c45cf852e088c60c4419a57e316c6318c510832104c2e743a7850e07fc65183a721ee209a409c813102a31e21d3c74f0cf207441d382c9105f16cc143929b03fe197465143a7874e4b0426b84d9104220a47ba910d105e310c6208c3b180210bc0b289c2905f0e9c4108829221a4b0426b829518ba316c97487fb085e270a414cc33052a31221d3c28703fe328c1d388270cba20bc14a8289105230d2417c3a703fe328c413865d050e30c41458c4d105316cc94d4827904e318c14c8c30904f0a5414b8c46874f19e40e8820105960a1c4108813074e0a5c63c91c105ea32d411c8c70874f208440981ff19460a1c626811123823f1c17a83a69047189c26b8902904307fc9778ca2903f0a84814481d8526377a40ccc851032311a04ac7410e9a025240bd0110e5e1c04083881690370b6416b92689033057460c48178b524dbc28a9011080a1ccc16c926a8d1f135c26c868e902b0a5c6264813851a0a24631468f8a5e0da233ac42f0cea1a3c92244818a320a5424047ff83a607440e687fe9023317414a8c42901f2024650480d8a62153a404c3711821201e9748c0306de31423fcc4d709b254623f7c2b3050119d621790308b37135c26c837d2a31120619f91210e0d10662d185a72586316a202d01100764a7a0ffc1ff0ce90ae6383851922420cfa0ffc48106220ae42cd840503fe074c0e881cd08321fbc3fc42b989460ae42cd81ff07b20f3c04f931a8ff304ec3fc87fd05b6320a2cdc1d303a20734237859b06921fe43fe87ff982a310c0ae8c828ffb1fec61b816518011fee0af816118111fe620281ff21cd19d620281ff09aa19d22cdc59b03fe3c8a33aca5b09562c5a237c38325cd10162cd81ff09ae19d420884050ff21fec1c1846e8ff73c8c62147f98cea1034208859b03fe3c8c61c47ef8b360ae4251851b0c4a17ac28083d925fa0f3a33ac59b2582327a2cdc481094619d432f448183fe166c24092d48b37129426a84b509662ad2240c1ff09aa12ec941447f8aee1a2456c8fe70b3510660ff84d516f612ac53a41ff88fe325c0ff848108fe1fe418782b90946073420c81b50186063c1d792d325fa309427885011fc642c43fd87ef0ffa0424636823919591fbe18782b90946073420c81b501864bf427887ee8ffb00ec28c833f0e6e1ad4097829b193a08e465a47fb991e32246468c510c92291a0ffc47f0ff2128c0e68419036a4b040ff8411084a32646128c8883ff128c0e68419036a4b0423f830f0572030406187fd0ff607fc3ff8c9b25fa) (ReplayFast.packedGroup 6 0x57469c48ef92a201cc58042cd8c0e0b32442c0b111091016214840491db159c28646418cf2153a1aec0a304650d6e1ae835b23d118f6320863d0f1d186e342861a91d7145428c949f1d3d179e28d85ad0bcd23a604681f491cf0574710412f825e11ba472c56f23f5238e33b862690e30dcc438411d823a4062454c52f29f9133623784cd115123867d58d2306e63dc2446c67111c11246446870e85ff0bfc248955a812b37fc7a38d811e8602547a543279bfe3d1c7a78f2f2022432c19346e3816e1b8a17ec56305f923862b3860691bb190c9d848db87a60f641cd84ce91b3024c04e83070459235e9cb87d891ab250c1688914912b005444a42fd85fa08ba469c5b521510ade0ef82b691a32bac581888514a9233e9fa941514692336991900a919702c453c48c98ade2f02463c04906cd231641382128d37136434d48c38cb611ba460c063043122fe7398e5b052636fa1b1c04906c522f6188830911773f840fc800d25b121de05e8876912f39c444b8e0691033f840fc800b110122e626c8218916f109440e4799903a10a4864453b8a7642ac40e828f0f3122a631e850c8c0b22a4302850c908312ec538479ba98221043cd8e98916b077c6f948b389664402458c87f19aa058469548af9a6a32dc0b08cc0915b2074666815d2121229e2da88a5823642a2451cd35197922862b991f2913b134c9fc83d29137226c44e8425084e3ce244ecf3508523d7244dcff91bf6108c70246078c0e180c28645618ac211ba44cca3f0b89225e1478f12912b00740ab4893a5ee4fba448ce651cde10946df488f821a068c436488d85f60752445c2b52565222605080ea910f02d40598932910b05d42e448839ff64142440c4ef043121fe0b2815d1c5d21f67ab8e0708363d6a43dc15d1bcd21e60ea86510d3521de10c817d0ca2075243ad4fb046521ce0d481d489cb00c402a84e490e3057c1f9906b000121be42a8dc489cb01f49bc869909ca4a3a436c15703a921ae07e81d48a431484a72486790ce21ac48b8127122521ae09181251261219e4918963024224e2432d2cf04fe05342a548638de21ee2430c57d238d2176aab80ac893b061c24e44998de2126242dc29505323a6242cc11502ad215614a82991d19152e0a482cb0a5a152a429c5170072308a427c61125e92136228845513751f763ee8db8909316dc1404837906e21246cb82371df1212611c823d1ad9211e2d094388f7315841d646af892a43aa24fc033056a1ee20c9c6f1093d04be37884028117022c23740958212064c01980950d5e04ba422c187073a02a2420d4c105360a3c793483d907a0a541448df0907b37fc1478f0e907739841458dc89073358410e8d80906f3534741823b1c9920d672a8d5504763a6a419c2391ccd029605283aa906345a48ae46958d2a040a1bac1df00ee0dd21f6c6e70c390e861d0863f2a4a0fb2417d0c507a50cfe28c833e905309448b0482780ce018c0ea43278b4e0c9a411c519263d2086149936e88fb010423e481d903a208471584231c192086206840f1c2920767088e349033028c0ea47978a2e0a3c01c923d0f221e5c36e92628f4b1e94408c81102ca057c6df481199be058466247a5a946339a024c0490f49203e024919e8fb301243ec429d80920a72047c049011d202602494f88e1301243844807809255623ffc04922951fe602493d88fef01248d147eb80923ff2387c0490e1d1d2602487488f7b0124796478b809253ca3bdc04926851d3e024945a8b6b01242da45ad809216b234dc0491cb91a4602491108d1f0124a81467d80924d3233cc04926bd194e02490968b6f01242db411b8092046a2f5c0490d21175e0249176840b012410245d180921ef22cdc0490f15136602490ae89af012432944d580924012266c049206d11f60248ff2821b0124086446f809219f20eac04903a9100e02485b508051066988845f08aa2c521bfc30f03f107fe297837e83a3184482e404983a2328402481d125ce32820e8c4d71206113433c87ff0c4e07fc65184d50bc207421dfc26707670c1411742a7807e04040e9d079018d01261c38048827f13ec279854e825314a43bd404983fe328c094804918161064237900f17fd012609483bf182a135c33c847d009200f40948c7f0766087460283bf182a074c09f92c11826101c905872f0e6e1d3435a93212502301c60082a710210ece094804907662072237c1291032012220cc129077e209c60a43b3825207fc65184d9181e0ecc96b8c0a876704a40e98049027e49ec1d98c16877f42dc3a792e70c1a074c094813f18320e0c60583bf257e41b460087eb28ed0efe0948c1903a6304c2f585a70831074e1b592e70252202460a412983a60dac973812883a704a40e992550d1e0efc654813f18fe012411187070db21e0c28c84d503a607fc65184cb0c8e04a42eb90b70c1a17442d190b1193d0efe26a81d303fe328c265864702521a3c63f8049044600bc09f84d7191e0efc28b81e30db21e0c95e85d083a731fc0248223027e0ebc93d81d3005e1a3c647851703c61b6c34f812903fe328c237859b190e015c8fa81b3205e30e497b80ed2a1911be6468c21101e0f4a0e9c46f025331fc0248223027e07fc6518129075e074c3fc927b19164b5c3fb41d38cf21a3c41141298cf231fc34786270092)) (q (ReplayFast.packedGroup 6 0x334a637c0e519212c066378b0081cb03947a48ca3194e32a64ef845f16b5329e23284510f8e279a651c0e5193e562432f814103e639cc7378e710c924d42650c52f0a9d327e5c28c9d9376325e22f8afa970b119422bc45b1381039622b8b852b12050432f80e5192e250c64e822329fe3a6474a864916c932766738c07047208f467d8cc104a24aa400588d8992f250456d8acf136a1a0c039911f19ce08f469540e5ab12197c22b8b850282513c07281f305b6339c74c8e950c9224b403a8a1881cb0504a27885b0042562447186270d1e17e42fe8c990d7e0394574c9bb05a22b72072c8d515d2270c4db834f137e039470e930f12652ba6168807315d22b8c34181471131115e4719589192e4d1c313868f0bfa2d0c22b845113cd115e22b82d5168d326e16d82cf13e211444fc4b85ab122e1432f8c4791c609ac0a0958919361a3c1328b432146311c4a18c07021601dc6734c4795b62b5c4da8abd0ade311a64dc26b0282238cac4944f0d1e09948518c9903e60f7e1ef8ce699333264168920e99332b942b78ae8970b5624471826b0cbe050464c86270d1e09942fe8b4321462e0c9a28f030ade042c22b8b84993309ac0a088e32b12197c313868f04ca17f4851841905b60b3c78189fd0ade28025a1cb4313be0b545674c978c4e17f420c87fd18c10a0e08c8282992b4eac9b84c69ab420b746344a5d8d2e0f92529ca5314c629742548b6c956b12d42598ab498e337ac638828f05363b82649d09f07d132461358552991f0f641e9848d0f71323623289e4991752cca584c8988da46fa643c45f10ad32161a483d2990715e4a5f431b89f242cc18d4c819d0e104c7464c7f824e04944d14c7ba0ca2fca121c0b504852fb65f984a917d906ae0d581d498f30f9ca8e8587266d061e0c384a083a700fc0e94c77834e075263ac0ad18be02b456582d9136922deaa18472903b11342cf47998f32207421388b6967707d422a8b3a98e750244de4c71a77e396262fc2e118bd31be56782df137531b658e845f13952e0e4f58455170530869b185011c951abe3578c2098d751ac08cc119022a07521d5c55d075531a616789fe95cf56841688ae68d5b1ab42ca4c678012133a627c8e3189d1586a1b85ac8abb15742b0472da8ba1cb2632c6972a39318e34788b898c30b6c0fa4c5f85ae276a626c03d189931763ca88828e5b1cb42374c5ba152023262cc2e105aa2e8a149c429052509ee2ff827a98ab13e42788501105d314e239901923a247fa628c4f909e2153a508ca0f089e2842476c46511d9127e7c18d931c263b1c78c8161093d313e1c0951c96d300dc5b44c4d806a00e469b44498892110c0a7901c9897408c1a94c49a2c20f4a4d3caab08aa269a623c57927d1205e34b83ea8fa7003c85a42938526205a3aac4170fa51cf6255875486671a0c199437588ca0dd22ddc0db0e7909a6214826884ff16ec13f4c4583b640821d0c5870741310e01e920a98830e0492d4c3f89120f1c27883ab003a13cc20046f9882e1be261dc685223130e6ad093e084f750a413d4c37a0320844a0b4883875e220a61ad0631f55111e2238f4c986700ec94f833898633efc79282af1c5d101e2038dfb08163cc22bfc26b004215fa203c407083e3802617c855245d30b67978dff08523d3a57ecafd07a530ae58e85c914b5121e24382b0985305d48e747fd88b61ff2612c2c92852194245bc411116e3de2611c06b214a4602370d4290dc12c167a68f2f077a3d2a560cac1161e2c144188a568fc714f438687e291db116c50e474795de2c5c5888747158915fe2bf88ec8f3343243cc8f77103914968f685249843046c3ff45258a4a12cc25a8aa0983f1a0c9dd84e0983b166c00446058c0a11ba60dc04724f109fe17c827e9833209c82a4c178a8a143260ac5ad2321304e31b846e982304cc09a8026981f03040814c0d8b6615fa605c223272130267598d06980f088c10e8cf2980b48941ff88dc9807136410a4c018bfe0a725ffc6f10ca52f9e9068a5a81530724054865097c3542c1b44bd387fe02325e8ca3108e502960c380a497671a0c8814b1f963e11544e5486d840a21b2556c4b50966298a3f2caad0fc92e965d28a570962296a5d2c4b528a52e3635b937496ff16b42f24b69807634ba181c303062d2d7626783d880f300bc03c4ab5894a2ad233fc67f1c8507a60f485230fae07e2597c4ef09f24a9c0fd4b15920603c2584c10d283504f608882a102792bfe27784fb0bc92bf61d6848f07b11f4e01687d295d70a5c8c24a9b8a32087c9d4460b8c8a182a523c0bf004d182e328860a947f119c96e4a3b88260ae2514ccf90472338a117c563045d289e79b8d7b04763b8a50fcee71b0208ec7a649eda88e240a4e9c90105d6088c110832d1e0525a628686070b6e50ca4a1cd2b04463a5a499ce891f5608f46d14911815a119c4f0490f9cd23604486c23d1e99242e11688950e1d24264dd845515f9241e17a84d50561241656d89cb05be2caa480cd87120208ec87949019a9208e46b448ff9eae3e74736486f80164522305c52d0c152156437885511fb0a5c71148fb91f60a3414c8df091f7388c47cc28b1e4123d697b930e915f0b8416c8942914722bc45144eb89d63334569453b929214ec4a040a381464e3a479d1bf2219213642689c291e3) (q (ReplayFast.packedGroup 6 0x238c313868f0bfa0e843d382d508aa2d1a1d0c68f0bfa0b3c16d89f9089e3182109c2cf0d1e0b6c4fe8141140215bc109891903c245948fd84a3096e27ec4f9839b2789084e13290a31e05052e07285490296084c07283a10fe227ac20485df062627944ce844f13ce17f42a084d70867542436889e28813084c1d0810b0296465c07285411e061e9c15e82ec8743052c8cb821301ca115422f83a10bb6177c189889f16f204ec2fe82bd0f4a15043c784d705da157c781823921390e8622f84550296465c10980e50a822de415e82ed16fa3c0c2b78b80865f4524a1988270b66341215ec547065e4ebca239019023a402c61b92cf0b1218f426a414b84260394ac488e30282151c2a486270d1e17c42fe8b8308661fc44ed89e70bf6052c1d08409122e114415e845b840252aa228c7130eea43fc251865e8813099418489cd081227721d0c68913de042c1d089cd04ca245c5c89165133a12a425b89e904ee2782219c6270bfa106e22f9306881308a464143a18af2080c2cb871505790bb67e793c10101084e072854901ca084c1769197074209b40f980110a8e15040fa834f04aa16342d889011cd6102c9c18dbe874307cc17691970022084c07285470a8209940fa834f074236fc205841b083e39ac7378e650cba14821d0c13b060e06b4a218900869f187c66842ed842607ccac488e3028239cc23785f90bfa07d420484211cd642b46df421383e6084cac488e30282337c03882ed08de17f422a845f13110bb60f982130282238cac482650d1e11bc85185fd1c76115422f8b3b04062e7a109c1f3232e39a2072c0e50946084c1d08cbb069e084c1d08cbb05da039425184331946114413588ef1392245434392170ee61aa46538905062626640589329037e1c82228c2130aa510ce1098cb10743084c1d0885d1e92324450b43a185da084c1d08cad1e910e861098bc2869f02b456789b503be2fc42a9877304d61aa44a0826700e63f4455e42ed84260394943865d21f1084e07285ed08b6084c9a389b505da2b5c1358c1c85db128c344948b0ade15c456d8ad10992130c5278ad315aa048c40a421388b6084c0a088e32b1217b422880e509462e1442d87570fd211bc34785f10bfa26dc4e1814b05da09ac386891503c20d3c26e89bf0ee21db43b787590e3e1b0c2198431069a0fbc1d089c5238652343afc9b9060e2662176c9b7138e480ca458c9906120c4c4dc899904e20bb23abc21308a2039425185ed08b62e1465188e32b120b44039868f11aa09ac623826515ca0c4c55f8a510af21d7a22dc1410bda11443ab845b0f5609ac65747abab22339c6038c51128608f411c8cc106aa33ea3abc2130282238cac4845101ca07cc3ab885b21ee37223abc46f0d1e330a109c8bd042517b6228864f0bfe17b4313464f96862ba416782db13e117b6327845101ca16fc28d85ed10962b3c4dd82d103be2b74659853d181a195c3ab45ed8b7e193c0a0845101ca128c6468cb90bda00844ef8b43181a077c314865723722d92327c4510c9e562447186270d1e17f45a18c9b1211193e6548c9d0bdb11440728cb90042146c2df84a3059e0b6c4f8891d10ca14f460686290cae1bc450c8a130d06193c3d88775265511462288f4885033d64788868f053616dc14081111c0511462288b850bd911462f687ab2b12238c0a08e6903e61144423c5fd08dd1eae67e85ed993a17b442387c70f55211e2f688470c4e17f450848478bda05040f98cdf00e205040f988e32b121154313868f0bfa2e5c4bf82652146413459b45ed8bda09ac010861f0a36211c14e8ccc96030bd40784a179602568450b82dd13bd16be8058fcf0886111429c93c081cb16bc0729287232122a666a8e6c8bdb465c679861f0a3650e409f854f0a6214bc68f8c6f0cf232f42f68a150ade286431b8a0f269e1ff22f6c8111a5214bc30f851b115254d40a7923b0bda201ca964d2988be11545df4cbd997a08f411c821f064216ac7514cbd99be0d4411e85ab1979347e8cb8c9d19e5341e2fe841899fb465c6798b85232e116c0f98e6899e7146c736884709aa33567ab823d0472360c2d58ee899a3135c666c5ad2535219628d9197287204fc2a78c6f142a1354298856f1efa286431c8864998717f464d445188a211944f34cb984d6465c28d8cb78a9e14c4a554c8d996e32346034cb799ce08847208c8d8a362032637c51b0a9e14c4781445b88b632323abc7571605303628d84d5181a55823abc6290de21d5c8dc4c1d98de25021c6c38d267116be0728cb70427187c01082130a7a307428d85ed0b5e194a109c51b287204fc10984d4996717fc28d9439027e153c2378531196532de45e80e4871b19a41c64cb58ade0e3483f859899673df417c8864917b187c135851b287211bc09f82138cb217b2072c0e5117a2f0c7a44153a88e084c91a821502a653f2658ccbb1e9132466488cafa9fe347a656cc91195931be0398d1e917b03945e18c6f117a5684656891713be01d468f4cadab420b746518a1700ea24aa45ec0e518de2f0c65680ad12822b3c4da868700e6447c6948d2d1a5608ec11e864919f6339c45e8904995b03946378bc3194623bc48a89c9249e1dbc3618ca7120a197c189863713322714655c0b1265d329e2e38fac91df0b7c4774ca39a5a0a5c14c8ce71fba) (ReplayFast.packedGroup 6 0x46f4630411d82820472241c41d146d04767a4811d09063d2422e81f4890701347a4811d0012120c2818313135e07cc7d48dbe8a07140c241d5011499047602681f309060474281c31302750476233811c89070504408411d809a07cc08e848310223f840fb81f9001a228c18384f10466427411d92068907117c02680091fba54045fe411d88be002409d8bfd156215bc703404d80120cbc24193fd009a047418980ad149e26d456990df02ea0c24566411d936a4ff448280ad023a293c0ef80ad060e2b343178d8b15a504762b781df0d0e12ec2818bb30ee619a4a43404d8012120c140832f009a27242e883131332176c8cb811d1386198c14a828b1cc20c2432e863d13710476a238609275e406408e92cf0c7209642374663933227244e1813b1b920c2432e8289137237d431ed0391ffe27122edc3131332176c09389c08bb718f42ed8e311fba3a622edc1410bb518f614b86628ba324142b785c71f7e465c74b8295051218f4717404d8012120c19782df0ba20c4c0268a61163604ec32e933e809b0b7c1898a610242013416f8a610242198e09d8e30809b0a342ed8fe103f2003c02684f327da37d22edc297027637222e8c2df120a15bc45a8b1a89073d24197c0090fa90a0614089c905a626da140c2df15cd084ea4180ac8297406408e93ec8013052c07285470a9215041098281001220fc4da8ad703be176c30f832f09ae15d48f7432f8a92176c4da854915ae2b6c2b788b1107e15042e8832f090517460a08acb1e8a3c9415a8ed90f76428c9e0825104ae005413285d101e1176eac48ad70d1226d40ef85db0626293c32f84a30612137c566876f02ea1b0ca1e932c8bb72b5c4da8adb0ade22c4569813b096606c47de455b89662702004c281042603942a085490a8e05040a585db0c3e156c189813b00121fa44e389991382135ca8486d1137d00262a087a5052a0a246698df510fe07bc24182390012157c6f3455b81ca052c10982810bb616fc2a4855b0c3e151c2a485410282198ca14834f065f187ca1485470a9215040a086732ac216cc3c7858d0abe03c413680fd065e19ec40f86b7192a22c2331cc991d2e22c41448f451e4918f679292df103e2c022edc54902825624471868f0bb60c4c184880902761e6a2edcc99289d0a0610980e50a9205040a58d0b1cda00bc14089b502820a04736845115ae1a24306958911c63d6434785171596078c0a286d90f06176c32383130bb2198c52745db95ae2b6c2b78f56850339b414084519cda22a47ab84d5047a08e46c18ee90867027415ec25528a90a06ac488e30501084e0a58451086603942a085490a8e052c2ed83130426187c20c93b9057a1c343f4863c8e1b0b4422f8ae08d2f1c442cc45db886603942a485470282052c2ed85bf0d2e156e4e389cb0ade32d42ad862f0ebd1a5e2a481650d2e32644588ce91e8a0a246814697857a10622edd58911c6189c34785fd296a2c7c2fd85db138e45043c687870eea1e4c8ae91e7133227141838277137226f425b83288bb70b4422a8ae28867052c2198451936a117c569443388a2187c07285410a92151c0a585db0fd2271c21983130c7b135c4e089990aea541a219c0e50a92052c2ed89c70fd211442a081410c1a0dac4e5856f1ce2343420c842d057a0bb475e83a70d3a1d8423591bd0866099448a45db88a2187c07285410a8e05040a5845f0c7a0c4c42b813b14b6002426b87a50242157c2ed8de28c7b03942a4814b2772117c0a5863d1639199e7738f4d047239a231ec56f1e99176e11c8e0688a3052c109cd070c4d052e0a580e50282151c2a4854108a20f7c0f585db0f76428c9e08015002e018c12c825104ca2124109861f09ae18f44a180f109fa042c2e8883a8427052c0a080e508a20f7c2ed87bb21460964132825103d6151cac486270bf6084c18992cb01e1084e2a4863d0426245c4f5810b22c6538a109c549042518f616d82d512b22d245a585eda326538a2edc14b0282039422883df03d615042a485470bfe189c197826d041e0964128825718c6135c2d6863d128603c427e8ce727060a0c6e494a31cc20a2c08544fd844613f2228c5410a920504a568e6d08a21eec85193c100c6094477482371b0631dc299c265259511460a0959508a20964197826c88a322a426a43df980e0f7a197c5ff04ca0cba219c5410a92151c94d89f7069e16c429995348837343c1d0cebf1ce5052e0728549029603942a385410742187c228841b0cce176c4f585ed0626135c4f28433133917b6228814b028203942a0841b0bb6042c78182ed0f4d176e16a845f1689106e22883a101ca0af43d380e507420af4228841a8b2f087466344838a82151c1a744518742187c07285410a8e05040a582cf05b6114433389fd0906176c18984d70d2e31844cf950913e9120e4fe81f3140215bc7818fcf21460bb412b8e8304b227e4097842f1d2111460a582db0742187c07285410a8e120c22885db0c660024347858d2ac20c249f6840908b705340a44451890603942a3814108a219ccab085b30f1e163434b855f08b6292c13684831a0a14840a48f0313a615cc35b8a208a43209c8a4445b828214844ec8a2f0d1241143c286f708b6443a290c56f1e064524682882688a303942a384830a820d3a204d149002e55021d0c14b2b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111ea9e840b860a4cd21b9c51b0a9903ee04e82bd0b56241c26a9335249a0ac42808662819b0024066880101f60d46188929281f7033420580fa833f09642ad826c81f7047407293a503ea117407d856f14990336205800100220d44109811d001219ec7818c0906e61a1428d85dd0d42162c295858d019a09b407681f5088e107c0cf80551ba11a8626a8cbd03ea107c6df468585625624471830511d21a3c929467b881600040088213023a0024298867b0a361784151830f0d0a1bc426a956104b25312342c1f5099e26ac43e889104723baa33dc40b04f60474004958911c60c3c33d8c6300d6019c04087fd03e919ee2a388e32b12002410982b10a62047433d8685282e53240fa46858ace0e5c1cd83890b7a308a33dc55b0191102e000851d08164344a55440b800252ac13d851d00020044109811d001214c42a7837905da174c33d861f0bc2403c0858499061e26ac0fa8e0508163d4a33dc2b12b12238c2b385b70f1d174e187912289cf1e3c22bc55f0ac613521d1d56121c90cbe20e81f485db3224176432183624bda109c321065e06b4023821301250cbe84a86388643425413dc009000224040ce8f03064208f4734411d84f604740048fe5207a0034197953d09cd0cbe13d819908be119407283a3023a09ec81e8fe51146066411d909d0012003422b8541023a423c13d903d0a3e228c0cc823b213a002415580e508aa140441785d284f7425408e419d84a20c1417e926128863f3423782c309210476004811d033a54f4182827a833b04740cc88110472427411e88a3013a0af42d584d5001204740cc8811047a228c11c909d0b56238c19782b1033a1404926866384a618f6347830b82320a1208ec45f08ce0004004811d2a7a4e9431e830b17f918f62b78f03060a1ddc31c430b862a0c2c31c85d9a5ee08ca2adc265246a0e221d1c8c926a1047600482ad08be1154232958911c604744238bbe823b002400080e50a82117c1d181ad008e04721d1c001001203942ad86390542150422f846708ca0a1c187811d00164aa47818c090642527c1e085d8823b4a5c09c811d07463c0c63d856f27b518e64808613835a176e02388f5027203f408645d9866e08f43998e7324da396a2e9c3050c4e427c2fe8d7f17b615bc5ef455b8ab6174602794d88ab715040008009009e0c3c08e94aa888301c40ee844089ff423c28f881289cf228c0cc823b213a115e182823287e709440a9432f83321e9413d8239033a427213dc1990f4a08f411c88a3266a4272109c0fd161106664589206823b4bdc09c801704f60862085d27f07fe003c00e8017184a1eea07dcf5f083a3cda072c3110011033e2ec84e70ba5000600087d4809b16547f383e080034ee4000821327720664000c0090002341ca424001809a4eac1b580fb0c1a002414380cf01da039469180010d3a1c6417440e582ca348a067d3ab1a46042c0b29165137a12dc4e5404d823a0cbc3f489cb01ca15bc1c4804d069a26fc82c8577019e06ec8898c0f09762662197c0fb02ca31b42b78d22823b002408e832f139615bc2ad9164865f117c1878c6d1722296a07dc0fb193d084e22b89ba8333119464b410b929e24544a3857103be11542cc894b0f1a17f43ba94850efe254a07dc009042603ec08589bd08be2c1a085c0ed0166360418780c881f703b42a0836b01f60de420c842d237e0bb479d8eb724ba09b207dc3af0a8e0dac00482870216342479780fb033200c420f8c330e6e0014350421384260fcc4e3832f13790fce22f8b0727720cbe2b88f4c8427151c08e821301ca321c3f4421380120ebc1b582871a123cbc43880fa83333cbc1f980fa823b245422f8948821734241d7854706d60024143815f01f73cbc93d8e6925f237fa072c379068610642fe85bb0c39013607d841880130474085804d04d603940a081990012084c1ef82dd04ce245c8a48687232a278cac892e4842704747a4400983320474085804d001203947a48141136a0a04343826b122a14fc2a280210b42099c4b494470a02270c2f9924f0ee21e74309829705320a342e38dc91cc2241408893ec8333050408e810b001202b44e481f31d1104760268009023a0664133821305ba317ca2384fe8427530c109944705010b3e133923483330024085811d015a272416789ff009a099c4f6414b84ce273a08ec11d021600240a0845d0faa39a40f989e4823b0024056810b139207cc0a08e6882170134085814104d6518c9c1893282170134004810b2b42530c109828104ce511a085c467065e01340a0800904d602b40f98cdf08be2632026c1410012047402685d10bb631d405689eb0d0a200431c83df21a2146c28e8943021615c4189814b13c21f244ce89e903b612ac0bb880b0ede1b0c0cc811f07f623a231cc8012a7a31d405684ff0c22511c9d7900b186e146c7d9814b0215176e7a48009023a1744056845d13c9174602680092b423d24004811d0a07119c056411d809a002408e85032b420b745244503823a00249d28f48823b0504026811d05ba0024ad081f30a060f7c40090d10a36250c74c885b0ade0a346e48a4d1cc20c2497045038012013408e82dd2b420b3c4ff85030626174416e89af12562e2425a8c608a070024026811d2b420b7416789ff0a06174613289ec8a07568416e8a4d1256) (ReplayFast.packedGroup 6 0xc3c06483af071210fe27e89428817000474442738b1e09ca0d4d53d0816006a072c9bd161e2c1c8dd8aec810706a4072826b0042000400485490a861f8c2d0843f0106423c07884570ac6546c347890705624c543a4443f833a03c487282ab2b121a3a041c0e5001214f42a481a9000224cc7f2909500163d2421f808306ce17f41558626887f30d42a4843f0d0a198c11086d1137510fe13580210fc614042a1853d0a9220bc506843f114506a607280090a7a181c07285490a864bec81e80e5001209ac01087e30a8614f42a480011e920f7c38880832766238411c8efb0a02115c8628627035217f41b3471181ca152400089bb0c26518a368cd3510fe057411d8de6804b00941098b0d0d430b6456f460784d6099c18792cb20a903960728fe500160a1400080e5211e40f461a851f04d6002430385510a5e19e40418267165e1a144bd830506220f4c1ec848d2119181e00080e5211e40f461a909500120dac7a486070cc61a1411082ab053e1a84368870d9ef622c461846d184763bea350cd8f114634f46d98429244d1a166958cc1047633ea331cea71db208ec6b2460781ca0024099c267060a4942072c001001203940ce80f101ca04cc00445d99d123eac11c8efa871349ec7bd82391de504ce1358267061e4b2c8a440e580120004072813304ce53ec1d980f084e703a4131413381ca536c004800101ca09ac1878f4907be02ac2d08305062204cc04188d082674a1c965852f06ce4adc2a893af2a16146c8d380c481cb00040048f4907be09ac0728093000203c4135800904ce0c3c1828311140a08b4299800d003a04e445187a5047a22c2049c30f0097012c1b58021050e4b2c04980c91d123eac09982390a26379c7538cfb02ba0fc20d4c00b25964dcc1e781a9009103961c4800100123d241ef80e512660c3c29f85a104d64b2c2ec83692a16469c1588305062209bc5e98a5b13822bbc1398b1c8bb309ac18792cb0192168401093af060a04cc2d7c3510b6e0312072c5a101c910fe1358267061e45841e98d9c84270094170815385aa2e72012c213144500060a98fe500160004012828584ce4522012c285120600040a98fe5001e425481e851f211e0a149d785af004a1f545e1853f071210fc50f808d18b223a221fc5a104d600843ff843f17fd00962d08fe5001a425481e851f211e09ac01080250aa20e241ab88830bb214342b1882f0ca64aac21f94c88bb309ac01085010c02133411945af82a60aac00442138a660b5c48c89f51402084c4cf4533922a26644e591b5137d00967f2800d207a423c29f852f0cf22cbc3ca802518ba323c5de4483860a08b20a9c001050a16840a980e58a3603945bf43f3813e1ee20a9c15300021684142800912060d442db8267288e0c3c24143bf877e33646758ce5111633721dfc21d047233b20a9c001050a00243ea890302a60fcc9d7830f04ce0c141df870f045a14040a7889282a7274c133815286a3184c1584133808e176c09980bb004d0a16004828505560d4224ac8ed14190d46000826b0042002414285e30bc2187c3f183510a924bec29e826b0042194c2ae86f1061e121e26783cf01910d4622b8d6a850b000431385490bf217f4142908f1fca425400790a9011a23a423287fa850b00042a486270bfa0d442fc88e32b121a3c29e8009061e0a14241c5db060a0312142c267050a0c1448589d286a32424232884c850b099c10a4189802a063441340cd8432026600595128003002404c80cd000104564d0911713350336400835080030334000903d013220040048305061e120c0c480c58562121c142800f003a045443580c489070004004830f0bb5000604c855309fe002400080992a7a0334182830f090620044e982b121d204640c48284890742542ec89d286ab181c1634189a75e240a066c0090002033404c81890012154c868851d033e0c3c00490d10a3e184c158953d06aa14742a98311060a156c24f826d0582095c2eb846f1206422c24a85ae8313434428e851f03110666954825126d906260ce86eb05d6059411184af0c22120a04cc199019a000400480110132062481e94a88313178430f82a3015614c418787d7093e50cc0c4826527b614ccab0845508be059431f8bed1fb62622299c1f5089e198a24fc7bb0a66428a04cd03d2b12238c30982b1061e0c14347849f0e9203f404c800f018918f681e82b111c656241878c6300c6019c965886b05ee127e2db863c88d70c14132924c865f1cc42354199865e423c0cc8008865f0004066832f0d0a0022197c0090d420cbc0ccc2a91fca0aac00780090622189c2fc85fd27b642a4a6488e918f615bc0cc432f893e1a8406680010012274c0088531065e0a8c30f85e10fae1b44237855d061e18fca0e432f8dd60bac1118165065e12ba350d08f1ad5127e38680090d420aac14f82a9211e033424f86270bfa1fcc2b893da893f066424f8e3703e91c3600486a107470aacac4829f07451b46295867713a6096435bd43321451a8600480010d420332257cd59095e3962350cd6b0d0b0674a54467b8f2a09b2331c9a9124a28f45c88a408427035c25e411d9abe40c46be40fb883a107c70440cd819a423c004811d042640f415580e5061e03ea13dca210ade289207dc1f51eaa227444d40cd8426002413d80cd01f6)) (q (ReplayFast.packedGroup 6 0x9423c80008153073c0544213a81231cc4f082dd144504ce03880e58d0e4b92024d3af08e500a6024874f03aa1c2406383e3079d0096000837d0a8a14fc2d083f104d6008401480e503e240f47f281f9212a003498e829f08e64ebc133837f02660c44182837907b2009484d83e50396073c1c5878b0e061f9416b402584d6084c29981df004a0e2c560838911e2410a012c26b20a20d44163802484270fc4135832705c2077c10982450946472c3d18be2848b0b841358245090d084e13582c70e5a4144109424584d6077c34182790ede1bbc1a8838b08a209145e6883116710d462d0826b004241444468024864f0c9c1a887a329e2128c307840b17e21dbc2238abb2aaa282a223c7930dde15cc122923113410b5e16b8499088e077c5f88a61188a2caa223c9cb188a266216bc2d705c20b545418ba9088e311216bc49f05ae364450489af13ae477c522449f9402267c48c8b950162172224cc76d09321d8c5928b6d15ed12663b6876f0ec61b0c52990f115e253bc4a644879576265c3e18bb888a329ac55388611279111e3b786c30eda1d8c8d78bb5209253bc4c8440b83c2076c48943519b2226bc526840b12550c9e4d18a25123e46d450d40e5805200042a285a108e64ebc140830f06220c141938b7f09a604743d194ab160e55140724281850231a463a43278a8a16841878311060a2dfc08e837907b104762ed85ae80530004239842d064e3f94014903d298e42542a281f906fa16841b5826b06fe4c74188813306f2226c1ec8723144e145419d872f0d1a0d4408e43798a8a09ac010837909a6236c3024327800216841358021064e1b2418883130ca617c42398c15027610dca55865f2122270458d84a3147d0c9e133800106fa151429f85a107e209ac010847316fe10b4a5584470c721144373850d0c0a13342da863b2a4e42443a3832688a324045bf826b08a20f941cb87d101922c141878307090d114631c8901000211cc2168451060e0c3c0d98b05090e0f3c2ae8437064d121e86b80e488a31404055800104d64b2c29984510aba1f4421e8437115a1c240b98c2a88a309ac010857f0de2121a223c90f22c206b492688d907ca10f417d800b0e1110fea4d8f368817477451643f1889a00021efd2ab08be117451143bb9a1e0a6c66543a38b5a4a4a140c28118e90de629f854504d6008436486f1099d0d967e7821102aa2f843284189802e06220f3c2e903ce078a1a8c351016a02cc49c4351952e02c44c142ed85ae27ca171d251060a406a156c4d91831098e1b283ba8457197426941ad85fa11ba0d4c52f118d067e7288d5104763a42085c22b04c503ee17e809388de19e42c840838b1e3fc407494d480971abc0ea401b87d6039c8a4400981f637ec2108f388003067c847809301060004004851d009607ac0ce8531003603c42a782e30ba60de42f085dd0c3e403c15182ad14ba0bb4187810b0932127ca198265035210fca31853283531e944d58e94809700040cf908f009624ca062c6790a19012e049804b11c656240cf908f00120c3c18286270d1e17e4062404b8002067c84783510a3a024c0418009050e17848078451055a4bec1b5830f0096502c07681ad03523eaa0d6c1ed03590d461ef94ac835b14742ee84570f1e4bea062c5db0189067e00481ad033a024c000819f074603c20cfc009035a067429881eb0126020c17185e10bc6187c3eb854f0aba0c3c0cf85670c7e156c24342e38c2618f200dd017207a006a0d6c0930c1a020c00080091e9206b47f290950a3e0aac14f80292b123df4171836b0c810b8e386835105c634546698d2d1a02111c14942e385c63b1470794b91e2d0b8e1438511088e1da439b871d05d20b8c0ae8dd9056a37d21a8c3f1044234546698d2d06a234021f8cec51bb23b6c75783518a2210a43c841ad800224cc00480010106024c7a4903d035a0dac628840b07e234ac11c8cfb0b564c0c99a825509aa0bd41a843f18012020c04980011e9240f40d6840b06d631441ef8287005e238411c94a107e23bcc36a8ec526064cd436f8055048e0bd410382b51e2d0fc6143903d07be1c1c36c87190db61a7c1b58c5104720fc40768ecf1df64a24272809d18363872272d03d018202e42ed82bd23a6241c11943f18c1a0a1c187830505d223d499a887a835b0f7c14381ad19ce34ac68a844724f506b614381ad1cf23dec762851304720154a528ef324ce03b404e930f1c1d06b61ef82871d12146493d83af088e3b64a5383f101da21fc0d680c8888f0ebc1888c94881740f49d943bba75e0d849ad853705950e2605a80b3125d06a62b784fd0f4a272a049c0830aa613fc000893301060e2428e90d10aa60daca9e800100120a1c0d4809301da102c22386068127000404980088713020c2a9836b00020024143838901e2067433183df077603b427286851a563b647bd8519294d1a1611e85131982529c6b244e599ce39e474b8d531c8214441e093a8877703c4143826d048e0c3c1888305213e0eec272927b1ef608f46c744e58776339c73c8e971aa6390464a84e507ae02c42518a5f2262298a331ce6d283e3ccca56927a8713020c2a9836b2a7a00040048287071203b42238e890ab6181e7d584fd84723a9ca528cfa888f099498143898012000404181a90aa60dac143840b088e) (ReplayFast.packedGroup 6 0x54f41d6801d080200ec181826b2a7a54e48df92d1099211f408084430dce147c267831102390c0e26483030e060e742449535088a182c2214703869204041e94303869204041e9936b0e061324261847d027200ec07f826b073a0e6c247820503aa09948b094cb08de1d34305868f10b20ac4181460b84d6154c40095390c151d3626a83a28c17021c305470389920d24080848d07a513261a4810107b111f61a4810107b21324132913326d60404183803b069209ac187847d0e061d349d787c702391d36132810102720d24183847d22664dac07887a512011a16471942488fb427c1e9413988fa010407f810d061e04e219bc3af07a61bbc8b08685106e1bac19b872f0e661d343c18785057208743c393211daa08f46b147879aba3ac411d8ea08f0b12bc427819e8d7b4e6c62883ac88fb0d2407f810108fa06c41ec403b869203fc080826b07b61e541f5946928de4d8489986770a56161c3c3836b070e021c04286e10f36146ca1286bd007611f491d952b111d1af62df87d7290a00443f4885f10d24e7c42b403b8cee1b8435e8fe30076009c0f680110fd2210c41f82d107b21e1422494b4807719dc1d780230236187401d9161048a1e9620c86eb0f4a058420f81f48f4b101c3d28dcd047636f23d2c21d047a3772203cd311a8208e46974339989a2da201dc4070f4a1eac3d38339006600ec6bd47a79c763ad475c87a71d551eae6f68dbf1c0237f46fd932121960cfa19cc3391cca3cac7988f0b0f4f10bc1478b7886730ce4397868d0e9a0d4c7868f3d1cce208c22a92448f4b360c7998e031d763cfc0198c4b06711e6e3ca913301fe0fac33b80870dc2021435e838704d6313ca9c8e530c3a009c08682b112060a047a4479185b647e23c5d1611ad51e1e08080ff07d609aca249361057a35aa3c2ce6d1b0608dc774477f8dbe1f121dec3bd25610d2e18c80d506951d8e04880008ec309440ce901a8ebf3f3c46281c901011d6606085da8eaf19ac9bf474789562dea2b6c2fd0ada11ba398ce8d1f6608f46d4472daa7e4eda13dc26b114209ac13d47238872229238bc55d07f11c5631287088e23108c70f470d847a3b42384c80123211c0e2b0929a880f101c7a84275856a09d237dd0911ba6087464544879926121a377c8eb20e11b461c194da80d707ac03580268d7f3bfc11c8e8c8d5f5184a1c45cf8c4a154a277c4ef0b9d112e373844a8d430dbc70b46638d4212dc33146a190822dba34dc03124e90cd641e83348d0b20dc078836d0dd519d611b82390fb9198e25c8a7c8c9f08e46ba46458d06138a320c3af09a518fe25487e68b0b353c6d4829b1a7113963178bb2830f3094338818689b31614689421b89b2086a253c5ff015112963f69445094e2e2a1acc35916ce12cc5b74359896212dc5c0425d84ba222203fc69f000a01fa15bc4a509c9043e16f82b68217043ca9740e781ce0d62071c0e3021509862af82608c7b008413588de8c77008413588f686b713cc1ad463988ca226230bc1eb10f1183e55a92b886030af4180416785c2059a303cd3f1b6e105c6d54605857a11ba024c049246a2f42164cfcb1e7102a605482c886030c04237460382c2059466745f9816624c2130c2612825140e28189e48bc713ec301943282b708840ad45d380e2453a205c1df081502960e580a507cd09fe25c893084fb09fc13e869a8b5f371474384171d1915fe0d18204809710e421b804a86c74d041b14567955a2f9a2adcb2b097629821dacd39076a38622a7c6870c2d0bbe21682ee834b069404c453b886a0ffa299c1190e9113f62bc8577158506960d281d489d739d4760821f1a21127e275849f09f913fe2da90ac89fb39dc73f44eb9d3a3a3c73d44e5970212a45bd44a5894a12cc5c544d1941e2bec038897c899b39fc68b821f1d9112f684294e2893f108c2068e92893300dc6a744878f2a3f3c139445182aa182402591fe8603158c18086750e91111ea7b8b0687ef078425e43f184ee0fdc28643e3814220621dfc2391bc90e26007938086ff221c6ce41c7961a1a844de416b8df61bfc35d81c702d605cc88e43519a4a0c9e2098d1c845f10dc403411d8502240205dcc49120100a6135802101161dea012c0250002152419380250b4209ac01080010c46022c2378267045e04740a08d6b06a200942d0826b00420004311808b023a20242a480bb0c9e05042378267045e150c29e86f10c4a4e0c0d981a700524a3423887ff085a1e640fa837f0a7601cc275437f9e06318403b83be86a300942d0826b00420004311808b023a150c29e84d7062d047605d80250b4209ac01080010c4611bc2a1853d0de2135c312830f023a0d447f29095001e2d7426887a30ffe1e645838b9905aa07d21bcc1e104f10d460128001023a168413580210c46022c2378267045e35aa05dc0250002152405d8327a75e11c205dc0250b4209ac01080010c46022c2378267045e0c9c0a08901004a168413580210002188c04583270282099c2a1853d08de1bc426b8625062e4e0c0d981a7160a00a494687ff212252ac58340298c4611bc2a485430a7a09ac01080c301760f3c431855d0d7e16d423886450052549a193c267004a1684000862308de047417e8a1e823b0c3c2d0862304d600840458625207a047216bc71706a5091662480f0804b))) (q (q (ReplayFast.packedGroup 6 0x2cf41898b410ade050473847e78f960994534813b0f96099459681f502422b1416d8dfe8fcb15bc88947cb84d60994188830f167a2d045348305166615bc011881d0001053e2fe858f20820d5c7f8814f100e54d2148c407047608f46de428f917e0a44711828f1e410a4614887ca8fa305d417843c19ac20f04768445188a211ca072c935153e039454a44e78f7600920f6c1ed09cd183e30784ab096a12ec5fb4425884a1f423f1c1dd22a9180e30194628fc3075c9e340298b4200a23abc757224d1f7e0c787df143a31fc4f047df8242048c5b3464da1de1932287c4350a1d0ef620e841f1c450ec61de8f9707623eba130c79522c2098200dc5830f2a006a3eec36b09911f5e03680008fa3108c71147c584a20bf424882ac8f8302c452f47bd897e0e5495a47b983ea266409389b48bab1b643c185d480ff145c14d807e801f0f1c00747b58bea153a35bc5310d6d1eae146923c8f4f017c01190ce8f0f0e0c377475184d6271a39cc45317e1022601180888e230dac04846a18d42333a191c7111c1504a619181288d0306f43b786c3231d0efe71083bf1b8900b63c38dc5005a338a112d3990ee21e7423386870e7617d41128f9e8c574ce42b786810c5519d658e8aef158a445c58c44f798e219d425784f704761f7a2cdc6090b35003e61f8739001a003c610407f8072214c925807f0db50016925800500f1142636c87830db600e414d85a70ea2175200fc01f0a110d6e280835a8923072c24847a5aa9a29ea3cdc4b30f351bd603186f486730cc419c425d80c609722ddc023181d162601185ba81c71624071436583d60d923bcc1eb10ed0d3e28d834e8813102485140a9a85202a2117c22f11a5142600a884486b714241ad46cb8eda1bdc3bc831d0d96093c0a191748f37077c22f82788c0f181c3cd8e23082236ba3cdc40f084e34ea3c7cdcb0f1e373c2088e928f1f103c2138dc6838b1a040e24303861e0c0a35fc6bf1f651e1e0178039199d1e1611c8eee8ed348e4390474d92ba02c4537469386de0ee434987688e530e0c00047038fd60002373c10101211b161448f2087cf452401242c79eea0b1a1f2d07d000105460a882c485930f941648f5c87cb0f947a984131e690f967e5840f1e610d56868953d06a909861f2826107cd12460e4849087eb0a1c1fa46bd8d7a503c52746bd824250f2357c72922ad07162bc856f038919ce0eb94348cbb22541f146578c5e1a0c2548af90d8917562d385d48c1701b49ba446381aa1a1c231807521f9110e37384428c0b146c93b45fb853210122f0c517005e0a5c11181e28b17008c1c094ce8b0f008c1c080908ac3147c650455f80464002295d08f004914161c180508993008c04840ff81fe075224ec03f272e1a4223ec3ab003a1ffa22bc6570bc2111633c854c818b195c2d680c4888309ac2c08401812200921d9cee510663d021d2c51d10190e7699a839c873f07d45ea8bc917ae260c2208b06873b028c0da435f8a2e0a5c92b81e2866f36146db82971aa907660ec80b122090c0e182818c838707847e841af82021f6209cd30d000102ee34187e10176488a08ec773038244a207dd171017707040de81c302b10296344911b1875021e34387b4810b1a249d3403b835e176a011c02307024dec620835f04d63b5c628803a804f23b45dd4023a6d6008c080890e804702ec013810104d6008c042953d042609949b583b307be03c2042c085004e008c05d80870f8e1fca043c0bb010a238ca8e9589004e0d2407f8265010e17f42ff81391ff612444859441060e0c2408d8b5526fa3e4a043c0bb0c4e0216132851b004e008c1358085042615341888afe810b44cc28d802700461f0405d80ff04d6187c08e80fb07d651a440b86730a56161ca1c85b10636021c0429535014a1274436801d075503ee18180bb0a36009c01187c101fe09ac1ce881701f60cda1cec5b12a6a1fca19bd36b020235aa08ec0bb0046009c1a4810104d6047419b85610cba1fcca9a889d061e4a6a07dc61f08ae03ea19bc11d0607009c01187c104d6158418184d50272115c3c7939b2a9904e605d810102710c0e05d810104d6532c2af8139a6d603c208ec61f0176009c01187c101fe04041f594690b16112481a91610fe603c2011c0bb004e0d2407f81010f46414461a811d0a36099489981390c3e112418183eb18f214ac2c3831b22c2008a18dd429058e16cc286402381fe08142c3852b0692040443687f900461f5c81a87a48607187c13583a50127157404941398a3609ac40095390a9a509440b852d074a11ba08ec265069202ec0808c350f46009c09c89ed023a0a02122d52b120504e6080834920a202ec01388e32a3a3fec9b58d6a823b0c3c18884d2822f474c30240bb84d60e1c628936b00774e6c0808265046235aa013c02704d60e1c2a9939b00760d240808c8f0fd609943574027869204041e9803b06064b44080936b022e2c549b5803b060611141ce84c908fa09ac2a38541004e0e7c2fd8c670a8e1002013c03b06060e740428445010e4b4409c834901fe04049ab83ad0f72009c26a87bd02360464046910d0636091405d8c2f066d045e01d8303073a132423e811702391116282801f0759045e2a380812a6a045c80e85fd04d61006267868511850e7613586bc823b00ec181826b1002) (ReplayFast.packedGroup 6 0x401187d912010256298828f00ce0d3c28f87bb1fca40f484790d102aa0b0c8a4800d0f2a0964312840f1bfe05340e7853103d61fac09784d70de2218c6478097099602521a7c067069d103e0339095069f4aa4333428f86fa10ea0a6c53100ce086415f9149050e09641a7814d02820a3a1a7c53103d60d3c60a414d8a62019c10c814d050e409c033914904a20a1c7ee890085930b24231849e8323068c0ea40f3836e06f40df807301e606440b4440782121aca1d5c7eb09150dee31183aa85230a442038dcd046e37a2180c3e3060105f623782f90ef503fe2078fbb084e38a2030cf1b088d01169ac804500c205f407f837a88cf0a849c44463852e1b121c2c3850e51116e36f87012522475a134c45b043a397c73a8e8d04d2371222dcead1d8237541348ed2863f0c7c33f445987a64144043440186921b4400043bb807e040446b428385ea4cd404e850104a60a0a1b4c52f08b10d2e30f855d0a110b1e163865907750b1e66f935d19890b161be860480d7011c086806a849f40641b48537058d093632286830c9900a6187802882a33b3c10e8e8881d709ac2a2851d0801022e7d28fad082e3872014c02905020c1c133808b059e44cc51884730001022e014814104ce0c1c14083130b42179c1358021275e022c0a891c90bc60b140e480eb042a157c815815306924aec2f58c5b01e213dc281421580020e0c01240eb84d611da045c30704d616dc3bd8283003a005c3e980eb00021fb423b40298b4214f4100826b0042022c2a1846f0de20c3c314854901221d8c0a0862504ce085401290c1005250cc950809129522af44da8ad512822b3456581dd028a05ec1a540298b4209ac010808b1012116c014420184d6152404885a10ce21c0a0a1c4b3143903960ba82290499021e4d1814301ca2a64127826b126a021c52b40e581ca2a340a18201126a09ac54e880b1022268a100c14310160394546814303c21d5c2318a9c81cb093c10089350286183452b89a308ce01c4072858306ae5384ab58a670afa29fc30491ff08de124c23e457d85c217d4a9b8145040640b2127c9a3153a080449a814302b2295a100c14304d62a744d1860d04024e643b8879d14ae19ac80342019346050c3c687752731050e4d1814314fe05140ef8201153a1a2454f824f04ca295c53382d50af2170c1018a8d00460004226846d153217dc90a94890e2608a43ba8a8509be0c24292424f934624d440c8201153a268c0a18a7f028a1a2452b82d50ba5050e54f85ff2922050caca80010272008c95d907d022e03c20a1ca9f0bfe093c16581432922080454e89a303be4f743b987890ee21aec52b857d14ce099449a80710bda1e44550831114e115f61008a9d0d124112127d49104022a744d181df27ba1dcc3c48689049e24d4132904514cd093ea488201153a268c0ef93dd0ee61aa452b8a9f0bfe1a244128071210a40fc07a8a67152a02ac2c782110bda2a8426b82510abe147c175420193462a7c2a48a9f14ae080454a858304d624d40f08825151a11941278645154220543b1424f849e09ac49a87730d52208c07c42018402295c127c26b126a01c44d1420193462a7c135893503c240fc35186f714ae1dac53f85ff0d4e1aec06b826714ce15f41279167040208a49d782cb150a2a640a1830508aa1e44538476b84d624d43b5881c9047035440ec26714cd206622f8a96902b04c43f5466b8cd62a7c17084670c35204e99c907f240117b62f68a9c9023077c3ab480b93460b8452b446383c2099c52b846314cd201e9b580008ffb0ffc9d79032841b14a410647f1a9c209b23dcc76d0ee61c7c354922d05e510e621c84708cdb2b442b88ad688131af43dc4215842a10244b44371997e0dc46ca44118a2e01e21d5c46f0de20eaa207c40f0822388a32cc29511f9177e16181d48b1b15b43bd801d04a604620acc1e10d0e01c423382e123de47ac8b8866d038206f40ac42a3810609b20f7c5b3054646442ef87f10cb216cc0f784d50c3e194c2c687fb80021fe6011826c8fe316cc151956e84a7094c1164679858214e410c80170e9119467ec94e28b6b0404000417f801a05fa2b6c2552885154601180008a1b196423743fb87fa48fc1fd447788ee1d8a284c51b0b5a1432245c6790aa110de2da84ff217a10dc245846e89eb145c2844037806e144494e4179856a0a240bc42ed8a920f7a0a9d2bb0459036e06d82e105d9036e0a98a22817b008c00080db017a09948519375061e0a040a086230ada274a06dc0bd04d60994000810320e64dd489d80db0a42052492c953d09ea0c3c1d49051042502f632880bd018209ac7f2830f06263c0c3f482db04f51fa6a1f8b6b0ae62e3a328c0b7017a030407e8011272631dc328826511891f9e28d86250a9903ee3f889d101f604dc3f487e7158a0b546008b308fd32d043f887f90fd229a23fcc9d1061e2cb416d8ac48fd327443e5895722ba1dcc35487e88fe31fc43e58b3512ae274403980911a1105be03981dd0ee21dcc35d86a902de07043f147f181f61f2cace40fb81f627423f6c37d0706006c1c3802481f71f2c4ab87ed0ee21aec07d807115891fb69cc8b3e81f71fb459f87cb12ae1a1c23380fb23f11fb64e88b3f05c22b123f4c52715891f9e13687cb83ea1f2c1328b2d158a1f9c0f982db04d6)) (q (ReplayFast.packedGroup 6 0x552416b4043807e022402d802325761f4c021851b0abe162c0108347100254f41b983df284a1c2440b85e507da14b41d48457182649fc7c9415182a20252021c043007e144c0444043804600fc2af82ad04f20f6c021858b068e4dac1588119059656548df8bd3073d0b2e18282b127e21d242798684855b072c4074279807e162c011867b00862f2c1878311010e135c5e74043a06a157c1a3802302864bc46178b6708be554a01fc143008600fc020890f04f205847108d39047a371213cc55f008600fc49941d7921a39a20a8c151011200fc0218da31d120874767823d046e4aa477e415180be4dac0a841bda11e0f4a0b8c9c7037a09e456b8b190f361dbc3618171129e18140eb8af3060e297a13cc1bd138e2c640b8894f061e297c3cd905b03af13040589400837b2ca41898a5f163212d49dc8171129e0c2457987c1238905ce25d83f682e3191452f8601165212ec2bd81710d861dbc3a8864514be075c3008b2904f211342a841718c8a0c1430a8ad704ca1d4452f81d70c022ca48e7848502e206f40b98b210156190ca3f82ad010a4ee462294310ee20b4435d8ae502d217fc30582ca8af7099456386011652191452f875115e605d48ad87270d8e15ec58c4645860e1804579830f15ae2ca43a88b190c0b17348dd46018ea2077c1888ad716324ee41898a5f096a0c24579942d09be05d436086610e3e455c1328ac68bf3002c00a820f0dc117de28d871508ae178a2f6d0b9000115fe02080890afe3f122f5c04125d9179e257823d0c9d155e662842919d50d6e1a1835b0aad178e3128aff0fcd175608891e489bf077c26f905b1851174e2af809484830b643f040c38bfa50aa04bc0970186090200ec01d001a008c34a45c7a6d6170e847802510de3f922dcc4090521160e2c183131e3516de0df921c8b070ebc5d2457d872a1ba22adc5e91e41118e1be847888a7114c8fb90d50e7111162318445095e0a343be4447906a111c11c823d1ae5150ea3a93c888b7041c15a845a83cb0eec000412983ca04a229ec10120f9007e006801e86b718041ad42538a921322050c0a104a50b1629782c48a6f147c8684365839e1c8a034c06906c90d56a9c835483a310740e844418882154a05bc0b70ef1031628d80c48097012c453417d90920b040be45138afe0262222c7cd08c611146ac440f816226142b78986848302c44af40c3816a025a042c0c3010a156c5958a6104822c9c135895107ef0fdc8ae81bf0f7e1dba120c0851656030c26b8a6081cb02c456c9115230d021618480e5010a030c53081db15ea05d458d84b513921f5409190da840b4f9482d878081cb09ac4a880c314c2076c05880e5161a12e43ea84dd0ee61aa4133915f1591039613589510186298405882411626461c35180d706122bd40728204848309ac4a882671592103c59186370481103e0618a610162076c8af86a50d8632aa061c0c3161a0c1c1898af516561a0c2b984b724621ec43ba89c903be142219bc1e12299030e2898b2704d625441898267060e0c3c0f08b2b15922bd40568229066e02ac06188d903ee457c351871f0eb6501219bc513164e0c4c1838af5061e02b41338ac9045214dc135895103c22cac207862f036a425458d85e9146612cc4598337047a3a7229bcb2b098a2c8c5198656881f18bc0b9818322ae2c8c20787268a27144c1898b2a8a2714dc564826512a215bc28991648a6f445c1838af48a2712cc58d45098d063da2102c267159106ee25a8cdb0d0213720a5c2050111050e0dd8a25028606ec512814b14421424898891e8a1309942848087037628940a58a21139e445c1838a028a1306ec512814b1442135e0ed84bb0ade1f94334954e847f021c09d84d683770c444f089bd06120c4c5018087037602ac058891f04ca273c1148141047e1256116870f001a00540449374847f021c0f987df1b7a008c7e2914913a506ee1898087061206ec13280c90282021c4f089bd03e61f7c09d8d2e8377280c0ba89e1137a07cc4e78229047e1bcc37686c70dee1c7c0728e27100a06ec50d8195140a0a2c72481f71ad1052e135891f0a1227840a583090626280c04380b104ce273c4de80d5045207cc07286ed047d052e24a8a250a260c1c50181430c5e09ac48f81e10a1227848dc85c71446052c137827113e6099caaf414b84d6247c0f0868309be1db438f94050452052a289ca25010e47c4622876f0d861a0c135891f016253bc0df87688a1309ac48f849506220c3c1828a25010e2214501449585da1252281c057245513ee1c2834489ef0bac480815d0521135e3ef8dfe8997404c8e94499870e0852249c5170a263eca23ecec129023d8223bc34d07c228ba223cdb5046e3c12222c28d1a8d10ee188813a867314fc60b40098012025201ac5a10a1100ce019803d006a3632019c4991ce900ae19c8033069200aa019cc4d1a9600cc6e040e58dee1c7c07244278a3e11120b7c46502de4f32207c77524350d862ea8852851f145c14b8611248217820d2d24909f60a3c92380650349005e297843506fa491c1b08017215213cc2dc92872a421faa1a7c625070611e2161c52f051d07ae28f910a829b008c85f40198016006400b80cb0d2904be381953c812f17e40434095900e23fc3eb83bb1a15019e0338285012a201c03381c92552) (ReplayFast.packedGroup 6 0x1cc547863314b611bc0388c6103e615d4113859c80e71a240fa80dd02dd013605d85fd03ea01344668a3120321134236826304de538c3b8876d0ee61aec38f86a900e605d43e886290cd211bc2c780fb01aa1b2a039cb511756048403980f303b101360fa804d16a22e4c0a2914715dd013605d81f502ea0134090810f03b201c4570410f83ea04841688dfe809b1a240ba8319168a05140588ea5223e1b3c07d8b5b01ae53845b84027808a24e4013898f09ae02ea013c0450622258c0138c61129101160228949008a0c3c4b180bb18c20c4c4c7830f02825402022c1f50042043c05d804d00e20c3c189816b094605fc25b8013030a15bc03880bb0d120774022811d0d5a40fa08ecbe5023a2dc2022c0211a4609b497883bb0f2a01141ec418580421fc42a3854107220fc431f417f83ea01c405d868917023184ab68bf308da0e445f5814f04d905ae038868921fe1d2c3b890850382035c35d80fb22622e045f587910b1e170463d404d83ea077418783070626013208dc38b08fd013605d868915de2c7433a83190c5e15bc89891fb0946018458b913f162215dc23f8851230601342aa838b089a1064055834d0be205fc1eb83430c39043e08780bb06261a240fa830f03ba2c740a88ad315f615bc0b7811b08ca0a649ea86690499043e05d83130d120c3c0fa8071021e061405d830f02d62d6a0c2c1f5061e1a240b7837505aa31841a683070ec62d14518847082d731848a081f3044d043e5c08bc518c205ba06ecc6114b5036689b9139071611fc55140bb8176036408780dd131602ec0b98aae821f0c445fd40bb946a0c3c5be831317f61a0c0878bc101ba262c2e2807301761db43b9811b05161c7c35483070fc616dc5d8410f946a05ac5f480dd1316077431d817100e240fc354877327322fe4187810f089a4f6c18987c713ee4a6c2a380010b624f44221410f81ba262c038810f25c905ae0b5830f16f905ae1898bfb0d06037413680dd131653840b88bef00e20476630956c823707842e2811d0c71043e341831317f5039e34184b70ec9037606e80e7017a05c2073c0e717f24e9406e8313146a077c03b801317f61cb425b944b09ca1dbc5d88793060a19545be40e781ba01dc3e58247061e039c2ff8313060e1bf439694971761039e0b880dd061e2df43e58ba101ce2fec08783071761043e138824a81cf0c4c06ec10f155e01dc00987cb01ce2df41888bfb0e5a0372087caaf00ee004c2a8844d0f96043c5d8830502ad043e114955527ca05d4330876681bb0a74114915b0416090a06cc17116fa04ec06c407780ee05c406e8c6106222df206ec07706260c440ab40d9919e31846ff407797f61f2c03b8b7d01b203741878aaf060a311435c8bb081b32fec06c8bf50c5a008c03b8b7d0f960c3c0008aaf089a0c1462281770d5e2ec203bca3503be0a1c03b80d917ea18b42548171021e31845fc811b02af04ec4678dfe8237008c9998be901b22fd451a87cb00020c1c2368bb117de05ec0a383b680ef2f0406e811b155e030414387cb048e28d40b88307017a01dc0f98bb1092a08a4724903519ed046e51a943101cf31840b840dd946a11945e040d981ba28d43e5863b27b605c406c84c509862abc5fd8c450eda1c7c8ad8bb101ce2fa41528b7d18c250c2073c18b0b12008c25f839501c24d0415e818501ce2e340ab40d982e228d40ef80dd27b616245f781470f96091c011863b0f4a30145d880d917d21ef41ca80e120e6046c0738a4681b31f2c18e8a3501b2389c37f8673155e030405e816a81bb09dc2be8be901ba13142618aaf17f609e4152c2a50f950a761828bb084f32fec5578a3500462df4a3f8bf9040711b400040dd8c760374557827917d21f2c12382a70276233c14e844d274a05c4a238ba10ebe080c6ed42a78f960c445fd82a5860a1ecc5d8429d955e28d45be813b119e38b42368bf90d0e51fc26f8bfb06122ec213bc0230c76128c06e8aaf09762fec3e483110e2a000206ec5bb01821eb413b8589039e03741ec835b18221c941a08377089509e61ab839523490916965947084030ef4aa941c58f1e08f430341c38042080414e419784a60002013c13b10ce37fa009cb07038a2eec009826b04ce13ec4c180fb00ea03540e186a30d521bdc3b98143012217140128665032d004e5ea81c517761a2458382450286318401381df0b8a2d9c8f7876f061e0c443348793010e004c5ec424582862c1c0e28bbb00ee09144c180231a1109160e280ed01222c1c5dd80771a1107160e28b0718c207cc0a18245130601c41438d09206a39a2122cb07038a318413582451e9a0c4c3964245850e08fa0e2cb6706222d9c5ec824517aa07144c18b91061e021a0e2cbd517b21f2c1878525038a0c145d74245960e099c07d826b130603540a1807117b22d9c18780870a4a0bb42f78fd906f10546268815100ee01d44914151929201cc4e0408190e6476202fc7851ebd010e29182a5259100fe1538587007e008c1a390510086314480a805e80870d1c01f90510046010c28092bb00bf19ec1d44043868e010c01f905100be151c2a090c51ad5017e01f8347070e30d43d19051004654f495d9363048a0ea2021c387100d00fe01f808900be0174011809106d6157c2c5806d008602043f98f871d9e054458589470722)))) (q (q (q (ReplayFast.packedGroup 6 0x9b4118930300390316a7d8230811b3a3469282231e9d00be0758ef1005e031473a8f71047a363421985ab0fd602342da90c2811b034478a80eb1de2031473a8f71047a3634219802f0b561fac797860d006a3dcc705808d0f2d034606280eb1de200d401787c51ee239d411e8d8d086603447978ec1043a3dcc14b860d0a2e0bd4141925305423dac1b08e0a81a316ac347402f806a3dcc068802f1eda3cbc0758ef1018a39d414b8611043a02b40ce8ec0805f157c01740d1805e021401a8f731e5e18442af8f6c805f031401a8f73005e13e4297853109d60344797402f805e009407587c51de100be0758ef1018a1534278819909d6153427880ef048e34440758ef103323b0402a84f3018a39d401a8f731e5e00bc14b85e11eda1b5436c861102ca1b7c38c82e70da608241598f1509d20a3c233808c81df3dc40758ef1018a39d4981823d1b1900be6888f2f005e154a068cec11a22031473a85e10daa1b7c7b880eb1de23d8406883b9048e4ffa017c0c51cea00d47b985e10db61a7c36a86df005e0dac1be80851ec2206c23e40eb9ee2031411c8e74818b03bc0e68f1501d603b4797931d1ee6031476082b510421c1434f928926d63442062c1cd207a03ac062814d26ea14dc77a90e481df425470540eba07a3634062826d1fca05049b5800d060a3dc411d8ef104aa08cc8e9812e818b40f47b88d8d04763bc43b0936b0a5502be0b68e70813b0a541448df6812b0ac41829252811b554c1008f730842382a044c08d004d0206a5b83a0802b0054006808880b73d347348667047a02746c0403580b603aca9c803500b60134000803f00464aec075851b0a9a14bc2968553070a54f4a129539018a02bc1e7405d8d1215e42ce913d23dd016e02685a101f2025413580ef00024aec02e802923b216b4010833900b60e6c96683d880bb0134403826b004216842d680ef067203e4000809500b615941dd890080b709ac95d83cf07a640ac02e805b0101025607d80f9023a414402680eb100e025448780db038d025602680fb01f2047482880ef00020e0407591bf021e04845ee8094824309ac95d821304ce120a087c04d100e043a08ec04d100e09ac01085a10b5a03bc19c8565021f35ac07dc04d000209ac0e940f9870a03be135804d0ec503ae026819701d603ba079c4fd23dd03be02687fa81d7013406c80eb0c3e17e407980ef009a00fc00040f3809a40ac00040ef870a15041e98247026e187c28d834b0aba096418d40eb8a36034c9e88795007e0d2402685510fa64aec30f83bb191e0f641e984d50aba112412d8afd10d90366264800081a7013400040358a362bfc94a80350a99019e2bb9057228501361a7953106fa019c02686250a3603642fb87e70bc614b41e783d9013e034a06cd5310c4a16841d18067004214fc01a863501b2166c23940d98abe00941338c0281a7008405786c90ca502bea12953d04da1e5460983ac80cf09ac162804d0c4a146c03383830bee1f9ca12953d07b20f3c296951d01720eb46098afe80cf09ac2e7404daa62013405780670dad02be115804c80cf01342fb853f01b2008431284c701a5013602685e30a7e013406c80210c4a034a026c0d900ce00841c1804d0f4614fc0648315015e00d206ec8e71a450366135804d070e0df41c186250a364344a12953d0bee54743d190531a360ec481d8eb30b063dba026c0d90c4a01341888212809b0364312851b01ba09ac02640dd81b20e1c1c1831300ce009413385c301921f1448040d98c4a178c2c9853f0c7a034e94a803481a352a46888e751d823c5401782b505121dfc23e40af8c4a4662033c6250a3601363f3852d284a1432022c0450a6209ac1b580670dea01349e084750ec5019e13581c2809b0114135804d00ce01ce965828480cf0754184804506d6160428f94fb06ba35aa026c0450a6209ac1b581c329f6160437a830d0eee013463b851f1ad501360148066808b09ac010836b008a168440a8478808b0004022836b04d61272022c26b00421684022813104a61c0a022c0eb06d6122c32d804507b20d24000836b08f101161b5844106d60d12013c04d008a01cc013844d0f8e1d8c1f285dd027207b46b5402780e602ec022802701a21a24a7187730d524b9407a80b1015e2a8a068c06d04060542057c0bb004e538c3b986a903ea01140268073015e03ec07a80b114b6538454794ed06e902be2fe857901aa55242269485258e0e3c038856680e7009c02280bb015e03ec0398689134e12f2057c04d004e02ec344828703ea01142058073105620b452d8aab134e01c40a394e32ada4b943b8876d0ee60b5455186bb0e3e1aa4540858f02d203e407a83050d1e06fc06880d3015e2a24314868b020e0bc2039c02701762e240268027008a07d405d83111722159c63d86510a4d013601381f5008a02ec026807314ea2aac4d3814729c61dc435d8a5b00e21e42039c04503ea102c013804d017604ec039812116f21154a7187730d52149c35e4073817607d46ff807308aa10646308b7880e707d4a7187710ede1dcc35d86c30d5201cc058872080e706fc0e0816901de0652026c0bb008a009c01081f50816013418480730d122e440588b89223e2f140bf856680e72acc898856f0946149406c860e809b02ec09d804d062e29d434485fd03ea) (ReplayFast.packedGroup 6 0x44a9e80d1100203ac198851f207a033c14f842718ca0074081807f06aa323c1fc904f01b501ce135826502e2008c01a953d02822004a5580732292148405e8c391f8a341495089ea811f008ca55407fa89a3d32039c05b0462199a01bc101048900ce950808f24c900a60a89550801f003c014803704ce00cc0398d6a806f00a403f803680e70bf401282150002168428e83aa806f009410a94da805300dc007826b0f8a199c014807280ff0eec0194037801e1f146b5403384d61c440078003018a075c01b8349005e099c8998253001e000c03f8611052e0214019821d0781031601b8349005e099c899800f0006174c03f829700661e2c827407f806a003c3984033a4f608740194037869200bc01a906f04a6003c133826b00063a2c74680370e661e0c11d8e4f00fe3a241c39015018901fe7348349005e09ac308841d0f56397c17a815280671c3471f400f84ce171a001c137019e353c0b28113197e03e400180cf1a9e1464198800f00661b6c39a936502620cfc6d1836b06de01141d7904f0f463654161852f28ae06ac26940338006033c6a78519066200cc0f1821f00fe35aa007c113197e16fc0678d4f001e000c198841d0852108c2858da31a7236946c0815f02dd044e6c0855f1b4618440678d4f01f2094c042883904ce44ca07cc0351b5203e400180cf1a9e14641988033001e044c65f817f1b02057c11185e11b2a1b6c91a869f1ac20e9c1b585530c1a079a0bfc0351b52033c6a78165852e3602089c7f901f300d400180cf1a9e03e46d181131b2a0db40b28d39083e310c39b86dd1b52214c41c82511ad5059607c800101f2044c6ca82470f4e368c0678d4f1ac220e4001836d019e353c1dc93950dca10b421787351b42310c8bc841d1b51044e07c8587000103e6089860d02ca05fc65f8003019e353c28c8d81009a36a414b85e10db21e0c00b80f882ff429c69c8d81009a033c6a78295000614641988033001e36a437c81ff1b4105966ca80cf1a9e003c001804d1b5236040af855f197d057e1b785028227044c1be85528227033c6a7800f1b2a154c1b5804d070e36a465f805724563602067d36b197e00d46d480cf1b42000c84a8d390a3e003c0fd880703f2002c9238d9506de0abc14f8d78820f10a428a836f0d3647d2067cd81212a34e414c80030a2a003c3aa8d270c1a0dac089400f800e033c0838da31b0218440b0800f1b51041e0839095019d044e0f59584820f34e42af8cbf02ba3602067c00700060cc46a780330a32360417082df03c61b6c39a81071b46157c6c08cbf02ba34e400180071a9e146419880331b020b8416f81e30db61cd40838da3019e4d9c2c18da502be1b5436f82d90c1a01342858113034a3654a408d6102ca2004725905082cb06941d7801b0052414497b9298819f057c00180071a9e146419880331b020b8416f81e30db61cd40838da30c1a0dac0678cbf02ba0dbc02692871a723654924850a819f000c0038d4f0a320cc40198d8105c20b7c0f186db0e6a041c067415f8006001c6a78519066200cc6c082e105be078c36d8735020e368c621836b0c1a11e2083c46908c2310a03fc7c51ac1001e03f8007019f157c6d1407f800e32fc03f8d8102ba34e46a78d810446000c28c8da3009a36a414b85e10db21e0c0678d7901f214ec6ca836f15d6108ca888da481f336a400183311b42142c97a40cf809a36a42f086d90f06000c28c8331184e1eac211850b1b4a069421b8d9502b635840d8809919ad01fe65f8d8102ba425469c400fa0ea34e2003c137000610746c0816102ca34e465f800f1a9e0a5c3d38839000d003e6c08165197e05842f58d38800f1f748c240039b1a05fc6d180f91a72000c0af8349197d000e0c28d4f02fe368c07c8d39006a36a421080eb1b1a000c30683491cfa32fc1b8807e8007369c07c8d39006a36a407581851a9e214c36d90990b0a05fc6d18421260a041c6bc8003031e001c36c87830daa1d0427a8da11b1a033c32386491b4a003c6cc85bd08f619041924185a11e36320bfc04d1b1a05fc2828d4e82ff36341c184791b1a43040f88da901d634e442985850db20d2465f87190c1a36040ae82e882df06946ca416d8a3a0e0c2658fe90fd6003443a416b9196259a0a8c4290826386a048cf7d07b9002637d816d02fe0024048816b099205440b7821d19de10a4663416f8aae33820a8c16b02a213320b5c223044238f20a8c557029b087467a40918df605b40bf80091bfe0544048814c801305bc6ff816b085200220bfd3af07fe3df20b7c6fb04d202543fe416d8df6154c400816f02fe05b4004c009070e30220bfc6fb02de05b46ff842902d505be9d783ff239242a20b6c095050105ae00483a1070e343a0a8cdff0046053660484290835051e075833100da302c9e44145805e103421184251f4e4924a3941399f0a104c7c64137806a36a2098c031067904be2b886968243197408b40f381e605c208ec0350ddd038633f831f06590196090811d00ca03848524121a14e048416790c10049048608e806504da03a4852411d85860642087c5d1005d03ee29c86f481f300bc077c34921820002075c02f211e00bc1a480eb005e14741338385196d03ae0178349005e03bc075408d806a0232077c51d2292002c7fb800081d700bc84794aa81a3)) (q (ReplayFast.packedGroup 6 0x2341b580611a4200ec9ba806f1a4a0a5c38386d50db61b7c38087350aa604fc306814900f2346402c809908ce33fa03cc26b007603e40118065034a0c9c03d406f8046034a030c01700e602340118001009a00b6039858300460004002807d006201cc02e8005005e015c15c829700b61cc200bc005005e01e41b780730032024c00b803b0bb61d647c4831300c1005e0188057000a008c049807900020134a3985e10daa1c0436f826b06d6154c306813f002e00bc1b7802d00de00f4039801900224dd40a4809908ce3c7204cc1790b520ad41af9117040d024e018802300020064032826b0bb603e4016805702c61134008823d0b321e343ba93dc80fb0dac011826b027e051203dd4bd067d005e002802f00f20dbc01880730032008c00080571d96013403280171da6176c7668297078228ea03cc005005e00c428c80730046000402b80ed00f20134769829715d640bc209805301ba526203cc005005e00c428c803d00e600640118001005a015c00880ed15360154a53807d050e0b442b8869902761b7c03294811f1500c602e802319c601cc00c8001000a00bc076804d1d1a14541328031229248d4290800b00a64e4489d81a1021649cc94b849e806301740118001009a3a34002802f19c600c462b807300ae03b471f805500f2005c9c88e8100fa14a40ad86991cbe1a3417783fe80f301740118ce31c7e0154002802f00020134746851500e6006402b826b01da3204743927306d64e4409f8553058618340a4827508ce397a039c05d004652ac03d8057017a026400cc05d005a015c00c807302ba0342039c05d00ae008c6e28223199d006601680570032024c039401980f200641d7802300020174002802f00ae02e405f8dc5009a215471182b9002e054205fc05d005a00140178057004605746718481085210546928d1d0b62143c1b2843503960d8a05cc02327221a840268481085251ca049c005005e144400c83af04ca0174016805701da0234065815d275202e405f80fd019e375203cc019075e099402e802d000a00bc02b80ed06d6023408e807302ba517c9d480532292375200cc05d005a015c135801900e6325418880790cd90066011826500ba015c05e94ab0032452202ecfe50016017403dc265229101760118001009a09ac28f8369207a4254002802f00ae03b402e8ccf187a385c7118dd50d42526428a822102b64de49398df1076a00a48e8832280bb008c000804d00ae00b40ae8d25207a001401790430526073467f402d805a0174187814080bb008c1328001089a01ec016801102820c1404989d9141608a402e409389ae045203dc02d0622050203cc09310a900b6002802f00ae008c076803500021f3c01680fd00b601ec05e80c11a463a2c7d9811d02be01e47c580530a5e0df4371836680f700d4016805b000a008c13280c52956047491a914900a600641d7807b01a3008ca55801d8f8a007203dc005005e03b40a3807a818b099400889b3136a0c444e59117060a26e2016c023227600b406282650a4252ac0ed8998805b09ac07c802322764dd40008005005e015c00880ed062602f4839867d1396429408e93490ade00b49e593ac818b09ac011913b0002113413290730a4252ac079402d910635aa002c0230002031428e80ef066203ac02b802304d603b41c1804d101a423c016885501b600146718e3f25121a6434e845b0d62397c97d93750a96034404a903281a316bc93e8e86800b0cc4075804d070609ac28e880d211e215406d80d1070609ac28e880d009a0cc407580ed000a3b4c02a849300f10016076851700f2001402980552932105c06ed2471d99036e01180ed199e37146ea8e2300aa1042062d08f04d6015c077851d0046180c1c180db25f6031407c40db870614740ae80d1a5f6008c9a540cf877e4c0c92684f905f6185a065c073004609ac07c934b047a508a060c313018209ea062cdc5047a3882049c1ef066901ce01180dc80b70a1c9848c2e80af015c008826b1e9a15bc02d908f00e600bc01a8553212a05047a7860d1bfe0a1c664405b80460004135866700b60af48e987eb0aa501ce011826b211e15849e44057804634241c2802f006200041be8f3b00ae00d48378f4d06d63d3c63e801101da15bc2b485710676517c397868d00e6024c84a81411d6e37fc143812906a640c466485a50aee1b32039c0730ccd024e1358761207a01fc07c408f804614c437a8102811b008c0468001011e4304667408f9a1202348478ce3052a4d2c00e808f08d62b3a047c385011b008c0468ce304ca348c01780110ae2023c80d8076811b008c6848d23005e00442b8927b050e0232047c28724f6338c15582a9053e34246928ccf052633fa046c1f124f64d2c00e8289050633fa03bcd2319f2007411d81f7000500765148d22802300741358171002235ac039c7c5011d004600e826b02e203ac0088101011a52ac00087c50c4614c433380bd04ca415435b80cb103e0efc2148076803b0994008826b02e203ac19882e3207a03e40118807039a3f9408190730c46557c006807f003a1c5c827814305aa2e6a00ec62304d60f4c6478092802309ac0b8801104ca01cc182830f004654f42a9800101a20df400e94ab1ad64524851853101fa032c0c4946f0b22114200ec26b0aa60994011800106fa) (ReplayFast.packedGroup 6 0x4405781e126a24f740d5877103821aec0b48bc502460494549830f16c9003e00780ca8023003c0084005801e0012044c00f011102ee00780ba807f003c01f4157801e055a0b8c00f02e102d600780b4843b003c467417f801e05fa10dc00f0fd1085e0078536842b003c8254213801e0e9209fc00f027d082e0078c508413003c12f4207801e5122076c00f01d9080e0078a788403003c5a941ff801e281a0fdc00f13a907e60078b7483e3003c51541ef801e2922047c00f011d01be007806e83db003c4f541eb801e28f20f1c00f13f9077600789ac80bf003c02f405d801e017202dc00f00b507660078b8e83af003c55241d3801e290a0e3c00f174d07160078ab88387003c55b41bf801e2daa0c5c00f1495058e0078bb6828b003c5c340f3801e03ca085c0d7231100862988fe50a3e0034010410782c6209c2ef821a81ef093c7e740d982824a82069c47901b101d601a93b4805f03240014017819202cc0014013806a1f24009400986220024226801706120c4c01a8b4d01a6062c5378175295e00bc5ac87c916bd005e188801706120c4c226803500ea023c03e80dd0d12076c0ba955509c647bc040876d0ee619a43e4871f0f120bcc02285990476481203ac313089a078407b8a6d149e29e403a93dd0ee6551c35487890cd203d42cc823b0f7103de0f08313089a00d401780b1020e1dcc35480f501ee01d40df8ad502e2421c3e48ba4820f00d49ee84dd170e128c81240ff838e1baa03bc1c501fe38cc7db84171f8100be05881c280130c440048027806a042c32f4009802e00d4189802701e604ec32d83830fd60df41c38141005e30b412a825900ee002435f8145020e0efa0cec0b10d1206720e8c68708a5061622f8184839b19dc33c41bb87ea4a820c2c1db037502d605a8184829f11b40a741c7852210a400d41c382ee12ac99440cb951602c406541b384b205f204bc0c9012d06ae86694e2812f025c00141a58592004a0d0c4a9226106763db81bf23b5006600c8b0282c31964aae82991b8104e609c836f06a100a6014802e820b00d42af8104828b3e342148e16820b06841a4802f26d636c40ce800f007e0ebc10081050572087407981a503661f740d581d102c2168c2d384c9028a386c6ea838111e642a20d9ced304a21afa0d5c00f033a0d240178201007e0ebc08282b926d6068410e80f3034a0cfc39b871d1b621f7430881d105ca169c1598199221a02b404a8ecc834b3b3c12885d8820b0d24017820103424dac6d8819d001e00fc1d78e8d1b8a3a240b085fb0fba1844082810920ba0cbc74385a324e106862af936b03ae07946c0419d850e40d46174199801e009a0cbd50b2635065650c8b0300e202ba0c9ce470476351a0b5c5a30fdd0016002816a811300140444027800a009a0c5c0050e99061e00285ec830b0014207402180420dea04bc005012d05fe00282a282f30014a2c416f8042061a0b2c021094d058e002825c82bf001413f415b800a0dfa0a9c00507110546002840a829b00141e14147800a4b2a0a2c0050fa504de010819282630014457411d800a219a08ac0210de1044e002928c821700843194103800a1a42080c005272d03f6002935281f300144c640c7800a031a064c005019103ce002826c81df001449140ed800a24a206fc00512c50376002895a81b700144b540d3800a2572068c005122d033e002892e819700144bb40c5800a25e2060c005123502fe0028954817b00144ba40b9800a248205bc005125902be0028980813b00144a24099800a25b2049c00512c1023e0028966811b001448a4081800a257a03ec005126101ee002892480f3001448c4073800a24aa037c005127501ae002891280d3001449e4061800a25c202fc00513250176002896e80b700144ca4059800a24da02bc005127d014e0028972809300144c34045800a259201ec005124d008600280208077183c2678446806300c411082231b7500c62cb8cc4805b017c7394025806a189a011c0350046343c0a68cea80473afc040401d912e02740574017806a0c4418985a104ce0c241358021002e205400e8049214500761358021102a126423c40178282168402280170c8e09ac0008349002a1f4c116877b1202006c07886eb0c2243ec00d82912542332200dc4af0bce1f6a00bc26704d6006c965801d2616005c06483cd07cd007600b826b0036032426183cd07124b2c2a285490a7a00741be84e708e609ac01091ff02aa166c45b87ff09b20b3200ec01b0a7a000200dc1b3002f005c13583130191005e00e80350cbe1b9c00087c90da2009400b82cf0035007613580210d9200d432f4019800a25140b98a54802f0f3c1f983d88023005c50a801102ae00641888bc68033005c50a801115224f0c05d4017942a005c5e3801906222d8200bca150176005c5488123096a077c3cd876f0d86438c5d6801d060a2d8200eca1500330b6c0b84017942a004605d8313178e0c3c1838b610c0a2eb2002c005005e008c00080190022005c026803d00760074018836f005a3e2201ec08f002100c600885310dea008c000804d002e001401780310a3201cc00c805d01da016c8178053016e176a00ed23501be085c023806b00d21d3a00bc0110046017400e4011800a00bc018803d00e60064011800100ae0044135801719e2))) (q (q (ReplayFast.packedGroup 6 0xc4c017403d804a005c0f080b30a1212dc2b980e70ede035406b874303f60f140f84017804a005c01e84b709620c4c51c403d83c204ba00bc025075e005a012c0ef01da1a24012806b008a00f439f876f0d86135c05b84ab03b605dc8448311000901b6a7080f2808b01b4188804480db009403580ed09ae02da022c045016e18dc012806b01da047409d8075028603249ce4045804a01ac26b80ec804b01b40128045062602dc187800501da05a40798073011a1dbc0f980ef0b9a12cc03c84c502861c2c409844f0aee01ec0a780b880f33f0474d912d100607a2039c793062602dc1878005060e0304317833301dd01160398125007a0c3c00280450b9a03ba022c4a90c5a009403680ed0d12192c60f87b10f5e06dc3ba872b0f12136c5b1844d07de01e403d80c3008901e622780ee804b0c3c012800480db01b4039c313016d0096039802501dd01b6036878d0eea03b434480fd09b612cc077406d8c8e03b40b48598808b165405c40258b96183422e806d004a011403c83ef07fe020403e808703d6509ca7140878b960094022807907de183403683ff0102141a03ec07d00f50206143828b0626156a03ec5f308ba153c3d0875d08620c4c0dc91fd016d01e6022802500da11743068473023e0a1c18985e901150116012806d008a172c143815113523d9c16e8408804b011422e85cb0c1a01f403c806b03ba538c3b8876d0f3a1d14012899f0c1205548ff900b069a11e41f0947d134901e6189807880fb01e41898079008a11742e5828700d60774a7187710f3a00944cf8309264501e602285cb00fa021c3b787730f261e2403c89b1071a077203cc28700f202041838ff48103172c22e807d010e1dc43ce860d050e17a40368f210516186203cc60d008a11742e5808100f20b4c3da87a10eea021c05b808f00d5021e22e81e129c60f440c5407980f2078c8de8a00810347fc231900a80db01b4040807d816e01f42e5845d0d0e021a047c2bb060e0302043c0ed09b61dbc3b987930f120e32040c5cb08ba01f40f087a90ee21e74012808103c601b43a9842b07de0a1c30685e91c4604ec043900b00ca47fa043c08103c201f42e581eb03a20b740b8408180fa44c42e5845d00fa07843d487710ea610ac1f7879d004a1db43a282870c1a01b450080811482074416e89048103402c304815523fe11e4a3e847680fb172c036845d096602dca6f818a80db011422e85cb06260774a6f806a808b172c143818f024e04ec01a8e22804b0b4c3da40138bea0acc30682810c350016012818f000a135c00980db062e2e24251866309562e2c89c913716ee0e2c0724013808a004c0368067010101b6184801301ba0014012818f02be0812009c045004a00145c484b9096a004a022c06d06120014344802500fa037402281750c621cfc39e876d07161c7c8ab83e9017d01f65c484b50e8d01b6012806d016201f2036c06d00fb024c01280052a12037a036c025000a2e2425a832b16e1001601281db031e023c002806d03f205cc043918680db00940c78005011e076c03e800100da05cc07a808783b21a9418486c30402449425a80ba80fb00940c78005089a021c0e3814502ee4c642e4807c810f00940c78005011e06fc0b994af03b205d4184820080fb076400480ac804b009403e808f04060c4c18381d9040218bc19b81bf01e644fc03e8203062607640a28171011e0c1c100862f066e06fc3418087004a05ec06880f280fb02ac04b81ef00f9025e055809706262b6c055809706261a2401280f301d244fc5b780b313de0d647ef40e9810e02ac04b8313060e2d5c0798689004a2e2c0bd863101a22dbc25280b31fbe27ba068c0e90b1e03ac63b83eb0586079204bc0ab004a29f41848a6d01a229dc2768a650b1e03a404b815307d61dec0a9858f032e121ca858001203206341be81a8812f021c06880ab14fa0c245368a7709da299452780970c6205ec344802501d70fa4075838b07320e5c198824909460e4a068c0ab14fa019c04b40ab810e0094323856f23f602ac89884a301a229dc18b91390cc5034605591310946191c06880010afe0eec0da93a1056d0346043844d23264f72055c0870ade01f418380dd0c5e22cc06f408783be07840684025804a023c049807d0aee0c4c18380db01ba18bc31584b301bd00960f081a1004a080c53986890aee035c25680870156128c26187e514f902ae101857703c21a2406b84ad010e019c53e83170ade046c89b4067806a1f22012c31303da00945bb91bd16e100960f68689060e0c4c0f0857701ae12b411080ab00ce2dbc10d8b4f26724f54652862f0f12113433789110be20092033c0d70d12060c26281b5044e0e2c033422789361c941eb4221865607b61838313040207e40ec81ed043f12cc05d41ed8d06035c31781e109c2476c880823b0f7207b403881708343078410f82210626068410081f9028a0764317817b01ae1a0c90d84a923f61db48ed823b23c506861138b7703422dca113c2270d1207843ba82b709c1089e2bb86892ae908861018a730d1215dc527957501ae1aac8c4899c843f0c1c184820314ee239453e41ef8626036a0e3d13f01e507060e382d503dd06ae03982d500c1017e0e180b100bd06564808295052105a605b81258ade03b2065c0af0ade0042057c1951432) (ReplayFast.packedGroup 6 0x48c25a90d30ee21aec0ce81ab0fc20182003c4b5000d005e4cd81dd2a92009200ac003061e0c1c00a88bb0ada16340028313002e158c0198015001603cc00b80e3022e13c427c830f060e22ec050856d0b1a427c00280310362068c0c8810d23ca1e7c1ea8137087a100c40181a4802f0c1c1878015117608cc3fa858d000a002c950839d212611b43108f7d02410056187814101e6000c1c38247006a0c3c00280310016274c48080e1002a006c175829905221e1c03281b10baa20dc22386eb0b061a4a008c0111c460a346998de1047637da006c00b29cd001e0178b890049000e001860d01a5000e0039095000601140034003806a0034003861301a6000c00580170002188c08b83e3014e10e416183210f3e4e4408794ab0a8604e415c4017807e010462a80a3020500362e88007800e014400380d3002e003401e82f5014215b4299816d2b29003600b84c9000e034c000862122b2003408b4017800e10046b54007806a034c001800b00320c1400e936b1fca40f41038215100e03cc105800d0fd614bc0418233191e005c9e58ef70476001a00ec0d3001600749d784712b29007601e8019060a007c0e7801c803f034c00c80950112188c00f803d061e0c140ea830101e6096c3a481531ad5007e01e80d300320c1400581c90396052400ec13f061500660a08c2f0009004614c88f88007034c00184c906260c3c0a080af0196004400e809d237a0662001c0d300060c440a08003062200d4002843b185d000e26480190196002c00e908f02823f9481e8207042a1c0c006852f060a05fc6478002803b002c7814015888a2402001c15b0005002e0268021008e06f43e28047009a0084480800b002a00740788611003d00761c392e307a50056023804d0042000401b83d28017002c079825904ae00540258000802b04ac026804700420f4a005c02d007201343e2800b0522240400e8287005600ec02482e90e361c6484c86d9009e00547e1404f825a0424027403b809a1f140058291003a0a1c02383af00a6067c0848015000200d401b84f70036101437540378706084a015c039009a1f14005803b00a6067c015803680a71f140268901008e00841118c8505d500de02687c500160a4400e8287008e008408480530e6e1ad401b812c80a703cc12c804d0f8a002c148801d060a011c1d78053042200d401e801b023207342eb901108de0c0c375851d0229014e0798259001600741828533006a00f201dc039009a1f14005829112020074143803b00920ba438d87190db2101c027c19f29423c0411b8dac809301340238021006f00dc1e9403b801601340154039809a1f1400f804d0f8a002c1488901003a0a1c2df841701fe067c01c8517006e079c111834905d500de00587c5009a04ac27b401d800a002c3e2804d006e2204480829105160a6400e801b04fa095c63540378282001400587c5009a2404148828b0532007400d85b3057e341401681d4803f00d400d401d832a064c00e400b803e1f140268021001600dc01d813d02ca1eea01dc047009a00840274037803e011c02680210f8a00dc027813d015203ec3fb400b8016018c3fb4037803e220401b88c10432002c3fb4037803e1f1429a84ef006d007e15082a90f8a011c026802106220c3c024901901e6096412b820f09fe00ec00f816f009f013c1e94049861e14c4066404780925454023404980aa011e02680211ad6000c9b5908f263a425403f80f300024144226804711f60014188830f060a116405880b50092167c029405584a2098417e84910412041c0d6404d806a40f401080f30f8a184c011825904ae00f40e6846f02321d2415f85d7034e1d3c02680c902f20f3a026c2ff020100f615892a10009008601e903d0041011e12b829f023206ca010c03d028200f41878021211e0f641828047104e123c0c44047807a0c4414f830f26d60004010908f07b203cc12c84cf1156123407b88b918c6314a01ec03d25fe0134079825704b200f404f8047105201540a98147006a1eec16380050562175c1608303092e11ba026c04d1052199a02ac0310001013600080f304b200f401083cb0792011c41480350062054c02681f502ba0efa026c22f0f3100c61878030808f20a4022c6131ad500de3098901000a01140888444804300d401b80f304b2201c0108216806f00f404f80c7008e0534064811319ae00da022c901000a05f4222403d905235aa01bc30f000a05f49504017802e050a018c04d0c2600140fb8c2e805b095c079402380460c1c2ed402380460c140fb4023807a0c1c016804d004500b61c38036804700f43688305000a03cc18383090376054c95081b304e61bbc12380c9075e051c1638031005a3c0c759802303e6404485282991c9238ec3978e670ab21b7c094816b041900b63778045087e00b414d8e3b0d2642941d9404582ba19640b082991c8a0154349819b1d0a0dac95b4031858e37fc32c8161006236ec34990a51b8500f601e818101364c6c000403d835e0002017c02f031600f40ee8173004900f6017818b061e001401e862f060e07fa01ec0bb005e062c341802503c200f4199917d0f6100f6017821f031500be00b8143004a078405d803500ce074c1898309062207740ff80050276055c10e91ad051a388a00bc025075e005c059803d0316)) (q (ReplayFast.packedGroup 4 0xc1400a80130046066400286210016024409088dd099e183c8cb8446800b04ec00280d902760ffc17b82f900121e640fe80768013134c26784a1078e00a2003c013002a001c01a8019033200241888027001e0e0c188813b033200341ff92a111760fec0088067091235fc11f400d86220032007c13b00121b44064815300ce0ff4006d0910cb20504645400780260054226847302a20664079800d000e4fac25986830ede1b0c3c9801b02e200bc007806f03ae005c972401b8ade0ca442880bd17222a1a003c01b0d12001c5318057136208d4554401b838a016c0b184b50f85001e34484b521a62e24003876f018a048ca06400fa802048c871800e8033004c2394017805e01c40374013889a0dac00a846d0026005c036815101e600640b881c303ae04cc037401980322964553815900b100669ee876d0e8a091c216800b0032021406783e1272a1cec9d78a5080334f743b986a9014a042c0344017805e005c4d794e102a202944d240138026001c0fa401383b611b400a844d0036006400e80bb27ba135c3b8879d003e2b8458e83110025007e05d8159044a026200ec123096a1ea43b886bb048200740ce81310ad500760b8816700b900660428019038202ec02f81848037002c9d74019810a1a2400c8ba301f231649f340198d12) (q (ReplayFast.packedGroup 1 0x4140c38007026a068c0a58000800f15fc0004005802611cc003802300260054005838703320c24182813b000a002417a804313a616e2004c0070612) (ReplayFast.packedGroup 0 0x180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29651 : (runProg 6 (evenMask 217) (s29651,get4 s29651 0) p29651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4088 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z4990 u76 76),Z917,Z917⟩,⟨(R Z2134 u106 106),Z5960,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7112 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z166,(R Z4344 u106 106),Z166,Z166⟩,⟨Z1285,(R Z5120 u106 106),Z1285,Z1285⟩,⟨Z2304,(R Z6472 u92 92),Z2304,Z2304⟩,⟨(R u63 Z3266 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4684,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1491,(R Z5275 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6813,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R Z7477 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z647 79),Z4867,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u116 Z1854 116),(R Z5571 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2837 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3774,Z7765,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R Z5026 u76 76),Z978,Z978⟩,⟨Z2152,Z6064,Z2152,Z2152⟩,⟨Z3100,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z232 65),(R Z4396 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1320 94),Z5164,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2347,(R (R Z6636 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩,⟨⟨Z471,(R Z4743 u76 76),Z471,Z471⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R (R Z7617 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z702,(R Z4909 u76 76),Z702,Z702⟩,⟨Z1911,(R Z5635 u106 106),Z1911,Z1911⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z7016 u40 40) u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3863,Z7814,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4200 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5046 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7183,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z288,Z4466,Z288,Z288⟩,⟨Z1382,(R Z5213 u84 84),Z1382,Z1382⟩,⟨Z2367,Z6726,Z2367,Z2367⟩,⟨Z3451,(R (R Z7355 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4770 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1750,(R Z5493 u106 106),Z1750,Z1750⟩,⟨(R u116 Z2681 116),(R Z6899 u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3661,(R (R Z7658 u92 92) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R Z5771 u106 106),Z1943,Z1943⟩,⟨Z2968,Z7043,Z2968,Z2968⟩,⟨(R Z3976 u76 76),(R Z7851 u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4236 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R Z5071 u84 84),Z1171,Z1171⟩,⟨Z2258,(R Z6228 u118 118),Z2258,Z2258⟩,⟨(R u63 Z3232 63),Z7222,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4612,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1414,(R (R Z5240 u84 84) u106 106),Z1414,Z1414⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6754,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3500,Z7422,Z3500,Z3500⟩⟩,⟨⟨Z581,Z4818,Z581,Z581⟩,⟨Z1812,Z5548,Z1812,Z1812⟩,⟨(R u113 Z2743 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3729,(R (R Z7734 u40 40) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4970 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5810,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3004,Z7069,Z3004,Z3004⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4098 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5000 u76 76),Z940,Z940⟩,⟨Z2139,(R Z5984 u92 92),Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R Z7117 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4352,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1290,(R Z5131 u106 106),Z1290,Z1290⟩,⟨Z2326,Z6548,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7273 u40 40) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4704,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5280 u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2538 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3563,(R Z7488 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z659 79),(R Z4883 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1866 u104 104),Z5579,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6981 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3829,(R (R Z7778 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4160,Z35,Z35⟩,⟨(R u22 Z1025 22),(R Z5030 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨Z3124,(R Z7161 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z244,Z4413,Z244,Z244⟩,⟨(R u94 Z1331 94),Z5171,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 Z2351 48),(R (R Z6652 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z7305 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z480,(R Z4748 u76 76),Z480,Z480⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6874,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,Z7629,Z3596,Z3596⟩⟩,⟨⟨Z706,(R Z4915 u76 76),Z706,Z706⟩,⟨Z1920,Z5652,Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3874,(R (R Z7823 u40 40) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1150 u24 24),(R Z5054 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨Z3194,(R Z7190 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z297 u86 86),(R Z4488 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5220 u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2394,Z6735,Z2394,Z2394⟩,⟨Z3458,Z7361,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4777 u84 84) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1762 u106 106),Z5518,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2690 116),(R Z6905 u92 92),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3684,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4935 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R Z5789 u106 106),Z1957,Z1957⟩,⟨Z2979,Z7048,Z2979,Z2979⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4250 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5095 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2262,Z6312,Z2262,Z2262⟩,⟨(R u63 Z3238 63),(R (R (R Z7231 u40 40) u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1420 u32 32),(R Z5246 u84 84),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2515 49),(R Z6762 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3508,(R Z7429 u92 92),Z3508,Z3508⟩⟩,⟨⟨Z587,Z4824,Z587,Z587⟩,⟨Z1817,Z5554,Z1817,Z1817⟩,⟨(R u22 Z2757 22),(R Z6934 u92 92),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3739,(R Z7746 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4974 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5820 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3014 u106 106),(R Z7080 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5015 u76 76),Z961,Z961⟩,⟨Z2143,(R (R Z6004 u40 40) u104 104),Z2143,Z2143⟩,⟨Z3087,Z7133,Z3087,Z3087⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4364,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1297,Z5154,Z1297,Z1297⟩,⟨Z2331,(R (R Z6576 u40 40) u104 104),Z2331,Z2331⟩,⟨Z3325,(R Z7281 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5285 u84 84) u106 106),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 Z2547 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3577,(R Z7573 u92 92),Z3577,Z3577⟩⟩,⟨⟨Z676,Z4896,Z676,Z676⟩,⟨Z1885,Z5586,Z1885,Z1885⟩,⟨Z2855,Z6997,Z2855,Z2855⟩,⟨Z3842,(R (R Z7797 u40 40) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R (R Z5036 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u47 47),Z6104,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),Z7166,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4424,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1338 u92 92),(R Z5176 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2359 48),(R Z6684 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7330 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z485,Z4754,Z485,Z485⟩,⟨Z1712,(R Z5436 u106 106),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6886,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3633,(R Z7646 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u94 Z716 94),(R Z4920 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1929,(R Z5690 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2946 113),(R Z7029 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3878,(R (R Z7829 u40 40) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4220 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1156 88),(R Z5060 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2247 48),Z6196,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3201 u30 30),Z7196,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4508,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1397,(R Z5226 u84 84),Z1397,Z1397⟩,⟨(R Z2398 u112 112),Z6742,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3465,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),(R Z4782 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1782,(R Z5525 u106 106),Z1782,Z1782⟩,⟨(R u116 (R Z2697 u84 84) 116),Z6911,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3704,(R Z7673 u92 92),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4959 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1972 u104 104),(R Z5796 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2987,(R Z7056 u92 92),Z2987,Z2987⟩,Z4002⟩⟩,⟨⟨⟨Z158,Z4318,Z158,Z158⟩,⟨Z1236,Z5106,Z1236,Z1236⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6348,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7236 u92 92) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4648,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5253 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3531,(R (R Z7446 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z591,Z4836,Z591,Z591⟩,⟨Z1827,(R Z5559 u106 106),Z1827,Z1827⟩,⟨(R u22 Z2769 22),Z6941,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3760,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3760,Z3760⟩⟩,⟨⟨Z864,(R Z4981 u76 76),Z864,Z864⟩,⟨Z2084,(R Z5841 u106 106),Z2084,Z2084⟩,⟨Z3018,(R (R Z7100 u40 40) u104 104),Z3018,Z3018⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5020 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2148,Z6028,Z2148,Z2148⟩,⟨(R Z3095 u52 52),(R (R Z7145 u40 40) u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z221 65),Z4372,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨Z3351,Z7286,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z449 65),(R Z4738 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5295 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3585,(R Z7595 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4904 u76 76) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1901,(R Z5618 u106 106),Z1901,Z1901⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z7009 u40 40) u104 104),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3858,(R (R Z7802 u40 40) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1083 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z7173,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z277,(R Z4444 u106 106),Z277,Z277⟩,⟨Z1363,Z5191,Z1363,Z1363⟩,⟨(R u48 Z2363 48),Z6714,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7337 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4761 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨(R u113 Z2635 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z7651 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4925 u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z7036 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3882,Z7839,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4228 u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R Z5065 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2252,(R (R Z6208 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u94 Z3210 94),Z7201,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4596 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z5233 u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6748,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,(R Z7390 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z569,Z4813,Z569,Z569⟩,⟨Z1798,Z5542,Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6916,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,(R Z7681 u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z760 15),(R Z4965 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5801 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2991,Z7063,Z2991,Z2991⟩,Z4020⟩⟩,⟨⟨⟨Z162,Z4336,Z162,Z162⟩,⟨Z1262,Z5112,Z1262,Z1262⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6448,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7252,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4664 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),(R Z5268 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R Z7459 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z630 15),Z4848,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u116 Z1847 116),(R Z5566 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2815 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7758,Z3764,Z3764⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4985 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2125,(R Z5850 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z7106,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z4993 u76 76),Z922,Z922⟩,⟨Z2135,Z5964,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7113 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z167,Z4346,Z167,Z167⟩,⟨Z1286,Z5125,Z1286,Z1286⟩,⟨Z2312,(R Z6476 u92 92),Z2312,Z2312⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7263 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4686,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1499 u95 95),(R Z5276 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),(R Z6816 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3559,(R Z7481 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z648 79),(R Z4869 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u116 Z1858 116),Z5574,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2840 127),(R Z6977 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3823,(R Z7768 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5027 u76 76),Z984,Z984⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨(R u116 Z3105 116),(R (R Z7157 u40 40) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4400,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1321 94),(R Z5165 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2348,(R (R Z6640 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3392,(R Z7295 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z472,(R (R Z4744 u76 76) u106 106),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩,⟨⟨(R u94 Z703 94),(R Z4912 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1913,(R Z5636 u106 106),Z1913,Z1913⟩,⟨Z2912,(R (R Z7017 u40 40) u104 104),Z2912,Z2912⟩,⟨Z3866,(R Z7817 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4202 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5048 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2236,Z6152,Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z7186 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z291,Z4468,Z291,Z291⟩,⟨Z1387,(R Z5214 u84 84),Z1387,Z1387⟩,⟨Z2382,(R Z6729 u118 118),Z2382,Z2382⟩,⟨Z3452,Z7356,Z3452,Z3452⟩⟩,⟨⟨Z512,(R Z4771 u84 84),Z512,Z512⟩,⟨Z1751,Z5511,Z1751,Z1751⟩,⟨(R u116 Z2684 116),Z6901,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3672,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4931 u76 76) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1944,(R Z5772 u106 106),Z1944,Z1944⟩,⟨Z2971,Z7044,Z2971,Z2971⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4242 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1181 u95 95),(R Z5072 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u48 Z2259 48),Z6232,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3233 63),(R Z7225 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4616,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1416 u32 32),(R Z5241 u84 84),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6757 u40 40) u104 104),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3503,(R Z7424 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z582,(R Z4819 u106 106),Z582,Z582⟩,⟨Z1813,Z5549,Z1813,Z1813⟩,⟨(R u113 Z2744 113),Z6926,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,(R (R Z7741 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨Z3006,(R Z7070 u92 92),Z3006,Z3006⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5001 u76 76),Z941,Z941⟩,⟨Z2140,Z5992,Z2140,Z2140⟩,⟨Z3068,(R (R Z7130 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z189 u76 76),Z4358,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1291,Z5135,Z1291,Z1291⟩,⟨Z2327,Z6552,Z2327,Z2327⟩,⟨Z3317,(R (R (R Z7276 u40 40) u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),Z4708,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1533 94),(R Z5282 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2539 113),(R Z6824 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3564,(R Z7568 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z660 79),(R Z4886 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6993,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3830,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4161 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z5033 u76 76),Z1065,Z1065⟩,⟨Z2159,Z6084,Z2159,Z2159⟩,⟨(R u63 Z3125 63),Z7162,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z247,Z4415,Z247,Z247⟩,⟨(R u94 Z1332 94),(R Z5172 u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u48 Z2352 48),Z6656,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R Z7320 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z482,(R Z4749 u76 76),Z482,Z482⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6876 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3613,(R Z7643 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u94 Z707 94),(R Z4916 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1922,(R Z5665 u106 106),Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z7023,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,(R (R (R Z7825 u40 40) u104 104) u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4214 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),(R Z5055 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,Z6176,Z2241,Z2241⟩,⟨Z3198,Z7192,Z3198,Z3198⟩⟩,⟨⟨(R Z298 u86 86),Z4492,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5222 u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6736 u92 92),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3460,(R (R Z7363 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),(R Z4778 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1763 u106 106),Z5520,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2694 116),Z6907,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3688,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4936 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1959,Z5793,Z1959,Z1959⟩,⟨Z2981,Z7049,Z2981,Z2981⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4252 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5100,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2266,Z6320,Z2266,Z2266⟩,⟨(R u63 Z3241 63),(R Z7232 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z349,Z4632,Z349,Z349⟩,⟨Z1447,(R Z5248 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6763,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3515,(R Z7430 u92 92),Z3515,Z3515⟩⟩,⟨⟨Z588,Z4825,Z588,Z588⟩,⟨Z1818,Z5556,Z1818,Z1818⟩,⟨(R u22 Z2762 22),Z6936,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3756,(R (R Z7748 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4976 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5822 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3015 u106 106),Z7081,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4116 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5016 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨(R Z3092 u52 52),(R Z7135 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4366,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1298,Z5156,Z1298,Z1298⟩,⟨Z2338,Z6584,Z2338,Z2338⟩,⟨Z3328,Z7282,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5290 u84 84),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2548 49),Z6842,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,(R (R Z7576 u92 92) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨Z1896,(R Z5591 u106 106),Z1896,Z1896⟩,⟨Z2859,(R Z6999 u118 118),Z2859,Z2859⟩,⟨Z3847,(R (R Z7798 u40 40) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4172,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u47 47),Z6108,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3151 127),(R Z7168 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4432,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1341,(R Z5177 u106 106),Z1341,Z1341⟩,⟨(R u48 Z2360 48),Z6688,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R Z7333 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z491,Z4758,Z491,Z491⟩,⟨Z1729,(R Z5447 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2632 113),Z6888,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R Z7647 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4922 u76 76) u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1930,(R Z5692 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2947 113),Z7030,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3879,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R Z4222 u84 84),Z88,Z88⟩,⟨(R u88 Z1158 88),(R Z5061 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2248 48),Z6200,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3202 u30 30),Z7197,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4512,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1398,(R (R Z5228 u84 84) u106 106),Z1398,Z1398⟩,⟨(R (R Z2400 u106 106) u112 112),Z6743,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3467,(R (R Z7382 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R Z4783 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,Z5529,Z1788,Z1788⟩,⟨(R u116 (R Z2698 u84 84) 116),Z6912,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3710,(R Z7674 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z755 79),(R Z4960 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5797 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2988,Z7058,Z2988,Z2988⟩,Z4004⟩⟩,⟨⟨⟨Z159,Z4320,Z159,Z159⟩,⟨Z1257,Z5107,Z1257,Z1257⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6404 u92 92),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7237 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4652 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1471 u30 30),(R Z5255 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),Z6774,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3533,Z7448,Z3533,Z3533⟩⟩,⟨⟨Z618,Z4840,Z618,Z618⟩,⟨Z1833,Z5561,Z1833,Z1833⟩,⟨(R u22 Z2773 22),Z6942,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3761,(R (R Z7753 u40 40) u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u22 Z875 22),(R Z4982 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2107,(R Z5842 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z7101,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5021 u76 76),Z969,Z969⟩,⟨Z2149,Z6036,Z2149,Z2149⟩,⟨(R Z3096 u52 52),(R (R Z7152 u40 40) u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z225 65),Z4388,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1308,Z5160,Z1308,Z1308⟩,⟨Z2343,(R Z6624 u118 118),Z2343,Z2343⟩,⟨Z3352,(R Z7288 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),(R Z4739 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5296 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6856 u40 40) u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3586,Z7596,Z3586,Z3586⟩⟩,⟨⟨(R Z695 u30 30),(R Z4906 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1905,Z5622,Z1905,Z1905⟩,⟨(R (R Z2883 u24 24) u40 40),Z7011,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3859,(R Z7810 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4194 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1086 22),(R Z5042 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2224,Z6136,Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R Z7176 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z282,Z4448,Z282,Z282⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨(R u48 Z2364 48),Z6716,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z7338 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4765,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1735,(R Z5488 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2636 113),Z6895,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4927 u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1934,(R Z5754 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2956 113),Z7037,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3884,(R Z7842 u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4230 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1165 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 Z2253 48),Z6212,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u94 Z3213 94),(R Z7215 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4600,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1408,(R Z5234 u84 84),Z1408,Z1408⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6749,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3495,Z7391,Z3495,Z3495⟩⟩,⟨⟨Z573,Z4814,Z573,Z573⟩,⟨Z1799,(R Z5544 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6917,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3721,(R (R Z7683 u92 92) u118 118),Z3721,Z3721⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4966 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨Z2992,Z7064,Z2992,Z2992⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨Z163,Z4338,Z163,Z163⟩,⟨Z1264,Z5113,Z1264,Z1264⟩,⟨Z2295,(R Z6460 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7253,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4668 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1481 94),(R (R Z5270 u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),Z6788,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R (R Z7469 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z634 15),Z4859,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,(R Z5567 u106 106),Z1848,Z1848⟩,⟨(R u63 Z2820 63),(R Z6972 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3765,(R Z7761 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4986 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2130 u106 106),(R Z5851 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7108 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4094 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,(R (R Z4995 u76 76) u106 106),Z923,Z923⟩,⟨Z2137,Z5968,Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R Z7114 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z174,Z4348,Z174,Z174⟩,⟨Z1287,Z5129,Z1287,Z1287⟩,⟨(R Z2318 u47 47),(R Z6492 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3269 63),Z7264,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5277 u84 84),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2536 113),Z6817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7484 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z656 79),Z4873,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u116 Z1860 116),Z5576,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2841 127),(R Z6978 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3826,(R (R Z7776 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5028 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨(R u116 Z3111 116),Z7158,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4404,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1323,Z5169,Z1323,Z1323⟩,⟨(R u48 Z2349 48),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R (R Z7300 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z475,(R Z4745 u76 76),Z475,Z475⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3594,(R Z7625 u118 118),Z3594,Z3594⟩⟩,⟨⟨Z704,(R Z4913 u76 76),Z704,Z704⟩,⟨Z1918,Z5640,Z1918,Z1918⟩,⟨(R u49 Z2917 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3868,(R (R Z7818 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4204 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5049 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2237,(R Z6164 u118 118),Z2237,Z2237⟩,⟨Z3175,Z7187,Z3175,Z3175⟩⟩,⟨⟨(R Z294 u86 86),Z4480,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5215 u84 84) u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2383,Z6731,Z2383,Z2383⟩,⟨Z3455,Z7357,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z518 15),(R Z4774 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1759 u106 106),(R Z5514 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2685 116),Z6902,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3680,(R (R Z7665 u92 92) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4932 u76 76) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1948 u40 40),(R Z5773 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2977,(R (R Z7046 u40 40) u104 104),Z2977,Z2977⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4244 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5088,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u48 Z2260 48),(R Z6248 u92 92),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3234 63),(R Z7228 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4620,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1417 u32 32),(R Z5244 u84 84),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2509 49),Z6758,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R Z7425 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z585,Z4821,Z585,Z585⟩,⟨Z1814,Z5550,Z1814,Z1814⟩,⟨(R u113 Z2745 113),Z6927,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,Z7743,Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),(R (R Z7075 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4104 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5012 u76 76),Z943,Z943⟩,⟨Z2141,Z5996,Z2141,Z2141⟩,⟨Z3071,Z7131,Z3071,Z3071⟩⟩,⟨⟨(R Z190 u84 84),Z4360,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1292,Z5148,Z1292,Z1292⟩,⟨Z2329,(R Z6564 u118 118),Z2329,Z2329⟩,⟨Z3318,(R (R Z7277 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),Z4724,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1536 94),(R Z5283 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2540 113),(R (R Z6827 u92 92) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z7569 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z669,(R Z4887 u106 106),Z669,Z669⟩,⟨Z1873,Z5584,Z1873,Z1873⟩,⟨(R u127 Z2850 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3831,(R (R Z7781 u40 40) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4163 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R Z5034 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,(R Z6096 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7163,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u22 Z250 22),Z4420,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u94 Z1333 94),(R Z5173 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2355,(R Z6668 u118 118),Z2355,Z2355⟩,⟨Z3399,(R (R Z7325 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z483,(R Z4750 u76 76),Z483,Z483⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6877,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3620,(R Z7644 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u94 Z714 94),(R Z4918 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1923,Z5669,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z7025 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3876,(R (R Z7826 u40 40) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4216 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),(R Z5056 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨(R Z3199 u30 30),Z7193,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z299 u86 86),Z4496,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1393 u95 95),(R Z5223 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6738,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3462,(R (R Z7377 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z550 79),(R Z4779 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z5522,Z1765,Z1765⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6908,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3697,(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z750 79),(R Z4952 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1968,Z5794,Z1968,Z1968⟩,⟨Z2984,(R Z7051 u118 118),Z2984,Z2984⟩,Z3996⟩⟩,⟨⟨⟨Z141,Z4314,Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5103,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2276,Z6328,Z2276,Z2276⟩,⟨(R u63 Z3245 63),(R Z7233 u92 92),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z353,Z4640,Z353,Z353⟩,⟨(R Z1468 u30 30),(R Z5249 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2524 49),Z6764,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,(R (R Z7432 u92 92) u118 118),Z3527,Z3527⟩⟩,⟨⟨Z589,(R Z4831 u106 106),Z589,Z589⟩,⟨Z1820,Z5557,Z1820,Z1820⟩,⟨Z2767,Z6937,Z2767,Z2767⟩,⟨Z3758,(R (R Z7749 u40 40) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4977 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z5838 u106 106),Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R Z7095 u92 92),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4120 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R Z5018 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2145,Z6012,Z2145,Z2145⟩,⟨(R Z3093 u52 52),Z7136,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z4368,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1302,Z5157,Z1302,Z1302⟩,⟨Z2340,(R Z6596 u118 118),Z2340,Z2340⟩,⟨Z3335,Z7283,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4734 u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),(R (R Z5292 u84 84) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2549 49),Z6843,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R (R Z7590 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z692 u30 30),Z4902,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1899,Z5593,Z1899,Z1899⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7002 u40 40) u104 104),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3848,(R (R Z7799 u40 40) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4180,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5039 u76 76) u106 106),Z1075,Z1075⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7169,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4436,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R u48 Z2361 48),(R Z6712 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R Z7334 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z502,Z4759,Z502,Z502⟩,⟨Z1730,(R Z5466 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2633 113),(R Z6889 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R Z7648 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4923 u76 76) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R Z7032 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3880,Z7836,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4224 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5063 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2249 48),Z6204,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3203 u30 30),Z7198,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),Z4556,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1402,(R Z5230 u84 84),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6746 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,(R Z7386 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),Z4799,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨(R u116 (R Z2699 u84 84) 116),Z6913,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3716,(R Z7677 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4963 u76 76),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5799 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2989,(R (R Z7061 u40 40) u104 104),Z2989,Z2989⟩,Z4012⟩⟩,⟨⟨⟨Z160,Z4322,Z160,Z160⟩,⟨Z1259,(R Z5108 u106 106),Z1259,Z1259⟩,⟨(R (R Z2292 u76 76) u106 106),Z6412,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3255 127),(R (R Z7250 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4656 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1478 94),(R Z5256 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2528 113),Z6778,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3534,(R Z7451 u118 118),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z621 15),Z4841,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5563,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2806,Z6945,Z2806,Z2806⟩,⟨Z3762,Z7754,Z3762,Z3762⟩⟩,⟨⟨Z888,(R Z4983 u76 76),Z888,Z888⟩,⟨Z2108,(R Z5844 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z7102,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4132,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R (R Z5022 u76 76) u106 106),Z972,Z972⟩,⟨Z2150,Z6040,Z2150,Z2150⟩,⟨(R Z3097 u52 52),(R (R Z7153 u40 40) u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z226 65),Z4392,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1310 u30 30),Z5162,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨Z3355,Z7289,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z452 65),(R Z4741 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5297 u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6863 u40 40) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3587,(R (R Z7598 u40 40) u104 104),Z3587,Z3587⟩⟩,⟨⟨(R Z696 u30 30),(R Z4907 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1906,Z5623,Z1906,Z1906⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z7012,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3860,Z7811,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4196 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1095 22),(R Z5044 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2225,(R (R Z6141 u40 40) u104 104),Z2225,Z2225⟩,⟨(R u127 Z3163 127),Z7178,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z284,Z4458,Z284,Z284⟩,⟨Z1366,(R Z5208 u84 84),Z1366,Z1366⟩,⟨Z2365,(R Z6719 u92 92),Z2365,Z2365⟩,⟨Z3436,(R (R Z7341 u92 92) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4766,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1736,(R Z5491 u106 106),Z1736,Z1736⟩,⟨(R u116 Z2678 116),Z6896,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3649,(R Z7654 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4928 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,Z5759,Z1941,Z1941⟩,⟨(R u113 Z2958 113),Z7038,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,(R Z7844 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4232 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z5068 u84 84),Z1167,Z1167⟩,⟨(R u48 Z2254 48),Z6216,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u94 Z3222 94),Z7217,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z331 79),Z4604,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1409,(R Z5237 u84 84),Z1409,Z1409⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6751,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3496,Z7394,Z3496,Z3496⟩⟩,⟨⟨Z579,Z4816,Z579,Z579⟩,⟨Z1800,Z5545,Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6919,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R Z7684 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z763 15),(R Z4967 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,Z5805,Z1989,Z1989⟩,⟨Z2995,(R Z7066 u118 118),Z2995,Z2995⟩,Z4028⟩⟩,⟨⟨⟨Z164,Z4340,Z164,Z164⟩,⟨Z1282,Z5114,Z1282,Z1282⟩,⟨Z2300,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2300,Z2300⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7255 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4672 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1482 94),(R Z5271 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),(R Z6791 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u116 Z1852 116),(R Z5569 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2826 63),(R Z6973 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,Z7762,Z3767,Z3767⟩⟩,⟨⟨(R Z914 u84 84),(R Z4988 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2131 u106 106),(R Z5852 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7109 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4096 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z4999 u76 76),Z938,Z938⟩,⟨Z2138,Z5980,Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z180,Z4350,Z180,Z180⟩,⟨Z1288,Z5130,Z1288,Z1288⟩,⟨(R Z2319 u47 47),Z6536,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7272 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4700,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5278 u84 84) u106 106),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2537 113),(R Z6819 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,Z7485,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z657 79),Z4875,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u116 Z1864 116),Z5578,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z2846 127),(R (R Z6980 u92 92) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3827,(R (R Z7777 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4156,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5029 u76 76) u106 106),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2155,(R (R Z6073 u40 40) u104 104),Z2155,Z2155⟩,⟨(R (R Z3120 u92 92) u128 128),Z7159,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4412,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,Z5170,Z1324,Z1324⟩,⟨(R u48 Z2350 48),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,Z7302,Z3394,Z3394⟩⟩,⟨⟨Z478,(R Z4746 u76 76),Z478,Z478⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2607 49),Z6873,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3595,Z7626,Z3595,Z3595⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4914 u76 76) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1919,Z5650,Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3873,(R (R Z7822 u40 40) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5050 u76 76),Z1129,Z1129⟩,⟨Z2238,Z6168,Z2238,Z2238⟩,⟨Z3177,Z7189,Z3177,Z3177⟩⟩,⟨⟨(R Z296 u86 86),Z4484,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5219 u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2384,Z6732,Z2384,Z2384⟩,⟨Z3456,(R Z7360 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R Z4775 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1761,Z5515,Z1761,Z1761⟩,⟨(R u116 Z2687 116),Z6904,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3682,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4934 u76 76) u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1955,Z5787,Z1955,Z1955⟩,⟨Z2978,Z7047,Z2978,Z2978⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4248 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5093,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u48 Z2261 48),Z6256,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3237 63),(R Z7229 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4624 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1418,(R Z5245 u84 84),Z1418,Z1418⟩,⟨(R u49 Z2511 49),Z6759,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3506,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z586,Z4823,Z586,Z586⟩,⟨Z1815,(R Z5552 u106 106),Z1815,Z1815⟩,⟨(R Z2750 u118 118),(R Z6930 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3738,Z7744,Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5818 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3013,Z7077,Z3013,Z3013⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R (R Z5014 u76 76) u106 106),Z960,Z960⟩,⟨Z2142,Z6000,Z2142,Z2142⟩,⟨Z3084,Z7132,Z3084,Z3084⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4362,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1296,(R Z5150 u106 106),Z1296,Z1296⟩,⟨Z2330,Z6568,Z2330,Z2330⟩,⟨Z3324,Z7279,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z437 65),Z4728,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5284 u84 84),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2546 49),(R Z6828 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z671,(R Z4888 u106 106),Z671,Z671⟩,⟨Z1874,Z5585,Z1874,Z1874⟩,⟨(R u127 Z2852 127),Z6996,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3832,Z7793,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R Z5035 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2191,Z6100,Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7165 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4422,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1334,(R Z5175 u106 106),Z1334,Z1334⟩,⟨Z2358,Z6672,Z2358,Z2358⟩,⟨Z3412,Z7327,Z3412,Z3412⟩⟩,⟨⟨Z484,(R Z4751 u84 84),Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6884,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3632,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z715,(R Z4919 u76 76),Z715,Z715⟩,⟨Z1924,(R Z5673 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2943 113),Z7026,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3877,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4218 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z5059 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2243 48),(R Z6188 u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3200 u30 30),(R (R Z7195 u40 40) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z300,Z4504,Z300,Z300⟩,⟨Z1396,(R Z5225 u84 84),Z1396,Z1396⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6741 u40 40) u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3464,(R (R Z7378 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z551 79),(R Z4781 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,Z5523,Z1770,Z1770⟩,⟨(R u116 (R Z2696 u84 84) 116),(R (R Z6910 u40 40) u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3703,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z751 79),(R Z4957 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5795,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2986,Z7052,Z2986,Z2986⟩,Z4000⟩⟩,⟨⟨⟨Z150,Z4316,Z150,Z150⟩,⟨Z1235,Z5105,Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6344 u118 118),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7234 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z354,Z4644,Z354,Z354⟩,⟨(R Z1469 u30 30),(R (R Z5251 u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),Z6769,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3528,(R Z7433 u92 92),Z3528,Z3528⟩⟩,⟨⟨Z590,Z4835,Z590,Z590⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨(R u22 Z2768 22),(R (R Z6939 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3759,(R (R Z7750 u40 40) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z5840 u106 106),Z2083,Z2083⟩,⟨(R Z3017 u106 106),Z7097,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5019 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2146,(R Z6024 u118 118),Z2146,Z2146⟩,⟨Z3094,(R (R Z7138 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z213 1),Z4370,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1303,(R Z5158 u106 106),Z1303,Z1303⟩,⟨Z2341,(R (R Z6604 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3341,(R Z7285 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z447 65),(R Z4737 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5293 u84 84) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2550 49),Z6847,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3582,Z7592,Z3582,Z3582⟩⟩,⟨⟨Z693,Z4903,Z693,Z693⟩,⟨Z1900,Z5611,Z1900,Z1900⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7007 u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3849,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1082 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2218,(R Z6124 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z7172 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z275,Z4440,Z275,Z275⟩,⟨Z1350,Z5190,Z1350,Z1350⟩,⟨(R u48 Z2362 48),Z6713,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z506 u76 76),Z4760,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1733,Z5467,Z1733,Z1733⟩,⟨(R u113 Z2634 113),Z6891,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R (R Z7650 u92 92) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4924 u76 76) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1932,Z5706,Z1932,Z1932⟩,⟨(R u113 Z2953 113),Z7033,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3881,(R Z7838 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4226 u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R Z5064 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2251,(R (R Z6205 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3209,(R Z7200 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z309 15),Z4592,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R Z5232 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6747,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z7387,Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),(R Z4806 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6915 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3718,(R (R Z7680 u92 92) u118 118),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z759 15),(R Z4964 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1975 u118 118),(R Z5800 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2990,Z7062,Z2990,Z2990⟩,Z4016⟩⟩,⟨⟨⟨Z161,Z4332,Z161,Z161⟩,⟨Z1260,Z5110,Z1260,Z1260⟩,⟨(R (R Z2293 u76 76) u112 112),Z6428,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3257 127),Z7251,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4662 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),(R Z5257 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z6781 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R (R Z7454 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z622 15),Z4846,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1846,Z5565,Z1846,Z1846⟩,⟨(R u63 Z2814 63),(R Z6959 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7755,Z3763,Z3763⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z4984 u76 76) u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2121,(R Z5846 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7105 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5023 u76 76),Z973,Z973⟩,⟨Z2151,Z6044,Z2151,Z2151⟩,⟨(R u116 Z3099 116),(R (R Z7154 u40 40) u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4394 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1319 94),Z5163,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2345,(R (R Z6632 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3357,(R Z7292 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4742 u76 76),Z459,Z459⟩,⟨Z1659,(R Z5302 u84 84),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6864 u40 40) u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3589,(R (R Z7612 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z697 u30 30),(R Z4908 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1907,(R Z5632 u106 106),Z1907,Z1907⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z7014 u118 118),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3861,(R Z7813 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4198 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5045 u76 76),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2229,(R (R Z6144 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z286,Z4460,Z286,Z286⟩,⟨Z1381,(R Z5209 u84 84),Z1381,Z1381⟩,⟨Z2366,(R (R Z6724 u40 40) u104 104),Z2366,Z2366⟩,⟨Z3437,(R Z7342 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z510 u106 106),Z4767,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1737,(R Z5492 u106 106),Z1737,Z1737⟩,⟨(R u116 Z2679 116),Z6897,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3654,(R Z7655 u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4929 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,(R Z5768 u106 106),Z1942,Z1942⟩,⟨Z2965,(R Z7041 u92 92),Z2965,Z2965⟩,⟨(R Z3974 u76 76),(R Z7848 u118 118),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4234 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R Z5070 u84 84),Z1168,Z1168⟩,⟨(R u48 Z2255 48),Z6220,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7220 u40 40) u104 104),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z334 79),Z4610,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1410,(R Z5238 u84 84),Z1410,Z1410⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6752 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3498,(R (R Z7416 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z580,Z4817,Z580,Z580⟩,⟨Z1809,Z5546,Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R Z6920 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3726,(R (R Z7687 u92 92) u118 118),Z3726,Z3726⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4969 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5806,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3002,Z7067,Z3002,Z3002⟩,Z4032⟩⟩,⟨⟨⟨Z165,(R Z4342 u106 106),Z165,Z165⟩,⟨Z1283,Z5118,Z1283,Z1283⟩,⟨Z2303,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2303,Z2303⟩,⟨(R u63 Z3265 63),Z7256,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4676,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1483 94),(R Z5272 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7473 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z646 79),Z4862,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1853,(R Z5570 u106 106),Z1853,Z1853⟩,⟨(R u127 Z2834 127),(R Z6974 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3773,(R Z7764 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R Z915 u86 86),(R Z4989 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2133 u106 106),Z5956,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4086 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29651 ok29651)
