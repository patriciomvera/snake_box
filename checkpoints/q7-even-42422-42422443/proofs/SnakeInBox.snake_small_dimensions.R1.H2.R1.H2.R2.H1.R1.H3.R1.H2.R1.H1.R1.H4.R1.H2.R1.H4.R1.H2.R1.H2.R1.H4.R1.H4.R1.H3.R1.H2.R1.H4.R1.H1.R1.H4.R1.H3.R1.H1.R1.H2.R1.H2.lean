import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s34649 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 8707709960891962720276) (lf 90117)) (node (lf 2214797329) (lf 16644333688) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 138551351017536) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 1062950674377728056) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403029131) (lf 3293521) (lf 8117513241818613563434) (lf 10403029131)) (node (lf 25841409253391) (lf 7896107262643771342864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256589701136) (lf 9150566958536455831630) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7986896947) (lf 1098989372571549770) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 3506559) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 135801968320663) (lf 1116976278525575192) (lf 135801968320663) (lf 135801968320663)) (node (lf 2039961) (lf 134148203995144) (lf 2039961) (lf 2039961)) (node (lf 9445854497302812360888) (lf 846774590507466760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 1335340) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 14630469676) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 6936777489418304241676) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3359023) (lf 8707809040083765051412) (lf 1335435)) (node (lf 8265006124671490523280) (lf 119859854573658) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 1004423675799896124) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887652997286160605188) (lf 3293533) (lf 8707709977384637136946) (lf 9887652997286160605188)) (node (lf 12953444497) (lf 8265123208911926280208) (lf 12953444497) (lf 12953444497)) (node (lf 1810643) (lf 1135026961187209306) (lf 1810643) (lf 1810643)) (node (lf 8121131109) (lf 1062970465587028060) (lf 8121131109) (lf 8121131109))) (node (node (lf 702645114753925252) (lf 10939924496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 7379562406379015110684) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 891816085010481160) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 1008913530592428078) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 7600923349557583544374) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 8117450174931155845132) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 12282290311) (lf 6715299469142098378768) (lf 12282290311) (lf 12282290311)) (node (lf 981897982089117834) (lf 1008916275210747976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 990899676537126980) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3228009) (lf 8117414170323392626744) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832672917) (lf 76972189384712) (lf 14832672917) (lf 14832672917)) (node (lf 7986798679) (lf 801717702841434120) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 10469900316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846489067610) (lf 860280997248581652) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180221) (lf 1062977062656868360) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615890572) (lf 12483584058) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 9150512902146787754038) (lf 1597507) (lf 1597507)) (node (lf 893029) (lf 1099000916034355242) (lf 893029) (lf 893029)) (node (lf 3293443) (lf 6789167512429386874900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 6936804527508742930474) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1116971880478507024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 138552827412566) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 3252619) (lf 9003002001051137835064) (lf 2214731789)) (node (lf 11363716799950966112276) (lf 117657945423896) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16577650839) (lf 108864469516296) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 909808493555515400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 864780749122306076) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 12482723884) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 909808494965243924) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 6936723446222775697420) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 1008916278633300040) (lf 1826977) (lf 1826977)) (node (lf 13490495621) (lf 136351925076026) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 1062947375842844722) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 9002812830075578630164) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 8117450179329202356244) (lf 155659)) (node (lf 6509830161) (lf 1008919577168183374) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 9298086860234290741312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1099000916973879352) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3227987) (lf 9003001993354556440618) (lf 13624270987)) (node (lf 11745452199) (lf 113259361976336) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 9298276019115222040654) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 1004423677276291154) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 102265520676922) (lf 9003074065242245660740) (lf 1220629)) (node (lf 9076653869361651826838) (lf 900805692213264412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711753881) (lf 1004384090159480844) (lf 16711753881) (lf 16711753881)) (node (lf 8255332411) (lf 1062947375842476040) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069837) (lf 117660831105068) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551351550138) (lf 16912449580) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 1004406082137194534) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 6936804511016068513804) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 8707908119275567382548) (lf 7158066364012550996100)) (node (lf 368645) (lf 123156241973344) (lf 368645) (lf 368645)) (node (lf 15638012103) (lf 136352864600136) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1062952873400983612) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3408225) (lf 9002893911361545863218) (lf 702640716170477700)) (node (lf 3959873587) (lf 9298167898639304491024) (lf 3959873587) (lf 3959873587)) (node (lf 16443482323) (lf 122604942254092) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 1062977068226936936) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 981891930814890000) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 9150449837458353291292) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 990868890211549196) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 1098981670956531720) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914654638229) (lf 878304194132918326) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601592) (lf 109963377180726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 1004411579963850794) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 8707854071681992327180) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8560136018197622521894) (lf 1105927)) (node (lf 1908903) (lf 8264825971336519286800) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 1135017065582559304) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 1044957722250641476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745239183) (lf 3178861) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 499763) (lf 8264979098121896673304) (lf 499763) (lf 499763)) (node (lf 1761367) (lf 122605478772744) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 891789696731021320) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 963859940656201752) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 9150548916650155622428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846489067548) (lf 828743699524943892) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224653501) (lf 6272559594774731063308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778273) (lf 1135009371618508858) (lf 778273) (lf 778273)) (node (lf 680003) (lf 7379562422871689527354) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 882810542271004722) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9739988966106397196292) (lf 3342663) (lf 8707691958588081111082) (lf 9739988966106397196292)) (node (lf 4094009387) (lf 100065222246416) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 138553095848026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1062972120894373958) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3473785) (lf 8560172059089269456956) (lf 1204243)) (node (lf 65424633258023) (lf 136349643374616) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843415) (lf 122609103093768) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 1098959680723648520) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 12885426220) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 990873288258060308) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 8560036924712169029644) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 1135017070347386952) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 7600959383852160712768) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 1099000916571226162) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 7453313349478921994260) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7453376399873705295892) (lf 1204357)) (node (lf 12953329821) (lf 1135020368882270286) (lf 12953329821) (lf 12953329821)) (node (lf 4899528773) (lf 9150566950839874437184) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 891817742196850748) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7231952437086679138354) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 9664593936) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 9298140915524447191126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 1062964968028889170) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 819744752043212816) (lf 8117513259410799607882) (lf 10182728842672787832836)) (node (lf 3825655833) (lf 1134992876326191132) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978131) (lf 1004403881369075724) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599027) (lf 891813885987192840) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 123158389325868) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551351550108) (lf 7600959373956556062766) (lf 138551351550108) (lf 138551351550108)) (node (lf 942147) (lf 1004418176765280294) (lf 942147) (lf 942147)) (node (lf 2105473) (lf 8117396131735627300876) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73733) (lf 3359031) (lf 6936741474914936373286) (lf 73733)) (node (lf 56628540203047) (lf 1135030264486920288) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 927851481917931592) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798148) (lf 3162467) (lf 9002920932959310135346) (lf 85771571798148)) (node (lf 32439284424723) (lf 8264843990133075312664) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400341) (lf 107764958093380) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 1099005860212703327) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 107212048302096) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 8265042150715703230492) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 1098986069003108360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 963877534855512118) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559225) (lf 9298059833138968330294) (lf 12953559225) (lf 12953559225)) (node (lf 8929278100447367282850) (lf 1004423674591936554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 9003074034455920082956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707755006783841157158) (lf 4764803079)) (node (lf 32438747504683) (lf 8043483056850111528976) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302181903) (lf 123159127523406) (lf 5302181903) (lf 5302181903)) (node (lf 16913375466) (lf 1098986069003329604) (lf 16913375466) (lf 16913375466))) (node (node (lf 11745222791) (lf 3285391) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 499769) (lf 8265006119719660945432) (lf 499769) (lf 499769)) (node (lf 12618104422856248672278) (lf 105015306240008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1098955282677071880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 1116999920173121560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 1116978477548830748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 860290892853379092) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 7231790286609372577804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 188431) (lf 927848738507571264) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1004411580500721714) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 9002776801278559600660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3260747) (lf 8560136020396645777450) (lf 1138699)) (node (lf 59927477723179) (lf 105562780467216) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096335) (lf 16643981424) (lf 7584096335) (lf 7584096335)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3219847) (lf 8560199080687033729084) (lf 5570256915)) (node (lf 101717107957927) (lf 9150512885654113337368) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255881) (lf 122610311200776) (lf 15101255881) (lf 15101255881)) (node (lf 141303956283625) (lf 1098969576328445960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 13422362668) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 1044957719029415956) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 6936741460621285212172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 14362632278) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 9150485886046581620800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 891813887665029176) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 8707691946493453205524) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 8117477200926966628372) (lf 1204359)) (node (lf 15100813465) (lf 1117010368419266646) (lf 15100813465) (lf 15100813465)) (node (lf 4899528713) (lf 9298167925027583557696) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 1004413780195098684) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3178845) (lf 9002839868166017318962) (lf 24740957921293)) (node (lf 131403384971407) (lf 9150512881256066826256) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309248211) (lf 1008926170815397978) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 864780748316999696) (lf 9003056064037875679324) (lf 86321931657349)) (node (lf 66524279136281) (lf 7379535384781250838556) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 882782499154460684) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 1044936275599491080) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 138549404860460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1062972118746890278) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7231970430594467725324) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 7231925408891845099558) (lf 4630618117)) (node (lf 1324114369164140550) (lf 138551552344176) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291233317385788735498) (lf 8265123239698251857992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712109) (lf 909834883244310596) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301739535) (lf 3309923) (lf 9003056040948131495986) (lf 5301739535)) (node (lf 837769598262853778) (lf 7084369463003828371480) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2007237) (lf 127558314950719) (lf 2007237) (lf 2007237)) (node (lf 8121147507) (lf 1099008066416705644) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429659287) (lf 107212584615960) (lf 14429659287) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 113260167282716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 1098955282677751820) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1098989367538040840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 107214598438966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559293) (lf 123157516910646) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1062942977796333610) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 7231871355800711905300) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 7453286339975785627690) (lf 4765048839)) (node (lf 102816082649227) (lf 819734300642869264) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 119861129461846) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3539313) (lf 8117477220718175928376) (lf 1187857)) (node (lf 499733) (lf 7600959361861928157208) (lf 499733) (lf 499733)) (node (lf 16577650899) (lf 122608163454984) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 828743699054886920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 107212853051420) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575931) (lf 1008901980485435436) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1004410478975811604) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 9002677717688710758412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 13423108168) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 9298059835337991585850) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1004423675128807474) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 7305712375291212873748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885902347) (lf 3178833) (lf 8707746001783609655338) (lf 2885902347)) (node (lf 7315234829) (lf 864770300809052176) (lf 7315234829) (lf 7315234829)) (node (lf 6510157841) (lf 8265105228598277226574) (lf 6510157841) (lf 6510157841)) (node (lf 1990771) (lf 1044946171204460618) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3359103) (lf 8707854098070271393852) (lf 12013707411)) (node (lf 135802102669463) (lf 9298140881439586730008) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040033) (lf 129755190755336) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 1044928579017981960) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 107214597963820) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 109958679560236) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450695200) (lf 1098983322371915796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8560054939110678544396) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 15033983072) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 119859653066816) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 945857083193573432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 7453331363877431509012) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 9002857866071852417044) (lf 155653)) (node (lf 4362346521) (lf 16643981379) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151111) (lf 8265069192104676802624) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 1062972119954849848) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476770955) (lf 3342673) (lf 9002956957358282653738) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 8043681215233716191248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271052682723344) (lf 9150593980134220103758) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8255332435) (lf 1098989367538212938) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161240211) (lf 3539327) (lf 8560181070686570725444) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1134990677303492632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950537) (lf 134155384815624) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 882803388063301640) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 548908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 15033172012) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 1004400584578973734) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 8560090967907697573900) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3408175) (lf 9002956945263654748180) (lf 1597579)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 119860189937736) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1044940129527726140) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3342685) (lf 9002857882564526833714) (lf 86321394720907)) (node (lf 1581201) (lf 9298140877041540218896) (lf 1581201) (lf 1581201)) (node (lf 1728709) (lf 1117015860944175200) (lf 1728709) (lf 1728709)) (node (lf 8389566565) (lf 1062972122370768988) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 105563585773596) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 1004413776973873164) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 990895278289027080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 107214061568046) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 8265006136212335362102) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 828755794152849450) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 8560172032700990390284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707691956389057855526) (lf 13221601413)) (node (lf 15503646887) (lf 7084234350616960499728) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 9150593976835685220424) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429734148749317144620) (lf 1004423676336767044) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301985295) (lf 3309929) (lf 8560136028093227171896) (lf 5301985295)) (node (lf 466995) (lf 819738702581776408) (lf 466995) (lf 466995)) (node (lf 16443482261) (lf 122604941836296) (lf 16443482261) (lf 16443482261)) (node (lf 7986667575) (lf 828739301008310280) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 900827138058944536) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 136349911810076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567305453124927516) (lf 1004396185324437524) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719085) (lf 1099005860212703240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 860288695843356722) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 6936741465019331723284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 7231952432688632627242) (lf 13356032135)) (node (lf 1053937981793255562) (lf 95667175669776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 123159932829786) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1044957722384859206) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3375481) (lf 8707908139066776682552) (lf 9731956877)) (node (lf 1499191) (lf 119856968712216) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 108858027065352) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 990873288056143880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393365) (lf 10940022812) (lf 12416393365) (lf 12416393365)) (node (lf 4094124061) (lf 1008908577555300396) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 1004413777510744084) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 7231871351402665394188) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 1008916280780783688) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 138550948364346) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 1062972119552196658) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 6936804515414115024916) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9518817189505810874372) (lf 3326245) (lf 8560172037099036901396) (lf 9518817189505810874372)) (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 8043744292016778559552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 882810542942093372) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3277139) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 11745452175) (lf 117657408552976) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 8265123247394833252438) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 1044950575089516626) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893651) (lf 878287698908119056) (lf 8560235114981610897478) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 10469343260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867253129368) (lf 1004393985764278284) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255266907) (lf 1098976173398310920) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521677) (lf 119857706909740) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 1008926169741606956) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1004410480183771174) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 7231952416195958210572) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3277107) (lf 9003056024455457079316) (lf 1089541)) (node (lf 827437) (lf 123158389456992) (lf 827437) (lf 827437)) (node (lf 15638012101) (lf 138551887888456) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1062972120223285308) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174300680324) (lf 3440993) (lf 8560181060790966075442) (lf 79174300680324)) (node (lf 7717969971) (lf 1116971880479064080) (lf 7717969971) (lf 7717969971)) (node (lf 14832787605) (lf 122605479125012) (lf 14832787605) (lf 14832787605)) (node (lf 16980549875) (lf 1062977062656868447) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 1008895936393117712) (lf 5838675991) (lf 5838675991)) (node (lf 16711622839) (lf 9298023790048298139676) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1004423672578670604) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889492573) (lf 891820483057057800) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914654638221) (lf 864791194952532022) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 8265042165009354391606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 909820589593149482) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 9003001976861882023948) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 8707709970787567370278) (lf 1006706695)) (node (lf 1908921) (lf 9150269686876188377104) (lf 1908921) (lf 1908921)) (node (lf 5302214727) (lf 9298276015816687157320) (lf 5302214727) (lf 5302214727)) (node (lf 138554371817700) (lf 1062957277017636932) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892722831) (lf 3195245) (lf 8117450199120411656248) (lf 13892722831)) (node (lf 417813) (lf 7379562404179991855128) (lf 417813) (lf 417813)) (node (lf 65426781003847) (lf 122606686879752) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 990868890009567240) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 963877532842246168) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 981870488190664732) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 860288693830090772) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 6567707499954620760076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 1135014320964337722) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 882803389875388466) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 8117333085738890510356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 9002839863767970807850) (lf 9740205138888510980100)) (node (lf 3020251149) (lf 9150404794865009737744) (lf 3020251149) (lf 3020251149)) (node (lf 6510207049) (lf 15033303136) (lf 6510207049) (lf 6510207049)) (node (lf 1076488969238724782) (lf 1098987173548294214) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422724115) (lf 3506553) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 65424633159703) (lf 138548666662936) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761481) (lf 115455096930312) (lf 1761481) (lf 1761481)) (node (lf 136905775554745) (lf 801731996492808200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 3959660571) (lf 3959660571)) (node (lf 4362575917) (lf 1008911876090232876) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1004423673115541524) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 8707610877302113878028) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 13825761358) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 8043681241621995257920) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 882806688410271800) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 7748461254658811691028) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 8117459186528457113620) (lf 1335429)) (node (lf 15100813469) (lf 981902379597906006) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 9298140903429819285568) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 891816086688284732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 3490135) (lf 8117396152626348228658) (lf 1155085)) (node (lf 16040452239) (lf 136349106503696) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 1008923971792142422) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 1062972121699680338) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657363) (lf 878301992559493136) (lf 9003074068540780544074) (lf 86321931657363)) (node (lf 8120639543) (lf 7379481341585722294300) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 846753702135431180) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 909828284765110280) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 10939662380) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 13060808272824844976194) (lf 1004423674323501094) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067577) (lf 8560117989505461846028) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8707628905994274553894) (lf 4630585349)) (node (lf 1324087980348203014) (lf 136350381572208) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12175256455500754599946) (lf 8043744296414825070664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 891820491177246788) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3195235) (lf 8707854092572713254962) (lf 1171471)) (node (lf 11289920815357227327506) (lf 10200907800) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1810629) (lf 122608834625599) (lf 1810629) (lf 1810629)) (node (lf 16980549861) (lf 1099005867393450088) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 1134996725959720976) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 900805694897848348) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 945864778902454280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 981891933365026870) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 113261912113206) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 1044940128319766570) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 6567788569145960087572) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 9003074048749571244070) (lf 2617368583)) (node (lf 58827831894059) (lf 8264843985735028801552) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 13825343566) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 1099000917779185732) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892706439) (lf 3375473) (lf 8117459206319666413624) (lf 13892706439)) (node (lf 466965) (lf 864774698855563288) (lf 466965) (lf 466965)) (node (lf 12618104422856248573974) (lf 122607492284424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 747678904554258440) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 1134996726496591896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 1134992876326748188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1004406080929234964) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 8117234002149041668108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778263) (lf 107215269527616) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 8043681238323460374586) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 909832140035276850) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 6789203541226405904404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2885787659) (lf 3293515) (lf 8707709972986590625834) (lf 2885787659)) (node (lf 59926403964941) (lf 7600923328666862616592) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510206993) (lf 16912449648) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 990902975072010314) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3391869) (lf 9002920938456868274236) (lf 5570453523)) (node (lf 101717107957911) (lf 9298086838244058185752) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950551) (lf 127556167467016) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 828755793682972680) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 927851479636181036) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 1062954525352886292) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 7231889365801174908940) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 14362894422) (lf 1826959) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 9298059838636526469184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 9002839851673342902292) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 8707773011286746021908) (lf 1335431)) (node (lf 12953329809) (lf 1135024766928781398) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 1116998268758130752) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 945859282216828988) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887580933094851559428) (lf 3195229) (lf 7231970451485188653106) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 8043744265628499492880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 8121131123) (lf 1044956072647655516) (lf 8121131123) (lf 8121131123))) (node (node (lf 10537345173) (lf 878307490117713936) (lf 9003074078436385194076) (lf 10537345173)) (node (lf 4362543129) (lf 102265050841116) (lf 4362543129) (lf 4362543129)) (node (lf 67626072694811) (lf 1004410478438940684) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 1062950674377408520) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 138551552344108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1008901981559586862) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1098983323579875366) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 8560136003903971360780) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 172037) (lf 3440955) (lf 8707664934791293583398) (lf 172037)) (node (lf 12282355879) (lf 1135043456478969976) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 981894677446475848) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 1004413780731969604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154239499) (lf 3342691) (lf 9003074055346641010738) (lf 3154239499)) (node (lf 1089973376620322978) (lf 7379517368183718068248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1613973) (lf 129757338239039) (lf 1613973) (lf 1613973)) (node (lf 8121147495) (lf 666609712007053320) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 117658213859356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1099000914021089292) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 990907372917112840) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939732) (lf 1135007172595253302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526433) (lf 12214730806) (lf 12953526433) (lf 12953526433)) (node (lf 860261) (lf 1062972119015325738) (lf 860261) (lf 860261)) (node (lf 3219847) (lf 8707610881700160389140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7748434245155675324458) (lf 11208351879)) (node (lf 129205167055019) (lf 864770297587662864) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 123159664394326) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 3195253) (lf 8707773031077955321912) (lf 9346855575561)) (node (lf 958525) (lf 8265042148516679974936) (lf 958525) (lf 958525)) (node (lf 14430134423) (lf 107764957872136) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 846758097832804360) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 819744752848519196) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026797) (lf 12214255660) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 891817739512496148) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 6272640659568023879692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 13423370312) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 119859250413626) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1044940128856637490) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 7453286327881157722132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033385995) (lf 3211601) (lf 8117459198623085019178) (lf 5033385995)) (node (lf 59927477723149) (lf 9150449830861283524624) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583899665) (lf 9298122896727891165262) (lf 7583899665) (lf 7583899665)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3383707) (lf 9003002003250161090620) (lf 14161191059)) (node (lf 100617327796375) (lf 1008889886931681304) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843353) (lf 129749620613128) (lf 1843353) (lf 1843353)) (node (lf 17249018089) (lf 1062942977795899400) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111123) (lf 102265520603180) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 1135017065582231596) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 1098959680724262932) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 8707628891700623392780) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1335408) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 123158187999296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1004423675531460664) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 7748479269057321205780) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 7305793440084505690132) (lf 90119)) (node (lf 6509830169) (lf 16644595832) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 927847083871420480) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044872) (lf 1098983324787834936) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624254603) (lf 3162451) (lf 8560280135584721895466) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 8265042144118633463824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890682896) (lf 9298167932724164952142) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 89620667195420) (lf 8707908145663846449220) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 837755296490553372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101141145) (lf 860268902083624972) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 891810587452260360) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1597484) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 917548) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 860288695038050342) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 8707664920497642422284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3440943) (lf 8707854076080038838292) (lf 1335443)) (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 123158724870216) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1044938474623066172) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3318163) (lf 7305793456577180106802) (lf 86321394720901)) (node (lf 12886327440) (lf 1008885488885170192) (lf 12886327440) (lf 12886327440)) (node (lf 2007251) (lf 1135030259722092640) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250681444) (lf 1098999263142862940) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 927831143100301328) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719513) (lf 8265006121918684200988) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 945832893937762316) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1044938474622779400) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 864791191529979958) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 882798991828877354) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 8707745985290935238668) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 9002839861568947552294) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 83572547584016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 9298167929425630068808) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314407980) (lf 1044942878508122180) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956875) (lf 3342697) (lf 8707709980683172020280) (lf 9731956875)) (node (lf 3825623061) (lf 9150404799263056248856) (lf 3825623061) (lf 3825623061)) (node (lf 16443285653) (lf 105013292728328) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 846753699786227720) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 138548935098396) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861148) (lf 860285395295158292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 1099008059235991560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270359) (lf 102265521045562) (lf 270359) (lf 270359)) (node (lf 581699) (lf 9150593966940080570422) (lf 581699) (lf 581699)) (node (lf 958565) (lf 860290894866645042) (lf 958565) (lf 958565)) (node (lf 3326211) (lf 7231889370199221420052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 891803995751956615) (lf 3260743) (lf 7305739408983605051434) (lf 891803995751956615)) (node (lf 1053944578863022218) (lf 7084369458605781860368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 14630649946) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3424633) (lf 9003074058645175894072) (lf 10805715085)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 122608834625544) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125199416) (lf 1044916484389896200) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416458905) (lf 13087506460) (lf 12416458905) (lf 12416458905)) (node (lf 8389107771) (lf 1135009369000722476) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 945837291984273428) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 109962102440008) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 1008908578629353530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7231952420594004721684) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8707745989688981749780) (lf 1106053)) (node (lf 10805813401) (lf 113260637323342) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 8265123235300205346880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 882808887433527356) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624369291) (lf 3342675) (lf 9003074050948594499626) (lf 13624369291)) (node (lf 16040452267) (lf 119856431841296) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 981902374027870294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 1044950569250971730) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 89619861700624) (lf 9003002008747719229510) (lf 15944596496389)) (node (lf 1515577) (lf 981870486713892892) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 846777889042399240) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 119859854393388) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1135026961187029036) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843843) (lf 1004411579695415334) (lf 843843) (lf 843843)) (node (lf 1958079) (lf 7305739392490930634764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3391797) (lf 9003074038853966594068) (lf 872488965)) (node (lf 160535408902148) (lf 1117015865977405536) (lf 160535408902148) (lf 160535408902148)) (node (lf 127556839325892) (lf 8043708267617806041160) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 1098983325056270396) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771571798154) (lf 3490145) (lf 9002902918560800620594) (lf 85771571798154)) (node (lf 3959840787) (lf 7084252369413516525592) (lf 3959840787) (lf 3959840787)) (node (lf 16443400389) (lf 122606687084582) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028069) (lf 1062977070374420584) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 1008913528579162128) (lf 3691175955) (lf 3691175955)) (node (lf 12953526425) (lf 109961632350236) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 1044940126306500620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1044942872669356040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 900827140072210486) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 900819988549009462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 1004413778987139114) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 8707908114877520871436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 9002857875967457067046) (lf 1543577607)) (node (lf 15570763942) (lf 7084252365015470014480) (lf 15570763942) (lf 15570763942)) (node (lf 7449731147) (lf 117661569302606) (lf 7449731147) (lf 7449731147)) (node (lf 138554371817700) (lf 1062957271447494724) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 3244397) (lf 8560172056890246201400) (lf 11745222795)) (node (lf 958515) (lf 105563317338136) (lf 958515) (lf 958515)) (node (lf 47834326425623) (lf 105014769303560) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1044912086343319560) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 89620399128600) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 9150566931048665137180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1004403881905946644) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 6789068428839538032652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221199) (lf 12886237248) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1004410480989077554) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 8560054943508725055508) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 7231970447087142141994) (lf 9740205143286557491204)) (node (lf 7315234859) (lf 102264245534736) (lf 7315234859) (lf 7315234859)) (node (lf 7583948873) (lf 136354475212896) (lf 7583948873) (lf 7583948873)) (node (lf 7584211053) (lf 1098987168514957382) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570207763) (lf 3539321) (lf 9002893916859104002108) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 8265069170114444247064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040023) (lf 122609640030216) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 828753594659684360) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 89620667564060) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 105560632983596) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 1044940126843371540) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 9002758782482003574796) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 13825065027) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 8265042170506912530496) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1004410481391730744) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 8117396136133673811988) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8560181044298291658772) (lf 1597573)) (node (lf 10805780625) (lf 1008923977362178134) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1004411581171810364) (lf 1925227) (lf 1925227))) (node (node (lf 24740152582155) (lf 3539287) (lf 8560118010396182773810) (lf 24740152582155)) (node (lf 96218744414351) (lf 138548129792016) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 9150593984532266614870) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 837759150552727568) (lf 9003074072938827055186) (lf 10268876947)) (node (lf 35737953558553) (lf 7379517370382741323804) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 1004406080392364044) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 945857082320945160) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 136350381572140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 123156980039726) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1044957720237375526) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8707691942095406694412) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 6789203551122010554406) (lf 1409392645)) (node (lf 1324114369164197927) (lf 136352529055856) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12175328513094792527882) (lf 8265105225299742343240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 891820484734795844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973579) (lf 3228003) (lf 9003001997752602951730) (lf 1140973579)) (node (lf 102816619585683) (lf 83570400264216) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007261) (lf 122609103093823) (lf 2007261) (lf 2007261)) (node (lf 1135043461982863588) (lf 1099008064269221996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 9150485866255372320796) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 1044943972181000200) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 1008913531129298998) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197728441) (lf 117659958689846) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1044928579018416170) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 6789203553321033809962) (lf 4764852231)) (node (lf 10994736874783114616842) (lf 9150287701274697891856) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 43435743043599) (lf 136353267253326) (lf 43435743043599) (lf 43435743043599)) (node (lf 16913375460) (lf 1004413780866187334) (lf 16913375460) (lf 16913375460))) (node (node (lf 13892968591) (lf 3457393) (lf 8560181064089500958776) (lf 13892968591)) (node (lf 958521) (lf 9150449835259330035736) (lf 958521) (lf 958521)) (node (lf 103367511432038389123694614) (lf 122607894986760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 765693303332175880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598984) (lf 1135014318682636312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 900815587817930796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 882810540257738772) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 8559955859918876213260) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778255) (lf 1116999922857476160) (lf 778255) (lf 778255)) (node (lf 1459221259681833026) (lf 8265042167208377647162) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1099008067021611204) (lf 1004413779524010034) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 6936777493816350752788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033271307) (lf 3342667) (lf 9002857878166480322602) (lf 5033271307)) (node (lf 4094009357) (lf 7896071233846752313360) (lf 4094009357) (lf 4094009357)) (node (lf 7583948817) (lf 138555109113976) (lf 7583948817) (lf 7583948817)) (node (lf 8657969261) (lf 1004423676739420234) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 3416479) (lf 8560235109484052758588) (lf 10134659219)) (node (lf 135802102669491) (lf 8043744270026546003992) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868617) (lf 127550328922120) (lf 16711868617) (lf 16711868617)) (node (lf 141303956283577) (lf 846770192460890120) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 981894675969933356) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838173) (lf 1062930883168428052) (lf 8657838173) (lf 8657838173)) (node (lf 2105591) (lf 7305676342096147333132) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 15033720928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 113262583201856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 909832140437930040) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7231970434992514236436) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 9002920916466635718676) (lf 1597575)) (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 1135012667536048192) (lf 7047028805) (lf 7047028805)) (node (lf 8255266891) (lf 1004418178241675324) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652990688889487364) (lf 3244381) (lf 8117414167024857743410) (lf 9887652990688889487364)) (node (lf 1581231) (lf 9150548910053085855760) (lf 1581231) (lf 1581231)) (node (lf 120410953375891) (lf 9298167939321234718810) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566579) (lf 1044956066809110620) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268876933) (lf 900809545336029200) (lf 9003074085033454960744) (lf 10268876933)) (node (lf 8120705081) (lf 8264979100320919928860) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825607806998102042) (lf 891817738975625228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 1098979471933243400) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 102266795671606) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1098969576328912934) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8707709956493916209164) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 9002812839971183280166) (lf 4630683653)) (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 120410416439435) (lf 9150566955237920948296) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722662957) (lf 945863680263340100) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5301723147) (lf 3178857) (lf 7231970454783723536440) (lf 5301723147)) (node (lf 1089971177395601554) (lf 100065759117336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2007189) (lf 129755190755423) (lf 2007189) (lf 2007189)) (node (lf 8121147479) (lf 747674506507681800) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 837759151089598488) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 119857237147676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 860278798225293332) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 1044950569250865160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559289) (lf 136351656640566) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 1098983323848310826) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 9002758786880050085908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 8117369126630537445418) (lf 13355835527)) (node (lf 129204361715851) (lf 900799095143497744) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 14362214486) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 990900782491205702) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143082815497) (lf 3277173) (lf 8560280143281303289912) (lf 18143082815497)) (node (lf 7852236821) (lf 900803495874592792) (lf 7852236821) (lf 7852236821)) (node (lf 16577650887) (lf 107758515421192) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 882786895388639240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393367) (lf 878301993364799516) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026781) (lf 100063074762796) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 1004411578487455764) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 6567788564747913576460) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 927851487487967304) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 123157785346106) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8560090972305744085012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033517067) (lf 3244369) (lf 8707755008982864412714) (lf 5033517067)) (node (lf 11068532865973856059404) (lf 109960827043856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096273) (lf 8265123242996786741326) (lf 7584096273) (lf 7584096273)) (node (lf 7852679219) (lf 1062960569982378058) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3408255) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 135801968418983) (lf 9150593950447406153752) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040009) (lf 129757338238984) (lf 2040009) (lf 2040009)) (node (lf 17249018041) (lf 1098971775351734280) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 107214866432044) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 13825065004) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821409) (lf 1099000914557960212) (lf 17248821409) (lf 17248821409)) (node (lf 2056439) (lf 9002776796880513089548) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 917571) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 12885819456) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 1044940129259290680) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 8117414150532183326740) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 7453367392674450538516) (lf 155655)) (node (lf 4362346513) (lf 16912769148) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 9150512907644345892928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028488) (lf 1098979471933562936) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476787339) (lf 3195219) (lf 8707854088174666743850) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 900799097828081680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1117005965339525198) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 10939293740) (lf 9003056050843736145988) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 864776894657429532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950489) (lf 666609717040283660) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 1044932977064558600) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 117658683621420) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565801365660) (lf 16643981356) (lf 105565801365660) (lf 105565801365660)) (node (lf 827459) (lf 1004403883113906214) (lf 827459) (lf 827459)) (node (lf 2023647) (lf 9002812825677532119052) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3457327) (lf 9003001981259928535060) (lf 1597587)) (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 13422690376) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1044957721713770556) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8560172053591711318066) (lf 702640716170477700)) (node (lf 1466419) (lf 9150593946049359642640) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 1135043453861691504) (lf 1728661) (lf 1728661)) (node (lf 139104933028083) (lf 1099000919389798492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 927848735286345744) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184567) (lf 864776897878818844) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855819) (lf 1004418175020449804) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 1062952873400696840) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 88521223348365) (lf 837769597188259894) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 9150449851752004452406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 1004410480452206634) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 8707754992490189996044) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 107762072780933) (lf 3408193) (lf 7231970444888118886438) (lf 107762072780933)) (node (lf 1515687) (lf 7895891089861657165840) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 1117002666804641864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 1044942872669577284) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956871) (lf 3391851) (lf 9002857885863061717048) (lf 9731956871)) (node (lf 7852204083) (lf 102264782405656) (lf 7852204083) (lf 7852204083)) (node (lf 1098999269451923604) (lf 81370235961352) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 882782497342062600) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 8043708243428550230044) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287716380) (lf 1004400583371014164) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224653533) (lf 6124985642184786214924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 1116994973108994106) (lf 270351) (lf 270351)) (node (lf 614467) (lf 1116992771199991862) (lf 614467) (lf 614467)) (node (lf 827461) (lf 846774592856358962) (lf 827461) (lf 827461)) (node (lf 3350935) (lf 7305676346494193844244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 8117396148228301717546) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 7379517363785671557136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 136354072559706) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170764) (lf 3449251) (lf 7305793462074738245692) (lf 87970662170764)) (node (lf 30239992635415) (lf 10201464856) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 111063492804616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1062930883167813640) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828750302635278484) (lf 981891931620196380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064438813) (lf 900825483422728236) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1004418175557320724) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 7453232280287582666764) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 109964249923656) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098976173398679602) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 7305739396888977145876) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9002893894868871446548) (lf 1138821)) (node (lf 10805813393) (lf 113262784806990) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 981890279399964736) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1004410481660166204) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624500363) (lf 3359063) (lf 6936804531906789441586) (lf 13624500363)) (node (lf 11745419407) (lf 123154966773776) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 1044957723190165586) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946361877) (lf 107212047745040) (lf 9003056051943247773766) (lf 1946361877)) (node (lf 4362543159) (lf 1008892084880769052) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 1004400582834143244) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 882806686598234120) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 123156241842220) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 109962840309806) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 7453313345080875483148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 6789167522324991524902) (lf 1409359877)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1098981670956818492) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 3514795) (lf 8707773027779420438578) (lf 85771370446980)) (node (lf 7718002739) (lf 85772107743256) (lf 7718002739) (lf 7718002739)) (node (lf 14161584277) (lf 122608700391487) (lf 14161584277) (lf 14161584277)) (node (lf 16980582645) (lf 1099005865245966440) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659603) (lf 89619862257680) (lf 5838659603) (lf 5838659603)) (node (lf 16711688377) (lf 8043681221830785957916) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 1062957271447273480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 12215148598) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 9150485880549023481910) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 1004418177033715754) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 9003056020057410568204) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 1400875) (lf 85771570872336) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 119860592590926) (lf 7449731143) (lf 7449731143)) (node (lf 15906717924) (lf 1098986074036666436) (lf 15906717924) (lf 15906717924))) (node (node (lf 13892706443) (lf 3342701) (lf 8707746009480191049784) (lf 13892706443)) (node (lf 7852154901) (lf 7600923333064909127704) (lf 7852154901) (lf 7852154901)) (node (lf 12618104422856248672326) (lf 122606955347976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 1062926485121237000) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188937) (lf 107212585173016) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029098) (lf 9298167905236374257692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 846758098034458644) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 6936642381429482881036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778267) (lf 13087801408) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 864793390553235514) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 891817741525762098) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8707628896098669903892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143287027277828) (lf 3244363) (lf 7748479281151949111338) (lf 9740205143287027277828)) (node (lf 33538124898317) (lf 7896044212248988041232) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198289) (lf 138553498501216) (lf 5302198289) (lf 5302198289)) (node (lf 7584211049) (lf 1099000917913403462) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570224147) (lf 3187075) (lf 8560181066288524214332) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 927825093638864920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761433) (lf 120952655151112) (lf 1761433) (lf 1761433)) (node (lf 16712130745) (lf 846767993437601800) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 107212853608476) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 1135012667535654956) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 1044916484390510612) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 6789167508031340363788) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 13826023502) (lf 1826967) (lf 1826967)) (node (lf 56630687883271) (lf 900825486107148352) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 891817741928415288) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8560117993903508357140) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 9002902902068126203924) (lf 1138823)) (node (lf 12953329817) (lf 117660831318102) (lf 12953329817) (lf 12953329817)) (node (lf 7047028807) (lf 9150593972437638709312) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 909830485197799484) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957888523) (lf 3490139) (lf 8707691962986127622194) (lf 24740957888523)) (node (lf 131403384971431) (lf 8043708236831480463376) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698602707) (lf 1135024762163953750) (lf 14698602707) (lf 14698602707)) (node (lf 16309182643) (lf 1098993765584724050) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 8707908158857985982556) (lf 10537312403)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 882810539720867852) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 990893079265738760) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 136352529055788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 11677859886) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1062940778773078054) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 9002839847275296391180) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 106501) (lf 3359035) (lf 6936777503711955402790) (lf 106501)) (node (lf 1324114368627269638) (lf 138549404860528) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12175328519691862294538) (lf 963880278936961096) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3260771) (lf 8707908135768241799218) (lf 3154255887)) (node (lf 133603213631667) (lf 95667712540696) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810581) (lf 122609640030271) (lf 1810581) (lf 1810581)) (node (lf 2023543) (lf 1099008059235991647) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 89620398571544) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 9298059818845317169180) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1098983321835044876) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1098987168514752520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 100066497790006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559201) (lf 119858981978166) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 1044957720505810986) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 6936723450620822208532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 6936777505910978658346) (lf 4764917767)) (node (lf 10994736881380184383498) (lf 9297861653864642740240) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100949364644899552838074382) (lf 138552290541646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 945864786217418822) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 8707755016679445807160) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 109961363914776) (lf 7852204053) (lf 7852204053)) (node (lf 14430134471) (lf 105015977410568) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 801722100888010760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345582600) (lf 89620667007004) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 11677319212) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 882786897200971796) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 8707529812508821061644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 1135012670153392192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459205866317692932) (lf 900822187572265018) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 7231925398996240449556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885804043) (lf 3490127) (lf 8560172049193664806954) (lf 2885804043)) (node (lf 7315365933) (lf 8265006115321614434320) (lf 7315365933) (lf 7315365933)) (node (lf 7584096329) (lf 8043744299713359953998) (lf 7584096329) (lf 7584096329)) (node (lf 13577380161132323242088) (lf 1044946177043005514) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3539325) (lf 8560280145480326545468) (lf 10403094675)) (node (lf 101717107859607) (lf 8265123213309972791320) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 127558314950664) (lf 1843401) (lf 1843401)) (node (lf 16712114409) (lf 882798990016725000) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698127515) (lf 100066497314860) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 1008916274136809516) (lf 4094009373) (lf 4094009373)) (node (lf 6510321697) (lf 1062972117538930708) (lf 6510321697) (lf 6510321697)) (node (lf 2105583) (lf 8117333081340843999244) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 7305757411287486660628) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 8117513229723985657876) (lf 1204363)) (node (lf 15101075617) (lf 119857707090010) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 113263120072776) (lf 4899512329) (lf 4899512329)) (node (lf 7181262891) (lf 990895278490615868) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 8560136024794692288562) (lf 9887652997285959254020)) (node (lf 1433745) (lf 9298122862643030704144) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 1117012562409291866) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 1044957723861254236) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537312389) (lf 900827137522073616) (lf 10537312389) (lf 10537312389)) (node (lf 8120639513) (lf 837755300114546716) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 1004411577950584844) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 882808885621522440) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 11678277678) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 7379562420672666271798) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1099000915765919782) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 9002857861673805905932) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 565253) (lf 3506491) (lf 6936804525309719674918) (lf 565253)) (node (lf 15503581351) (lf 5756068777307456864272) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 9298140907827865796680) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930605) (lf 1004418178778546244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154239495) (lf 3211625) (lf 7305757431078695960632) (lf 3154239495)) (node (lf 1089973376418857106) (lf 7600878297068635340824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443482309) (lf 134153237332063) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 765688905285599240) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 864780748853870616) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 123155772080156) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1004393986301149204) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 1098999263142838280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414155484147122316) (lf 864793393975787578) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 8265069186607118663734) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693637) (lf 1098971775352168490) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 6567806583544469602324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 9002812842170206535722) (lf 11208417415)) (node (lf 837765199679471754) (lf 9664036880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 136353804124246) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 990900776048754758) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3342709) (lf 8707854095871248138296) (lf 1140957193)) (node (lf 958485) (lf 113259898847256) (lf 958485) (lf 958485)) (node (lf 14430036119) (lf 122608700391432) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 891794094777597960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349909) (lf 837759151358033948) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 900822184887795756) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 909832138022010900) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 6789149493632830849036) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 963880284506996808) (lf 1564833) (lf 1564833)) (node (lf 15369576645) (lf 12483166266) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 1062954527366152242) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597722763) (lf 3260753) (lf 9002920928561263624234) (lf 9597722763)) (node (lf 1433647) (lf 7600959357463881646096) (lf 1433647) (lf 1433647)) (node (lf 1513271053890732104) (lf 981897975981359182) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 7986896979) (lf 1062972121162809418) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 3441023) (lf 9003056046445689634876) (lf 14161207443)) (node (lf 135801968418967) (lf 9298167903037351002136) (lf 135801968418967) (lf 135801968418967)) (node (lf 1646745) (lf 134153237331976) (lf 1646745) (lf 1646745)) (node (lf 16712016057) (lf 828760191729549320) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111115) (lf 105564055535660) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 14362001452) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 1004396186532397094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 6789203536828359393292) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 1597552) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 136352327729216) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 1044957721445335096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 8560136008302017871892) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p34649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115e2b4845688670f1c2194437878e10da218c3c70861124e1e484928af3158c2bc5227844a489a911c56d2445487e105921ea4330e7c90c51578ada455a8ffc39d23fd482e112920aa4030e7c900519d8f4a46728ddc3cf237546f61e791bca38b1a5c8e251a7879e469a8b3c3c322cd45961139164a3330e5c8cc51ab879e46aa8cac3cb232945761e5915ca34b15b48d24ba78aaa2e9a14dc3a3053511a62b8846884bf089412f4263844a098a130c22504c10f961e583e48a5b15b42964447879e111a220c3cf088110fe1e7843e958b089c56244638ae2118a230c57108c1119e2b88466860b0e84182430987420c22185c3a106150d561cf8354869f0e7c1a7434d873e0d32122c223048909961128264a27b021c89e42b9844e0ae215ec2270579127e1e8849e88170f3420544e78ade139a181c3a106050c1e1d083068583089c16042bb844e0aea15fc227057d099e1128266881b0f342064409879a1022202c3cd0809101e1e6840688870f3c2214445879e11121dfc39d077d14d62b685348a6315b4298452f8ada14ba299c56d0a6544de1e791368aff15ac2bf5221879a48828fbc22523ed46461139190a2db0e848b652318b961ad2917c8ab0fc7239c3f147f78fee075a916c5a10d6948ae41a8893915e224a419c8e7106548a60c68f6aa44f0a2c0438262a44b17d42f68700a44705fc8ab522180c617dc20640d181a2033401443db87860f6a90fc5630f4a15e290ec7150aaa1d5a3f9c8510fe54836105920ca43708540b352198e2e0d3a90bc3a1026e0c0a90ac8ab11cb239c4725213a42648540c881931d754856771818d1d95484e76d8ec5031e3c8a908c28904c1483e3ba877d0ea548362b187a50af2467c56a520b879e18cc2d852098082454a1a8c39f06a1481e0ec81e302cd205e4218816a407480c10681e3037548162fa85f10f1d480e1068166a4031c5c1a851ff8f560efa8fec5dd00a2180c03687cf91861a0645287ce8bc702dc14342e98bc61a04174859304721f1c45d4353873e0d4a8fdc39f0e2e0d4a8fcc175037947de319808f04c947d63c9869f0e6d47ce2dc8602a3e3199c33185b084af01cc12b51ef94fa2cb404c8b70a3db10842dc83daa3d73194639853918d547a61cf86890d1a0d528f3c03907bb16fc1ee485b914a216a8f2c5cf0e9a1ad28f1c85d0fbb210c3ee44658ad6032c23251e1873a1ec410f83bea3bf1ec42bf51dd8f561d628edc65b073602dc14243ad8f2e0e541058373075947663cc83aa87b30f0c2df83d8a3af037c54751d580e645fa8e9c815100147468d787a70f1d473e1e685710ade10328e6c29b0112035422151cb80fa09528e4cb830c7e31ba8e3c0cb01cd44262e285c122114716082849e85db0e6417651c38f9621528cec3952339470601983d8a37f0f3402e80d5081946f60428440a37705dc0b98440a37315bc09e802902e207d28dbc47d08e22a228dac845104323ec41051b383be07c407351b191521fae47a87eaa35f1c4c38885b0a35b2c2c29d8b80816318ac33540ad815a003c05851ab810a110a8d4c7150aaa1d628a7c57101aa453a8d3c0850889469638c84990a61468e2e491a18c4e193a8cfc84d115b22bc456519d84160eba8cdc04101ea00a28ccc70f02de0cea8cbc56d073e1c843c75195808a0f928c9c6af0ead464634b8105057907062878c58837f06fc0ec81c0a31f08b48c6c06b2317200c3e5c8f10f95462642983daa30f03640555185919a20128c1c0d900d546063968646a2ff00b48bec0df013945ee3db8852a2f31d4432843d587860f52464c593119223bc458517787860f728bac34503e945ce323917190ae233647088cc8f87216c3e1916f901208b28b6c6cf02860c1a435c86b11de214a8b5c18f013d45a643588ef1001459e2e1803d07b9459634a8721057d458e0ff81d70af21fd447d88a6a2c3027423a8642a2bf1b9c378878ea2bb010c1f2515b8dc645663f288af11d5455e38a8530a2a7020c05346498dda1bec3c74645879e454a0afc6490b0619120acc15902be04820acc0f503ea056409051558c2e191a8a9c633011e110a8a8c5890c014526041828904c503de090801f01ea039405340f581ee03d40fa480da29220328a7c66908c91d762b8866908d11d6e3ad87730eb944ee113913a902715c423247c78f8e204a8a6c81110cf2294433485f91de21aa3dbc7b710bd452e42f914991de22f240ac8ef1029222e430886c8f7f1efc44551478bba0fd245fc6030f771eec45f482b8f7e20aa430c7bb10c14516323914390d623bc464480f91e2203a439c7c310e545060b181208cab23bc4064141841e02940dc413d827a050401446518caa165c328513f827e04ec0144133826a04cc0144ba78e2a05dc2984ad5872a0eb2562c0f905792ae65628ad5063e0c4c55c4ad5958a2e9c1888ad4958b0c74187831b158944f6111829504bd44ee07c868d057944e60ed81e3037944de0b98177088944d60ee81e5037944c61788334a25f088c2d082b7048944b68979131225944ce7c082cd1f3d44c616a82c3214544be168912ea25b44b4897c2db05924262896d08f059a431a895d0c30ce64312894cc2508fa29f2893c47708da3142892c31b063a2542891c05b00be07d21ebc3c307ad4486018803b006e3aea88fc20b0755) (ReplayFast.packedGroup 6 0x10b2979c1810e4214c2978c0c5018e00a2478c21f11e14bbe366830a833714fc0cd52ed82561af426852eb906620ea970c839118d4b5e40587fe8fdf23543f7519b810608948cd52d583fe05b429d91b1a36215e2177c31902521afc17751c9a39231aa254c4a90a694b3629c853f161949de0a184e6a46b08140aa41038d7a1b7a07fc10301fe07d28d4c1bd23f205cc1324c8784060dbc3cc831b07552f861cf817503e92e660ba83529407019c93c463da25e49da26ac7a10c7e1c1429c87388507156c14192c685d308ec14d428398e2083c643855b25ae15c4065829f05464b7496680a50146280c5028b9917fe28045c392cb0cb6082c942927525aa2f8431c863d04a20d6c970923518ce21244228ba702ee22444108837090e0a0c1428053039a074419c82e909aa119c3bb878d235207d40d78133227e0cd455c82cb1f8113561f383f909aa317a942c2630cc24a1296bc55b1555321e2ad92d7155731b4553cc7108e2315254cca9919462aac2398c8695332a6423e847519052a66553847115314ba633480d508cd4a9609892a4a5cf184c12652e5835203d296cd2af22594b5e96b92d8a5bf0cf496f8ad4a5c7082c970c25106b61c3c0b79235067a4b7e41c8846a59731c49658c6ca5b34b6496ec20f238d4b662ad92c6a5af156c96c92d724ea4b6e04192d2a5b30a7c96352d78c6e156c96392d581260a8c6388be117322ffc9688b86a46f48dc13e52d38c52098a968c65b06b6094413e8819103a20844258285038e475293ac38324e94b3e10592348ec309441ad827d10322074410884b0ec14b362ad8c6c8ec30a143b08ad4a59711dc61452c7a58e2a4a964c17524014b1e636847d18e14b161878a6aa58721141d752c183ca489c1a9529b8e1e4a6a41ac1310d86075c41a82eca57f1efc24952b5a56a05ec15c52bd809e08e295ad191256a0aea95dc63104c94ae608781f903314ade38287388fdb1f9441a419d8fda067295ac6950a614ace09d8302a5630aa48cc52af81f20ae2956c49f098d4aae24b877d0a614aa61e883cf0a5d4a6e12891db25360cf2953c17503754a9636182eca547006409051d9a3b20652950c7730eee14cc94fc1e510254a763f9819aa53720e441152998fc61fd294bc2a7060d4a5604e92938fb22172948c7bb10a94a3e89a80e6a51b14e490f526d873e49b2945c3f908c14a263f1928790920eba942c63310254a0e1fe8462a50308748efc7a923bd4936131825f0c66493293fcad5033649f63f8884ca4bb49741ed51b9814a46e293dc17102e600a293cc12902a949de17d82bca4eb05d48fd527382e2045c0dd52718eea1df43ac526fa43a12c40dd526d8e360d44348c6910f1d49ae3dd8802a48f0dd492352698c520982933cad50e72499646e8846a4c704640898028a4c3094419e525f91722244269455b8f52156a92ec80b10b9496e0f58166a4b30eac8e68154a4af44fc18452558e4214d2929c6c30262134a928c137060d493e02080a88fdb1fb43f18150a49b060429947f78fd61fda3f9c7f311ed492e0b7870f067949263558752a48f1e6456a524582ee14ca921c5f7081549060f280e6a47f4614323523d841a046c0dc523b83021c84299523983fa47563d18ad48ab7156c8ea5237903a212a91ac7a515a946c68d8819aa467021405752118e2a14ca46cc84f11b147f63da8852a3db08742bf51df8aae15fa8ecc7eb0fc14756109857ea39b1f9442651cb836a15fa8e0c5590371464e274840aa31f197c14351898f7e21628b1c3b107214526206842ca28f075c45d511f8a7e15e2481c1050d2e0afa480c5c3231103de02080f691ff158c8b148fd883647f247dc3cf239923e6018918e91eb00cc8f648f3844648422f1c39b0bc523c62b591de91df0e548ec43dd87860f72473c3c32381238630f91ca91af09cc8ea48af878a451a452c7a72325225e1129148875f0e541d7428587360a1221cc3c708710fc61e283f087ef0f141fb42ef87320bba143c39b050d10d61e3843485070e6c1414851872a447a1d5c39507550ea61ca83a8874f0e541d34491879212421f9c3c507e50fd61e283f4891b0f24246449587921252247c3c9091d1fe642887f8909f2144427484190a221023f3c8510fcd075e45781d68fe322bc3f84877915e21da421c8af112d1f9645787e48017210c005480b9086202a3ecc8430fb11f4642187d08f8322943e048a1914a2282440c8a511011f5e45287d691ab235c46a482791ae209a40ec8d7103920be473882e9123239c448462191ea188246ec8f511e520e647a8838905b23d4416481b91ea206a45bc8fb116d1f1647d87c4911f23ec447483791f620da418c8fb1061234646888dc913f234444f489d91c2227243ec8e110f921be470886e8fab23843ea487b91e221ea458c8ef11611ed647787b4910b23bc442477192061dc2463c8fd0ee122ee4808770917323fc3b848b791f21dc2310c8c70c41164e45b8592916b22d42c948b39166164a458c8b10b251ffe45d85928ffb22e42c941d78ffa075a3fdc7fb03ad1fe63ff81d68feb1fe40eb47c58fea075a005c7c500151f063e0800a8f7b1ef400547b98f72002a3dac7b500150ce61cb833886770e5c19d433d872e0cf228ec5650a39133e2b384ce89a3159c26844d58ace1352269c56709a5)) (q (ReplayFast.packedGroup 6 0x13c21088f510a6217442a86550fa21eec11c806d23e60c4c0a386d3066a352a740d195007e0aac2ef9317073e0e841d1839d05be0b6415c82bb01d2007c33c85a70d1a099c69b8dbd1d2a38b4740822d04da0e2475a8751098d3a061e18801110a22c424986190c3e143475a93211d014656153839f07424abc67382df1aa9461613c822ca2ab143c21b4def884617740288dee9cef46143214e3380a238ca735c6431a3a233a727c5dd0ce6393a732c09f0a7a455272ec3a3073a0a9272bc0df00d5393e20b86009c9701ac3e786009c8b112c21a4e3388960fd2711c44b00ea10d2708c7d722fd2ede30c86171b662edc73b4e0b8bba1802445c88b086934f616a82df1a950aae69e8249055537f60d780ae9bef1bdc3094ddb80660f6c8e1806a9ba700cc42e88550fa21eec036831923e52a1e1cf83a107460bbe130932304bd0aae17782ab0b76171c72242ab85de34f454382aa9b9f20cc3fa4dc38b3e192a6afc5950b3e193a6adc12b0206345e8ac815099f3189c8d54ce190b60f52668c05100d930c62d386b4950f0e7c1ce8cf9150e372466882c91c9e30c47054cdb828e4c2266bc74d26192a1e66d8ce105922a1c68b930d007e4ca466b4d17807e4ca43a68cd79c46384420983db1abe335a543c03f265239ac75785dd082633fc0288a8699c333e49948de519c2376c6ad803f1a2e08b26adc39f073a48ac6d082691862371268bc41324b90aae1558cdb99f20b3416a82471b8533461668dc8973b2e7422142ab8556336c994839f074633846738cf91bbe00fc68b859f19a208b4136933299a3374c6684d17807e0e7c1d083a3048a005c6688dd3045a09b499a4cf9873e0e841d182bb0572168400c824499cf0e7c1d08e4f1b0a3722670c39f0742373c6c28e6a99b70e7c1d08eaf1b0a376a155c2ab048e0b0c6fe4ccd90b6239a5cec44907e90abe039809c8557345c66d8cf90556339c5db803f2652338466684131bed0aae01f83c3173a10bc30b82af05561ffe3ff8d1d901608b25ced3290bba3382157c783073e1e341d083a31a3a167c31a8245002e097a155c39f07420abc1558b9c9a3b0e7c1d1826d04c2333268bd329073e0e7468b8e331cca00fc21083db10ba202c11682cb059209e46ad8e111b3634726fbc26d25f937d642d83da9ba700cc20d880910b60f6268bc5dd083601440188dd31c96345c400880910061edc34087bb1bdf22bc03584750c01345e1cf839d045a0b2c1648d551c160e1c13c81af1a2d374e6af841b11cd357e018841b00a20e8c1ce885d0fa201ac06c82a4976f0e7c1d18bb38c66023c1334a8791ce0e841ce885d10aa1f443dd806d0c06051c18f86d3066a3812414c89311750bbe69e932905de16cc2e685d30ba20e8c1d08595048a0e7c2cb80170b320064160882917662a1c6e782cd1cd52ece75782cd1bb52a1e1cf83a304ce2a1c6de82cd1b412a1e2ee83c500622a1c6f28eb5094618641368e95045a1a1496b4a87859a12ec16f8d44905333fc1668cd08f131864458465f801a0f92177c2ef0f1213fc177878905de34f49948ce103e21e34233932b09fa13dc992865f19cd1e268ca84b9198a0b7c67f43938c3e10d2177cd3d26521e340f88467265a0e4c3c48d3d26520e8425184bb096613fc99584fd09ee20a432f8e5d1cae143c5718c67176e04ac17786bd150d197e69e932903e21e34233844b0cbd20a66fa8d5e8cbf0e841ce8bf518a22ecc62a8adf040a1e7418b82ef10624b0a1c9c7891a7a4ca41cf878d03e20e4c0ef81e707420e8c1ce919522ba0f94006800f0022128c259932b048a06e42cf85a10bda111416084691ba637dc6f78be717a22e3c5d48c23165a307c098816f03fa197c061933710520a1a6fbc1df03ce06e472e8e571bee3a2e2878b3c9bdf0fa420d8c4f1d16143c74d47899a7a4ca40ef81e70f1213fc8ca915d09664cac27784fb037231646108c5b04922cec6fb853b08363a6a3c4cd3d265207b41d08789073a128c25d84b909ce2fdc5da8ae1062a09241238dee9bef34746ad818f1cb937be6fe8df71a9637bc702841b0bba03b4028867b26754cf62c58490a6770fdc24893398f7e21928c5d18b04594cde2b480c303ad2906520831714854cd612f8da0a66709846d053318b8a3aba6e9cd5f0596374a997c4b30afd4cb6992932b8f06079c25184b30a6137d612382d31be94ca61d083a3264f17dc0318244a64b0e841d1843f08824c8e2cf801704894c8631391a6a2c32004404880510be1f5c466916108694c7e03a88090fae027a98ec5dd07e14c6e28f91a6a63301f430f8436a62f0e7c1d081050d2e0b0298ac5cd08564572989cc1b06322e92988c39f07464c2a915c39f074649a26cdc1af070d361634682ba9b0301cc04f4d3da45636041658d3d058636141668d9b07420e740b1930f8df20cd2986c39f073a0e22985c08304bd4c263698334a60f106c2ee805107ed4c1620985dd23e54c0e01f83d6a60317ac205522b873e0e8415d92af0d1a34f416f8d9a98631d341c44a87a456134a53fca8714fe30bc23a8a8494ff11f42388a7e950f2a1c618847318814bfe01f92fd8f860f52348c6950d214bee35586b323e14be635e812b09a54bde027803300da470c1eb52f58d7a04ac3ce820502a21f7c3f2888f11d6134c37183e70bf6) (ReplayFast.packedGroup 6 0x14e463051e3a3c604429bfc56b0ade316a9b5c56b0ade316c9b5856f0ae24df62388c4ca6f31f543e6536b8ade3172970c70f25c24ac29a4c56b0ade15b42b88c8b191a11c463b53058f460ea28f4d2650e6d347e07d849e998734c46618d151a3e0b646844d1f9a62330c68a84bd05b634ea688c3d12389330e01f93490b720f6c4298855110a1eec98286d31986342468882df1a7534460f081e90ada15c43a691e5096a169c345868d1a5606e46938d0f266e143c6918447011e47a41c74cc3a69200fc2dc83db10aa1eec982856f0da621743e8936b097a34ec42986550ae20b546888cc326ea347c9108d0b26820b8c1d88334a6eb21543dd885d0fa2214c3db8deea6cf4d9c68f536b8ade15c40a38cc319a201b468f804f26cf488468553658ada15c49b1c627087d4c162dc856f0ae24c1468f92211a16177c30193498842330a996c6bd02561e7c19083af10921f8c44888e502aa499e269841b0dc5490e390818106a549063cc870524cd237e0319242915f4a4430043e383b249021d9c3b305be0f8a2c2c059046d0f8e1d98045111a003c022858526c60f8c1d985c50cf600ac1168801110a124c28684451dc2143c9ba43e3876617142c280450056003c07980ed1dae4d8c40b800f008a161407680f31dae4d8c00383b30022205432a885f110a0b6c16a8edb1db222bc77393490b420f8c2228ee10c2e4de21f1c67b07c20f8c022802b00220034243850d091a13242058edf09663b8c979872d0572237c17182f11dca3b4c2ee8238915f03b402283b30b0a0b5476c82db1db6217c3db800f01e63b5c6648cc5000e0f841f18011090e4d943a887491dc64d9c770844525e60afc2d08691115e4cb47725367a6d64552457c4430892116476f8417115d4d961f18652a6c709d41358edb26ca3b522c2c3b3008a00ac00886150b0a4d8c07980ed1dae3b849b3880110be4de68aa937589663b8a9b3c5c50b4e4dd29b1c3b30b0a169c33d83e1008a00ac008800d26c63b842e2807526ce2004446937585b60afc76d833f1daa4db6135822ca6cf167c30a83c9110a22c43da849109920fbc9b6536385be0eca8aac07522a93bc61358efa8b0b004401580450b0a223616682df1dad16162d382bf066e18cc31382df0b8a3b9c76a8279268a205440b43b3805616147a282790b820ecc40bc80104590ece0228ee901da16147a282d91e520ecc79c8011001e205444282cb1e16205c222850d092619e49ba48178b4e18cc15f8efd066e4d122c2c3b31e72011477480ed07c6004400784870c4e11142868585102a221424993370b1e19e478582d91e524d9c9bc8efd04ae0cdc15f4585801e0ecc79c8627088a14340228ee901da0f841f1802b00220f24243880105960b641698f0b1e523c749bc936726b208b477e8f430b0616140398493111a205c00582571de20cdc15c832b0c2523862c784928767003c0228ee905963c2c16c8f2926f20b4c78e937d1e8a01d41f1802b002200341d9822d0b064d8c3e9885f086e143c470536380560114774800f05963c2c16c8f2926f201d404f818f11c312cc79f43b380ea33fc68188011012205442f87d7013e02740c2818f01b23cfc3a893631dfa187c12b88e1086a10dc19b827f0892143415c838b0306035c17983b303e94df6015937b84f217048b082790b8208b2778c5ed0bd63bc402c8f36a2df1f5c8b7516180ea185c8b05375857e0cdc19f9374a6f309e41358f451dfa18a49b253778bd610229bad3451df94dce2d38264a6e30cfc8fb536f88e6150a46fc5c50c261b4c3528d1d11bd4db62058edea6d7185430f8ed504ca0cfc1668ed6a6d3124400383f6919323249a853678c524d8c9798264a6cb0cfc13253638ea24d7a9b0c7150a594d7e3148652a6bb18a4327535b85124b4a9acc5bb04594d5e3138442a6ab18cc22240a181be02829a9c075013905960b2815d03e94d463398642a69f177c0278236a69b0cfc15f534b87060afa9a4c2bf066e0cfc9a28ed4a68f177420d805107e938ce2ee841b1c654ce62499339115d4d1630c827304ad4d0e38b8754a683177c95e51458bba106c3014d738846355633986009aa3203c3dc4d458d9e49da6a0c0750c2e451421a4d0d806e00c47634d05a31245da66bcce719ae341416482cb1aa134166a282d91b89335e6738cd71a1a0b2c6824cd79aaa339c6a08cd71ae5377e3cf83ab1b434cac36f4d73a682351416f8de49a834c446a08d730596377a6a0c5c7007e45dc42e880b1b423504136933a9b430b2c6d08dc984da1f0a6aacce71b920b2c6aa527f83fa49fa9a0c2cd059635e299fc74d26694cde0799336a677171c01f822c8f87171c01f87c322ed4cde3428492a66b173c999c6270ca54cb637f8612a657213c47653298f3e1b7c992c8ed109e0eba97ec79f075d014e03b805300153a063e3885c9a97013c6ed4d3d8caa08da673c2a71a7a171c2e28ce69a7b4b0c7408d3d1a960b7c97e8eaea647004400f80aaa62f18643214d4b84960b7c6a54e05802e02aa6b6c1850159352e1cf83a105a60aec3468e049a7b35b469e824b1a9534f61cf83a11b0a0c3469e8d78a61b004400f80aea5fb0e7c1d08d84a5870e7c1d092aea4bb16648cac5a70ca53a56027806c9d030e7c1d092af232a3a0401f83c30556177c1d0839d198a))) (q (q (ReplayFast.packedGroup 6 0x225426940799cc6216444f8853110a217c42e803500aa04ac8f18e49098612f46b8803d096a3a7c2528e8f01da0f0c65c85610926163c341867f09a6225444980531cf610c421b80c1089a01ec45d87f90aea07e42a140538ae215bc9108d95006a015409591e31c92130c25e8d71007a129474780ed078632e42b093ab1b6e014c67b814b009e1fe403c800a80af015426184b51d3e129474791e31c920f0c2b6850f091239ec9d593211b6e3ab430c85bf116101568f18e49098612f46b8803d096a3a7c2528e8f01da0f0c34c8035197215bc2b0856d0ae231dc73d93ab264202146db8ead088e0f742cf85970b4e4d24429885d0a2614443db88850922162c33f86851bba485402a8e632442473c9c68d95003213f40298cf7029a052c0a487f911da1ad415f86e124ea043c5a440558ad615bc2b083f707e2015c02a844f186a13f461b8c95192619d491ec6db11ca22e261bc2050ff23aca61ac56b0ade30d42388c36a42b478c9cb4c77a3c6392426184bd1ae200f425a8e9f094a3a3c076856b0ade15b42b8850f091e322c63b87bf10b211ac1eb51e38972130a8b9d37900d53ace22785750ee1370e02c85e507e9130e2618e491b8612cc74f84a31d1e15b42b891bd1cf6143c2b68571189e15ac631844b08d6398c2128c229b87130c7248cf709663a7c69881f303c207a425d8d710372063c07380df149d1ef63df87bc898700fc75982df09852f4e216850a8fb708143ce8579242a1b8a261c7db1ae23acc5e984c30d3e12dc74f850f22e639ea3edcd711d662f4c33d84c30b8645dc42c88d10d4a1f6c287872d274239ea5e9ceb30ade15b45e944c39d6615bc2b684c317a73a3c1e891c51bba129c1678d70969b22443fa44c39d66170c8bb8853110a19ec24980ed1ae2130c3edc4b71d3d130e7598cf70b8645dc42988850cf6124c0768d7101e203a40048035091a04ac99b8859113e21743ec8cb90ad615842b6857105aa130c39387310d3e389c3ed84fd19363204102853f02a22d343ef81af0f8a34c405c809a8fb7389c6b88035028e15ac2b7856d0ae21f6c2a18c39030a10540908e63001a101a3edc2050a7e05443ef87e3106e212419d8c87083e2f4c597837f17d5130e44f88d10b860f4c0a3856b0ade150435292f50da6142a01ac4c31cf600d430b87db1c92370c74f91e31d1e143c000923d1d6619ec2498009000610dc43583dc8003185c44487bf10de216421b800107b948f69c187db1c92370c74f91e31d1e130c73d850f006a185c9cd803d01da0f74429885d10be22143ee8437266e124c088807d1bba19e40c281911b6e389c19f838705760c941698dfea3c715bc2b683d1238a377425382cb1ae1370e8f184b527211f6e25c8eb309463a3c33d84c31cf612cc25d87db1d3e35c4438850f01da4afa3edc4a31d1e12e475984c31cf600d431b939b0f021de42b5856d096613fc74f87530a1e1cb43ed8c3f08d632723edc6170a1e10c201ac0350fb612e472447db806a12f46b8803d0fb6171c8bb47db806a129474784c31cf612d474f850f097a35c401e80ed27361404756885310ba22143ee8493022219e40c891e51c4d00d601a8e9f096e1f6c6b84b478b2a370a3edc0351d3e3ab4759856b0ada4e7c0c2855f0ea24e6201ac0351a623ab49cd87db1c92174427f915c8fb714dc9cd83d30fb63acc16a93868fb73acc2b7856d1ae2131c1e891c5059e377201ac0350fb6129474747db896a12e425e8e9f098639ec287939b012607a491e8e49007201d41e3936b0ade15b42b88d71031e03b427f8b4702222cbc3ed83e90f6a398c0248406952f037c2258a96806b3ab401a8e9f096e35c49cf856b0ada06140c6855f0ea2389a01ac03527514e1e0b18dfe806b00d401c93871ae14ea675993a909764ebc2538e8ea75f3acc72485c322ee21743e88853110a217c2618e7b00ea4e6c9b5867b0a1e10cc249933701d237740b184ff19ee4eb473183e919a14eb60f7856f0f0e15c491084050612168415e53a985be35c2261c4c31d1e4e9e2b7856d0ae2110421f801f0b4e127a261c56d0ae2130c8de8d30a3c712dc6b844c3a736478c6b89365274e389c75682790f021de408d93a909863a7c3ac873303262c429d4ce2705b63aca9d3d39b23c635c408d91e31ae24d9475682790b824eac6db861927521f4c3ec8815119e4d143238337274d4eae2b68571011e18cc22353a9806e4d947568279055e037c67b53a78e4a0e2c1d88dff05aa0b0c7598ddd274b03e49d1c68d057d4e5e9cb8e48a3c7478c9d0d3651d594e5e2078411271a398a8f1c109272e478c72484b909663acc31b80930f021de40f081e91d3e06e43a9872d1689478e01a80ed0792478c8f35397831e3a7c0c293a1031e3a7c8b99396a74315ac2b687250abd115626684cb08aa114c8a3539f896e12cc25084b51ae239247478eb3007a459c07691e2a73715ac9cd8ae5273b11c4573539b8ae22b7a060c0bd01821ed29ccc2dd1c4d4e5e2598e48a72b0ec49c9c33f07114e4616f8eb2a71f15bc2b68d10a71b15bc2b68571080a101c2cf8017088d4e2e19f8386a7130c2c19a5387897639229c2c53915d54e0e25e8d70a2e715b42b891bd087e191422093651a6218542cf8db7002e3ab48e782731cc60f142df917323cd4e062b7856d18b2) (ReplayFast.packedGroup 6 0x36c1fb40e18072455443591768183129c676400b8912015408a8035094e16240058e711d3201d430d861d19da129c06f80c081b7180c03686d50dae20a497640c1817a00e42dc917710ba1f6406e842110aa1eec65b8561013606243608ddb0daa1b5c0269146817b10842dc804b01b5002e2c785890912015408a8039006a16e42b785610ae245dc4298885025e32d47428ce90842002c99b848d0926002400380f1017a03046c7922101c1036e06d8dda81bb00e40c580dd0135038604981f303c2037c073842d14f9030621088530caa00e49a082370a2e374c0618834817b15b42b88c4e8017108465a80390b7245dc42a87bb10a619543db85890ade15842b8870b0a26002c9a38e552442363c0279341046e4bdc3018ddb0c021afc32d81290dae036c06e91468017144c3858421196a00e42dc917710aa21ec429885d078615ac2b080bd01de4dfc245800b018201cc070400b8ade15c424583ed0016395402792211b1d038632e8cb50ad6158461284fd18da1b5436b88bb118e075c31080e10ce61212077c8850b1e03bc248812b184a13fc57240bd8cba144c38580390b7245dc42c88d110ba1f6442988850f6e163c29c86a50daa1b5c45d8877017a115c39384cd0cfd02f605e86748e4f15dc0eb46db8fce1dc233fc58f0b124da21f6c48b07da1ed233ac0390a7611cc04d412f8912015408a8039006a16e48bb8853110a163c2c480750a1e12342498007025e340c42a87bb10ba1f4401c85b908421b04300851700da1e6c18f8d5a825f163c02a8489022a00e401a85b922ee214c442850f09261234074800710be01d421983f10c3e21543dd8859113e234442e87d90c2a162433a86a50e620b5433f86c119a63364667812f067e003c13246c18b721084301467f806a1de43c3856d02c613fc3808cd5084230f233ac5b922ee21743e886d90cea051c0b18cd5084201b233ac6d90da615ac2b7850b0ad615b463192f515c504be090818526de026a08ac4a7006a15ac2b78e3b1ca638fc2db867b022a1b4c36c8ded02c6142c336812f078e455443987fc8cdb15bc2b885df0bba17866c592211c6d04be65780350daa1b5c2c4840f0a1e19ec2db8075025e221c44487bb10de227430084330d3e11c42a0412f8c36158430e88bb1126143c2468493025e134c1f3842c8a2f062c06e91730135045672984a71c7e19ec01a85b7195e158408a82cd1b9a145c2c4861f1b4e178445f88da8bc31a94392873105aa383c9ca8dec8a2f143c33d85b7078e4554438887311a21efc3fe86a5091a124c2ec85db0bba1c9c394812f24bd045672984a71c7e143c01a87790f0e103c08a87010a2e38dc20d8cde8a2f129c71f80750ade15c420284070b42012466f802d0a2e37341958ac48a2f0f1c1f880f30f790456207856b0ade15b42b88c81191e142c1f4811502c638dc6f693ad058e3732265c5170a2a451a261c56f0ae2367c9108e6e895b15bc2b68d1e891315ac02a80351d4e122425d80931c8616dc8bb88550f7612b422681f303c215c4678860101ce46dc8eb44ad884233c2244c0390976390a226c56f0ae2177c2ee8d93244239821f7c74d1c410156049803503c207a425e8d6b1ac606e403a80551aee113424484ad1ab216e401c917710a621743ec809f03260fbc6a944899ad6024c0f081e90372359c287856b0ada2c345c58193259a354c3a68b8c889f12946b3444d897a35ac6b180551aee113413a8d52889b173c3a6826b26be350a1f8c50f266d0fbe3a6888510be0e3c2528d670a1e455499b861f1a8e0cfc6a1405580ea00d42da861707de359c2568d59007245dc429885d10ae217c3ec88cd086e09e402a43ef8c2e0f1c8aa885f10a6479c1f5c4b91ab1061e07c82be80ab01d47324035898600d4698805504ea09ac13c8e271b6e3ab402bc74d0b9e4d7a02ac4c3096a015c0c38055006a07840f4856d03722c320c3c4bd0985015e2619383006a34c4261818f00ad01e6346934c80af12d474f4055a3c6392401a8d310072130c25284b5097a3a3c74f8d710a1e063c73d93ab26ca36dc756827300a7360494983dc806b130c01a81470ad615bc25e8d7100a6103c28586f91bfe053467b4053a3c6392426184bd1ae200f425a8e9f07ae214c442885f094a3a3c076805300aa39ec287844b0926163c2184055a3c6392426184bd1ae200f425a8e9f07ae014c42a887b10a6221442e803500aa04ac2528e8f01da0f0c65c8561275636dc03c80570b160fbc1f584930016144c03b87f9040a0804240405780f2478c724856d26423ab42df93ab1b6e186426184a51d1e015425e8d71007a12d474f83d700a6132c42c889f10a600d409580ed07861a6465c856b0ac215c402b88b10d060fc4226854318fa07e40c380c10ff111362b0856d0ae215d445b88e30db611342388c2d09fa3202226cc9f09fa30ea1f8c56d0ae2113c2264079a3c639242b693211d5a16fc9d58db70c32130c2528e8f00aa12f46b8803d096a3a7c1eb80530996215443d8859113e214c44280ed078632e42b0857100f2015c458868307e215d47598771089b19b463f43f18ad615842b6854119321cac336877080f3132c2c585e107d6124c28887710aea19d423f405390ba214c01a80550256130c25a8e9f094a3a3c73180790a1e015c73d86c100a6)) (q (ReplayFast.packedGroup 6 0x17ec44385dd0bbe0b7c25c84c2910f12ec06e48778ade15c46599221195921ce357839090e338549108d88906b215c414c8cd0c81207e6e892211b05205e2b785711b22488472d47e78bf603ba3dec56f0ae233949108cca8e53037407c800b046a0b5430d86a5048e3632352c0410ade15c491084051b1206bc27f81208c3715bc2b88df32442361a096c12d01de130c30d86a50985186e2b785712442186a352c2cd1b05186e1668dd0846b15bc2b89366825b002c01a856f0ae204b42ef85dd26ce00d409685df01de177426180dd01f2010411a87270f0207a41a992af05e21ca211ac0350bbe177426186290c36020c132833f0e5104b601a80dd01f203bc00587810ef208d469d80410d4a367c0968121035e06c43c4c7570ca104b62b693211d0a4e3c74c83c90b76051c6818031009e01b43e48655046e4d0413f82e3158a4b6c33c812d1b811a962b693211d0a4e3c74c83c9008200d42dd80f90f0207a411782f10c36130c56292af1b820d4c33c861f035e22c40908d030f92051c0188cd0846b091c11a461b85e22b142d38896846b03740b182348b2319543e44235846a03742c880ef0c361a922c8c0dd00161642352c0f90f021de40f48041024206c40d783530eae497415f461b81ba03e400581e103d218a496d826104c61a9419f800f0c3508d606e80f900161e2c0f9829b049e4eac11a8d0b008204840d7872985b6362211ac27f01ba03bc31b800b046a164666184bb1a3508d607c938f061a1e043bc8041024206c40d787570e52164433c867b158a0b8c25d82351c7e195401f89008e531ca43c483c705b6388470e850f0976383c01f89010caa221411b800709251e2673a87311c311ca639482db1c311ca62b5856f0ada0b6c7108e1d0a1e2e346488c9d15f209f4095820502a21f9440f4727835e450236dc08304c512fe314889687d71f4443440ef897a037600580351a1203bc6bb80dd07d616ec06e84b91ab200fc1ed88550f76217440585cf01b612fc33c935d1a8647cc11686d304d247946a940dd881e03746ac867d8ba2457225fc56d2642358c1e385bb01b6214c458861f26ba350a1f5cd7d0cfa15b40058d0901de35dc9908d63078e00d42dd80db07d635642e8804307ca12fc45a886f26ba350c03e86da8e171c9432846db9ac610947228d5c897f03bc6bb86150c9d0fae33e856d2642358c1e385bb01b600fc1ed88531162185430f8d430106099416682db0e4e351a077c00b1a1215b42b8872907d635f433e870b006a16ec06d83c7116a233425f80dd1ab212cc6b5872d01dd12fe1f580350b761c2c06d8d7d0cfa0f1c45a88cd0ce6190436d872d1ab212cc6b543eb806a0fac25f44478ada15c404284468e17185c30c8d632756350a1f5c0dd07d512fe227800b1a1200d42b685710e16356425f8d6b0e56358c287867318fe30ec22584251ab91cae2b6857123791ca68de8d628e4f0cfc6a9470b8b76036c01f83db10aa1eec6aa46db99c21ff233ec56f0ada19ec33e8d671a22351a36ac61711611a9666184c11a351a162da87888cff020c0574675863618860a88517a39a0eaa266c51716a5122e94891f2891336a49108d7e813f1cb4352400b801600d4244809f099a35dc0c5848b274e3a4a0c5c56f0ae2177c2ee818a891715b42b885bb2756122c33a86210c2a10fa33ad3ab091600dc2dd88168cbb007c09046218792205445882570d0a19ec19b8de3274a3ae230ec04f11f1186e0de8120899b002c24484cd013d145e650853b1949133601a86192756122c2dd9351006e16ec28b409f80164eac2448d43275600dc2458dbb006a12dc6d8809f0b7619cc266815f0a2f233c4059184899b15ac2b6853d0a7e326204fc0370b7615b42b884cd101220143eb88cd013e01c4223861526a1145615282470535133601b85bb2309122e13c826b1b7512269b2800a88af16ec68e445381f204821fbc44b1b850fb621088e6831739a49108d9880ab10846e9400b801612dc02a412f8c520992096c61f1161045610587a5075e467c90f4055801600d46b18055096635642dc803908260f6c42987b708964d1c66440f18ade15c432f840681df19cc320405580aa002a06ec421199102f63f588a90af1015601a85710ade35749108d3f199212cc6ac8055096a35f202ac5b7009e00b421083db10ba1f4472b400b806a15bc2b0857100aa002c6b58d63195635f41e380750b6e02f46ac803922ee214c42e88550caa217c3e887d90f76036c07784370c3618740788d5d244234fc664804f084203743da91f300da08e409686d50db21b5c36d815081e335f46b58d590b6e00e48bb885310be01d4077844b086503be2b7856d0a1e359c1e891c501c30b346a340db8ade15c42ef85dd1a7e48846ae40bd806a128c6b3850f012607cc0f0856d01b6332407384230179036e04981f303c215b42b884251aba33240738a96801712ec00540bd81be2a0a005c48900aa00d42538115078616e401c800b017a39c4742867b22ee214c45880c18ade15c42ef85dd1b1e488472a40bd807200d42dc83c3094e15bc2b0857100ea038465b8e990182108447a80bd10a6217442a87b70caa217c3e887d90f7610dc21a80dd0a2a036c72d92211b22177c0279341046e4bdc30186010d7e196c09486d70995036e2ee805108a6) (q (ReplayFast.packedGroup 6 0x1a7c36f4d1d8d7e04a48a34d1b867e146a66ac04119a934363968b889a1702040d180ae99fb0d141324cf782a2072c0ca4ced836a02b2674c0f50241339690f919f10a133863e7806a99bf01446ed4cd98d3e439266ac1af0242007c0534cd3a7160c2a0cec1f90339333e07f849e999708ec1844cc38d7e1b8a65cd1c311cd32de42d8a96852f0a5c3354b6586de0d645b24cb3810602aa657cb8916c20d7c5b44cad85e632ae07e82bc8b23013c9a7859100d5328610781b6993f10741ec48af915e0f6a64ac27f046d32460458262990318ac222409f8b7a027a63fc5b51ae5028601680a08c7b017c31e419b83fe066a501c201140531de10991ca91f70e8c47d48a78bce229a395c1010e551a160ff8684987b00dc8c24c3b807245da61bc5b51c9d207e09f881e8d4b1b3c3524c3586e248e2616c03126b12e9e01f8d0c971b07f492348518f4a21425a9c56d174d01ee03d8d94969b089c1128b4987122c361c88af982ea0d5254bc5b907d92a0e021923294ff083c947494b8bce17a43c749498b9a457247ac55311e9240635f82ec91eb125c470487790ee29fa470c1770a61236e2d1859b0c25233e4678423082e3cca467d10b08323cf2464c061080d22fe0f181db0371229e31185c90b61221e02e81f490ef21dc547846f18a121de23c846b151121c6438847908ee2a42438ca8f08f631aa40fc24106111f7610780c703e91ef63ee881f0f7a105c796481f903e1f7620f87dc903f1ef479548178bbe08da3fcc7f9059a0b2c80b47f99fb20b7c85647e78fce42e416f8fdc8fcf0b34165902a8fbb108c20c91028f7b10742088f348e5707a40f387298d220afa393c571019607d236bc20302a11a9625292768d0b14ec2bc466d9292252c2d8461b83fa081c1018a3e8bc32274444458f8c66023c2aa84448b1b19842d8458b8afe07640ee85330efe204a292c08d0a4a111228dc08304c914663bb877f0ea5144e0b583630f3a07fc29d85791156229c45488e5106e1fac3729199059e0662261c211077d12260ff819888ab0c5c18a8afc889b1e7408144478d1a1ad205ac5fb01de02d425c807b05a6091c6f640f18206223c47140b58bf603bc078803d016a104c2dc83db10aa1eec03b86030da6111c11a82d926ea3362223c0b5082616e401e83db26ea33f211ac5cf23ca1d348ca412d8f3a4b52078c0b5082616e42fd84bd01ba00f407883da82230cfc041828904bd03c642a87bb1c9d01ee2fd807b01ba002c6858041097a367c16682db05aa360c6c48d8701f21c9a03dc07b1b2612d46cf80f11b320b748bc8d8881e304446c880b5025a362c209803f0b720f6c429807b1b2612d46cf867b01e2363c1e280770da9062e19f838e81e302d41e2807727564d946bf86851b3101ee05a812d1b16104c01f85b907b621743ec8853110a217c0888d9101e232b42b6857100f6363c9d5844126ca46f46bf80711b32342c139916a80f715ac2b0856d0ae2143c2478c630926313c611858f0d0613fc27e843715c6319c03d82050f3a11520a4c50f11c24552096c1111b2212e46cf867b0b6e12cc6c980b5078a01dc2b68571025a363c9d5872b1afe342c21f93650c2a366413988c8825b15b42b8844b0a1e313a088c56f0ada0f448e28d83094a0b3c6cf40f18ade15b407680eb1b2234446c140db803e004405340b58bf6052406e80b5094e205a05ac5fb0292037424484c301e2363416682db016a036c2d0872881e31224261867b079205242fd800b046a16ec03b856f0ada15c491084472642363c07888b10c2a187c6bf808304ca0b3416d80db067e0442078c5fb0f7a214c47a82d50316186c2e8812d081e03c2223c489098619ec1e485fb0292002c11a85bb00ee366422388b1117a1132223c6150c2e111c6c7448982921f9a226c7bd0b7601dc6b98d98831715bc2b885e08297109428541498f7a0b7c16c82d30596130c30d80db0d1a1be49c78817079204448f282471b320524404885b11ea12e46c541499b1a1ef401885bb26b2461413682351afe020c19f8265057e167c00c91ce822315bc2b88870818306bc92740b5859a0b5406d861b05e22b1203bc5df0bba1ef42ee85df0bae17ec45f8077098602d400580dd046a058c02082cd05b6036c07c8121035e1a9470a40b58bba177c03b84c3110e19b4210803310ee176c2c0858b0ac20b3c1ed885310ba22143ee87d101b64e3c40b80b501da1244088849302da233a05ac5df0bba01dc26182cf01b64e3c40b88870cda1084019858107b6214c442858b0216124c0a585dd0bbe221c33680770986042c05a8877029215842ed858b084200cc2c083db10a6221416780db271e205c24884d3112a1fe444888550f76176428c851b018222e49b286d7031619c430340db8ade15c440f40b5884200cc2c083db10a6163402587b5016a376a03bc5dd0bbe221c3368421006621dc2ed85810b1616342b785610ae212f406d84b5094a0f6c226881710a603b444284910926143c28980c12756236c0a5814909a622543fc804b0f6a01dc24448db8bbe17742528817096a11342c584bd01b603b4443866d084200cc2c083db10a622142498513092221743e887dd10ee176c2b08111119f01bc03681fb009a012c5a684d2917f17742ef85fb0c360b5426180ef0bba177c169861a910f) (ReplayFast.packedGroup 6 0xec76e53d98b7e44225e6cbcd16494e461368ef2979309b48314b5f96be2f245904ab195624e429ebc32115c94f565a0846d16712f365e6836716d52d7e9ea837106ba2d7a9eacb0906b62c625d0c319174145ae8b5850aa7a709e487153a1883a105c864528f86324a3a9c8d3a127214f4613c8f9aa79f3e741359072a76f1e7c9db83aea79b0d9c5e553cb8b8218729e0c013004202ba22ac45527820c84560448982da14ec24453c98b76377283bc7a3075d398e2e392fe982b11c460f4c05844609325f7c41f20ed2fa660a8bef08ee11c45f44bef97de11ac6024c15982a398c5f64b6397f62ff423b8be6963b2d8c58e835b161d4f1e3d18676a78b1e8c33b88d923a92d8e1b8835d16c537761358ddca4ef486493b9200a787076c0f580e6899f1af4267516f8bfa19da558d3a1040607f45584739a2de1ce29e0c45517894efe2e78446920324040e5833aa77b15443a953bb8d3e4edc64353b98aa249229dbd32b0dc1016602c8238a23f1e4c88f52c58aae1d5a56dc79f15b536661bd8198949b080c0fc8a4c98233f8c165908e8f171e2c0144a7b81f2485236ac6d5100129ae5358d9914f529ae18e92c494cb1afc18b8c10949711f45fe4a4194962904190831914c9292e53d8a4b062a29aa67bc1f9021e33da8ecd1d918914dfe0fe937ea317462c036537f86da3042032c3fd00c949263bf8777249139260de84b7036d27be4fc937f13dd2b6e3c98c1895b3392456c8ada9c9311dc2368aec97930d8c5e4478b8f1a1e2c07e8e48a76b048c184539b81164e6a9d9c79f07554ec629d8bf8a75f17bc20653ad8caa4d025e7c68d05792c9e0658462963f2c7c5e78363164d4b563ce879f182935ce1668fde98231e7c6b94b2996524b54608531395860c5c5694f339e664c4a6bfc79f1afd4ea618f91d8a74f31cc29f8b40a743082c0ff820515594e7e60e837b164d4e6e3168266a733043c3d091e2a72f17bc2025395818e04fc03253838b2a4e0a892c01b002e0034120913f00c927564168846928344944ea831f12814e4656881f9164918860958620975f0c745d7538d8f46311a9c3cbfd17f611c45fa53838b2e19aa9bfc46b13b54de62df8ddaa4fb07f41b6929124fa065258fc36d06b22c7a9a8c78d0efe1e2c3bb9350a6df020403f81f4a2eb1e343c592cd22ee45d29b5c10106820ae29b4c05d0811134624384d0a6cf18b41315365811607d29a8d20504894d260cf80aea66f0afc18552e1801a005c05746978d2e131a8ebc6990dc136de1908db683331c1429e816d033123fe34f879d23ad066e29d816d11fd02f629f80bd03354b363168260a57f224c42652b78d7a04ac68bcd170dc52b662388ad89a7f04a435f8d3ea53314dc263529183fa0db41d54e37863a38da933c5a10b4e19aa3f9c10f06da1fca6dbc12b0d7a080c3cf837511de3654424889111ca499a3f9c1f90756212442687e30fe236da0ccc1990fe647d2947c1290d7e4562582c36d06b22c12648c34f19220d4293bc17d04c5497e3cb810f0a7e478a92cd259061536861908c870d3e36828ecc79303fe476292cc1e306a9491e0879158a42b010409051f38c4619328f3c223044e0c128f2c62d0db547661bd91d8a3c707e42bc88ab11521f8c3f58db79b6e05428ecc53f0d3e475e8c28578a397179c30951c58c46193a8c6c031231a30b22c6c6650b19470e00a8023015d467e18d862099870dec583462184061882372c5fd0dc926261e883cd131235144bc4621821e0db43104499893214b234bc22707a21a5c2d84997926e24e42d84991932a265c2d8475f931e26442d846e5862e330a370c6e50ebe1b828cac1ff1499461645588a911ca237436f876523e945de0438262a2e71c140b6873722df1fcc0cc4f3d91ca237434f8f3ca2d345a4285516b8946139a8b4c4971a89456e2aa9244a2b3345c36f5155867e0982881c5652205451e0a1830aa2831f9c3fc841b111904c609884d0a2171d44478510387324b827ecc051260e0fae1f5806a9f0b40ac20e900e9e7b1cd43b286de9e6b0e0415f4f3386420c545e34f2d841e1c9a795c53f06ea3392775c46d16f93ace0f1830a9d5b04a44804e9f80d61f2c3dc4e8f8252043c73dc1f923b20542738d221085939a601f917699c301446708e0a9ccb03d40a24e6388da300a72bc78d0f161e14185834903e9395635f83190dc5393e94c81508a2f080c087836d0a2e054a724c10103e939160658081010a1c9c6aa84629c7f1ccc39790e09c77125c2854e3786da3392713c031185a106c028918c9c3b05548ac86de8b0b22f432a85849c1f050c1844dff883e3d0269ecd3d100137ce01880371d9d37b61c187588b0b17942c24d478202351a6eec03722de0aba6e9cee705963c226e8c16d253a4ada6e0c2cb1dd522364468ee905963c2a0abc1571dc936ee8b4843682af0b2c783415382ae07140a94db7839606626d4c2cd1f09369e56b8be7064230a26cfc50b0942139a6ccc31314c9303e593812d181d365610192589b2318fc6004d8f8c7e30aa6c6c18106a901be8e1806e9b171afc8ad8a029b13177c9a7880d901a18026c3c5030a0a0cd26c1cc0508e630526bfc2031ae70eac6b8d32b0dc5355603084df0815351e1a082be9a7f1f8c41988e51202054416786de9a631f240354d1f8f26))))) (q (q (q (ReplayFast.packedGroup 6 0x125624a8de7083e107467a4de7892a391c6bdc42319b934e60d881b51aae0b747064d1b8cf615942b3848c8bc315942b3867b0a42178424645218aca158c69c44958a4235ec71e85c91c9a165c2d98cdd0062125468c8d9d10020b6c1168e0d04da0b346d28d1b1b95367633d85650ace367224ac0310cf615942b380df04f230f44008809110a1f5c24a800901393676442848c9af71484680c4a705be355a290c41f1a0215942b1803f07ba33ac2538cc722ce216444f84a11a7233ba1eec5650ace19ec29083dc9a731cb42a04d018b9233ea290d189091903ee07d85211c0d123e03f8085102503ee07d848e997f15a42b286170861123e1258eb11a02123c728945b0ad215942b3856308fe120433980d901be3adc69c85d10cfa02b4328864f09ee1c4c63188f518b503ee07d82471b3903eea2d824b1d6221e43db84d91cda220446188830fa203ec6bd8d01005e123c728804f0bbe01ac63f80df1d6e34e42bdc4250cf913662b485672639123ea2d93030a42381c26c80fb1af6516c2478e970ad2159c42987b70caa15ec758842928a915ee68080fb1af60b2c6f39191048e0b8c9a08d9c8a4303ec1698d7a89b303ec6bd84d91d62092c1698e0689b3516c2b1856901f635ec01e84d90b660f6c42a887b090203644298655091e3a5c1698e0705b20b2c7178de70762464415282f104fe36749a78d0089b303ec6bd945b007a15a42b2856309b23a941eb885910aa227c43d8543090206140c780d9015a34e226cc0fb1af6516c2478e97197e15a42b1945f10aa21ec23f84d91d6e19cca2e44d9997e15942b085670ac6308c6128c210a4215342bd84d923e61e3aa30c0750865517e07d8d7b28b6123c74b803d197e0f6c2dc945d9d6215942b085670ac6308c6128c210a4215ec2798b90891f00f41eb9189091d516ea2d8e51083e3402a2dc40f1a02108c20c8eb11cda51662e685eb07ca003420585cd28af13b4309448f8aca159c076848ea8ab3404736805107e503eea2a85690ace171c680945701f639b402883f30f6e214c4734e83835e48ca6dfc5690ac6516207dcd011b7e367403183cd0446515c2b485650ac64c0c429885510be221443d848101be34e402080fb005201c404284331d0503ee2b2856701d203ec2478e96a8b34c0c99c8480a88315a42b194409b7f013ca2b85c728b2036406f8d3925fe515c2e380330aca158c1ed885d10b21f4444f806d028e3354717837704d20de46df8545241206c475254598b8e352ca2bc41f28ab12ec72844378c2e10daa29c02d00d501562ef804f10a6015432a92bca8a34b34a27cbb3102551362a688f0a8970e84363878ea6ab023c9aa544580c65112a24c013004202aa891d1230489511e16f82cd1fad51162fb8408a5770d1c95d46938d220aea347c6930d1e1e3aa21c5d107c95106981933908fd50fe0fc81fb148950f6242933990fa215a91ac6890d0e1e3a8c7c71706a92a7e1b98ad494df045c08f80d08d072a7c1af8a6e8187030c8c7466f8f4a082c1d7884911ca1af4371812b246a17f419086bd0f4a082c2b1839508e219bc08a83af109221143f18891116e1b5c97c92ed0d0614440768051267148d61909234a877172430954398c52146aa1bc6bd0dc550d60f58466a86721248ce5235a46a47348ce5425854a4c9606a8669284a453a226c79d063a4c9422654318f4e1d4aa17c3f925d132861078ca10ea206e2a16c021088950ae0dc94298126335a9ffd3ff0a8d145e18d8516a4c717cc3c74b919296184a08cc6590cb62e42089c11902260e8c06881f502e6498aa13c223053550968fb829aa84701742035421826e059aa0fc207276d4b9e11185a50b3a4b9aa0ec5fd0dc5506e99583a8a833505c5b3836f16f5505e1b5837917e5505638381c29ae335c41d752df83f60df404c8dd0a3d30dbc3cc91e9190d07362ae875a838f091c18541c386b609443d1865b03860a140e381cd25bd070e41188211072211419e81c323a902d605a8034a827179c6fb53a18f421e5c60e50d5a742433420890d48c7b03f431e42978c5a0a5a9ecc63727b12b6e3ce8ada949b080452652d58f364b52756c3191d5930f62e08c3ca2b71c548ad4e0f8d9e383a964c3832591132e2b284caa8233e4c7c684131f15503e3ce8578a81b45c41ea53cfa80e4f3a7b9c27904da3dcaa05cb7d170611c45c2540784ee501aa04cb0516d14f8e9f18faca80f09e41368f70a80719cc9e85127a806449c2358c52a80b080c5e15403a24e31aa0aac155239a0e9aa00c54127ff227442b53d5a7aa2cb29fec21d238d2f0e9fe90768be304a40958bc2852f17c414b53e59f2a09ac8344bcd84f24f9258ecb1d17994ff646c93c6a7074e0c8e24add95b22b72996c20326594fee2768404982b3054613439380fa0e4a9fcc27504d23d6a9fbc2691d7d4fd69119356a7e717448e253f18266486a9f7c5bb0b82171c882502fa08609b4817486b90d610d29f6c5bb0c394fae4ec93e993ea11dc4fd4ef98cc2469c5934ef7a016107c7724bef97de3bdc20e8ef897df108c5f753e7a7ce3c9420e8f1ea7cf108c20f90e8a7cb09b475f4abf862e2afa9f1c26b21153bc67788ece8163116405853e1a0f209a4875406f91ce00cc037478b844e1e2a828c051009e41429efc5c719bd4f7613c923ea7b7) (ReplayFast.packedGroup 6 0x36432791c50c2a189c27880ad086202648f78b3925162cea278c5650ac6156c8ad8c62886316dc2b485651a4210c442f8e6c887316dc6f34159876639340ac84391a3203042ff889c8873030427b864f0ad215942b186150c4e18a471c8da500fa10e4436886110f6136471a870b09e2456c32844f18ad215942b3856319160fe463e449589e210320acccb11c9a0ecc07d80c10ac2337424a8c2d059a0b5416d82df1b9637ac7068d57044e03e40ac8d190bff09ac9ae8da482b301040d78d0b2386056497880ac892b03ec2b388010f6e136471a84951c7a135c61043b3883a0304207842319ba073e1f2915d19820ecc2a740c181f603042e685d1039e17fc755842319f517fe2ff85cd09463a342f084b31d3919de2518e588bff108c2a784b30a85153e2518cea8a87178416f84bb1ad1073e06080fb0cee153c2d981cf0a8612cc339887d0bfe39cc16d82df1c3e35a40d78a8290fb15a42b18cbf08fe21ec43645ff8ce615a42b1872d08fe21ec44088cb118619042c48c7e8a9f19dc07d80c10a8619cc2a784d919c61094613454f8ad2158c2a2c86310fa11fa2a1c5d109760b7c6ba41cf8ba216642d981cf0a8a19cc2ff85650ac6150c612854f1845150e69981851d4221fc2b28563101222842a1487f806e0b6c71482df059a35d46f080f9057e0cfc9b68db88bff151433985d1039e06142b28563084a399c26c8865113e228c44d4545839e17442d985690ac6309c23f88790f6e13642a284251ccd15162b4856308fe21fc44f81850a8a17fc16d82df1a2606cc68348a385b638a416f81b31ae9226e2a18ea08a8b15942b185ff1a521cb42a241cf839e174469985650ace0f7c44d88851a36349461084971845226e33985690ac6226643c847e839f17442d985ff0ad2158c0e788790902037c67d41cf8ba20b5470082db1c5232f42cc85950ac21edc42f84d9039e399c73e82df059a35d46f0804501f2351c0ac83df1107116c9b445ff8ad2158c339827908fe21ec44088cb1186190c0af85890d3e17fa33bc0c10ba217342d980fb1d5619dc697888311323a742f08e8d095e0f7c6b7818f165922662b2856307be30942a58c2291073aac4418e9d05be0b6c6b781b31c49220e0c2803704f215a42b285630e5a35042a28e7911461f646c082db1b6a38948fb8383171119de06080430b9a174475580fb0aca158c44181850cee3a74396889b0a8a01c404288991cf2217c21b46778aca158c0da86771c4a1cbc634854f18dd226e2b485650ac61cb42a2889b10f6461c24048838182010c2e685d11d5615a42b28563015e01c40428e790c2e10e4436887b0e1735b424044959b3a2002060c70b018203ec24a888305b6383244ec5670ac62dfc5b884f11705220e3a882df1aae0b540d9889c892b1c2c06080fb092a15a42b18e4d110636ac43c848101b234e40564dab8b2e217c4428cbf1c724c6c6df4883818234640608e4d01f612542cc85690ac636ac24088830fb209e401b82df055e0b6c1668d571b4a38346e580f9269936fe68d8e3c9b57030406f8cdc9b2f06146b6c0d90159340630c923e8e1703ec0608e410e16391c2e48e4d0bc2340471e470b81821c2c07d4d6580823a0a53dc1af02c629ea44ed1631bd51c2e24a8e410a4239342b285670ac6359471e867b091a222444e870a9acb125472085211c9a15942b187ef09ae38d426c8865113e1c2e38585409ac3021402080aa998f021405545218ad2158c33981d588fe21fc44f8520818303ec06081d5198d33be6f38cee91a7214c42a87b710f613646778e9111a6399a677c5690ac619cc23f4cc7892a16cc1ea88530f6e136466348b18aca159c2b188b0998f12542b28563198e397c98182d510b237c444f85410a861c94398818522c6384a663c5b3092a331c469803f1ca234942b28563007e4c0c6df8e5110b20364743889f1ad9331e2d98495007239441ed8859113e234c2b285631d0e0b6c16a85410a86386c6fc8725030a458a469c4d70fdd22c661984f719151fbe2b38563184213dc62d43dd9a361efc42c83d483ab03042fd80fb092a17540ea8dbf01b219443a88677015a0f7233bc5650ac615542ad8c6287bb0b6c68941d58b66125401f8e5107b6214c3db885f09b20b6c0e781d522f2385a0ead1790ad215942b38e1b1c26147c6118c4f07f231620e7c5690aca5182060c0fb092a3a5c2e481cf0182075467d803f07ba33ac25582df198d075629b885510f6214c42f86550b6615a42b180331ca2075424080df01b2214c42f8cbf0b6600cc728859725fe09b416f86771a4a12ac68346778cee358498d8d648cef19dc04280831b551a6e34d88b08cef06c492741d58b2e1dbc2b4856503aa1d8c6df944101be34cc7178677086610c4469800500fa16244108db9050a225c11b8d96839f16cc4738cfb007e0f62060c859113e030467d852119dd03062d98859113e1dbc2b281cf03921d8c2b182df01823a846df94410a82150c06f8731032a1fbc33b40c190b2227c429885f197e14847038d691ce6036406f82db1a52387c04280c09d2f12542d985650ac633d474b8e9d11ce381c42c80d901be227c6978d6d9ada150a74bc5b3092a00cc72884a11d1939b642983d49ca30f6c8c48d1a9c5f3a846998e7d26363a42703c5690ac612046f3d33907a9)) (q (ReplayFast.packedGroup 6 0x20bfc17f0b85000600083dd0ace158c2b480fb18f230bc2e984ed087217ac30940018ac603ec2b4856718f213bc2b180fb0ad21514617856718f2000434c876d0392074c3b18aed0bc2320c25c86a50d9219dc5df45e18ac603ec2b4856709da31e22a2c56301f615a42a245d3897200022a7c7190e690f7607d83dd0ad2158c2a2c56709d631e2278d29d0e6d0f7600085cb0ba603ec2b48563087230ba07dc00101f61bcc2a284f10ee61db40e481d30ec6159c2b18c5b0d3213bc47a83dc8a8b03ec3d887ad0ace13a42a787ef18be17f462e44f181f613c42a285e10f6213a427d88608bc3158c2b284f10a8a159c64584ef063e2bda2a2c5650ace158c3418c8b0a8a1a0c27880fb0aca158c34486dd193a1eac60685e119311b7634486830aca158c64c863f17151a26278868911d22354341876f0aca1d8c2b1916f19311a2600086990eda1d8c36f468389e203ec3b785650392159c3d884e9181632342f084f7186617f45e145e180021a643b681c90ec619cc36e44f181f613c42b285670ac6322c3d68c8e89e313a407d80010aca158c3798c9a87bb2cfc5728c6d063e491a0acc15908cd03ee34185e10ac6159463184f107ba125c07d43dd89e217841ee81e508ba4aac38543dd887613c42f080010ac610041ee877f0d12119c1fc89f5079e00042b185b10ba6172c21c8c2487bb13c42b084970a62078c0f383dd0f1e1374233486d864e130a432c1d50b6210ec29944f189e217862f08683896a00022f0c4e90afe086447891ed00021a643b685650392074c3b185670bc22a6c6058af5116213e40338683191d17862bf821903b223c48f680010d321db40e481d30ec6159c2f087ef17ee2b8403384f918be1a0e1908e1c8bc323c400086990eda07240e987630ace29d452384f709f212945408a9d22ae4bcc19086830bc121862b2856718160c8457a468b8d121a2c470476983021c841a843318662085c1df471991ee213c56a46c9883e106471a44398d9210e472346dd875e4cac36e470b819607c40f585610f1e1c2c1fc856310e23092385c4e70a4e1182364c41d1af519de18c8e1c8bc338742118d7e88031994200846688630f3c2e784308b8705ec014458b8632362a290d42d0b610ece1fd866508cd073e23084630f0a05660f584e681f714b4297877f253d03060c092548003162c0e785690ace158c00080fb018231e464284970aa24d82060c5e109de13b406081cf0b1613ac07d80010ac638ec0ac881308c207941e6852f0b861544517415981f6162c71d8001039e158c3bf852d0aa231ba07dc58b02b215942b38563191613ac27784ed18722bdc64d8c9908f6148455082a3181900062c580fb0aca158c2f0800109da1a7c64d40018bc20ecc06081cf0b1617842b1800108c20f344fa85c2800303040e785e109d61c940ac80fb0aca15843bb877f0f1a13b424b8b910a5a39e474684b31a36391c8f980011d5517862b3856318b6162e274858b0a9615942b38c588b1713a42b2856718b2073c2f092a10b15178627485fe8b87118440984d70802079429a81d58e321c742d841cf8cee13a433b81d502b215942b181cf18c613bc27684970b85073e0ac81cf0bc2128c74645e18ad2158c0ea8159039e3a74628856518c610ec06080fb0bc2193c75541cf8cee075406087690aca158c63186c90856073c61284ef09462b94979806717ba2a3c151829f170631ac5fd81c317291b2633b856303aa056436484ef09da170e2638ae518da042418f85c28d93158c2b28c63092e19de2b1856718b605640ea88f10a9f1db40e487630ace2fdc27c84fb18be153c57045ff8ad2159c62645c38eda07240e987631a2d153e1908d708a8b13ac61c45438b8630ea290c76d03921d8c19086e3265641da28fc0cb08cd13c62b3856318b507560ea85650ace158c62d854b18b113668e586130bd6119a23fc08d08890f763c2845909cd07560ea84e907b910e620f8cf487bb0ecc07d83dd08fe0f3c25b84ef09da13ac28f8d1b0f7e21640ac80c101f6158c278843922ce35ba21cc6132396136421c451f89d613b427783b308fe147c1ee83cf02b2030474685210c26472c21cc5eb087114862b184dd09b2396420889e089e34fa44f0447f89d212cc2a883dd018211fc3258e4c89b317a436485b088ff158c8e44439a86a367a1eec1d508760ece2b4856309d231420eac5650ac613a4631415989b2075421c80fb02b20f742788e3908fe21e44428dbf09ae0eca23fc3dd0ce615a42b18d7b08fd13c61ee86731af621f226cc4b303ab13640ac80fb03aa128c2a18e8683ab056433980fb0ad2158c278842303a913c607d81590bc2153a26cc0fb02b20f747208d7b01f614840ac443981f605641ee86730ad2158c27884391c6a151426c443989e2056433980fb0ad2158c2518439113113c627880fb02b20f7420b8e351cbe178433b44f181f605641ee84f1082e17fa278c0fb02b20f7427885ff896638d2278c15901f60f7426c88650f7e12842598dbe87bb16dc20e8cee876715942b3851f18b105661d983dd02b110e63db888509b2346c72c44318c4e16c21eec0c10ace158c1ee83e509ee13ac62d43dd8ac61fbc1f084e9184905661d98159086203ec2db83dd0b6e234c1ea4431818203ec2b485670ac6227432884390902) (q (ReplayFast.packedGroup 6 0xc7c66c4053942625c45118a3503f2043c382816d0c7e1ce200ec0230b520e9415082630b3616b435a8027042236fc00e83bf0ee62e6415f912c803b36fc2cd80230b520e941508263030a28ac2d686b513a236c40298db9140a009c00e8023002a0c7c4744db99b7235c2029c5ad0b3616a41e585a31272264418f869f21a241ac87280531f2d36fe1d88dbe93a30f2c1e881b513a136fe4c28db58b3625f42d686b51b6a36e634f8a049b6b008c2d483a50542098c2cd907504da193488040538072014a6d8c59b0b52194a4bec36f11de008c2d482a104c60d5c2d6802706f60de41b2895912fa05d45cc834d1b571dcc15e8323098528ae1e583cd09fe236c5154d7b848a0932508c4ff13d227e41e683cf08d611e46bd8a1094271e543c98a348acf159c2b28a128b1717f42c54d7b964e24d205cc0b9016e35ea6d2c027003a008c00a88e892df11f44b74a1b879a0f4409581291435367e151893493131af435f89889b3b08148ac4d9b9e6a47fa6c9c47d123e0f341e78471164e277254dc3751535362e32b846093430e541cd82a1134135ee5058d21134135d62ac89709ae341ac1358f969adf07a43c74d05807e171c68283f09ad71b1c1824d6982ea0d326b0c4f90d69355e8b2852c9aa31e5c0cd4d418062170473540bd8f2e02f269ec449072534e6033892280ab015454b4d33835e029a65cccb900d934be28793188bcb0c4402cc5e500b1286e4de8d451435349615188ee939f0e641cd899c91df007400a8027004623ba4b3c9671a4a25d248dc37b06ee266a150c91b0542273a68cc5531a312a066178c0c94571ef44ed47f782520e643fb92b8943b28ac5188a1d0f2a2a0250ac3cd07a204a409589b51a8a2852695c31f25e934a6108838523fd246e14e891a9a4b28c429d8a2693a74fdc762496792ce14f429f8a1c92cf25ac29c896693a306bc263491b923634844e8847513a5348633483cd079e03542344d1b83c6076c0dd4d1982ee4aa23aec0d50eb9345e7fc8ffd0a1e3fea689d3a3120604048ab4d07a04a42cc167911a99f708345f04cf58b9e193a678c6f30f6533be86882d3201d33ae80082df2201338e16d8c0c99bb1d1c39f878e90a3214467288490a6e23948eb84c699834ce42414c318c4618943c74ad38b2e30c2561cac306222b4a353c6a70d5a16c2569c30f15a532fe3d5934295872b0c18d8ba4997b098c12f863106a11b162f986c5081932c601c83da993b50340af4c9b819603142214c998b72177c4574c8f8d9e451a245c42109162a5a646c3f90a3d322e10b9420945f43945178f96990b1c7c1aa4c8386ca0aa495892eb254931f62fb824722da09123e7c7cf0c05148e3178523088931e6047863304c530ce2d085990c2530be16682db05be3f52606cc0d05960b648514c0da0060b247f04c0b8d7a50725f1c1291b9e3ab25dfc53d1ba10cc63d783309717097c067945096cb0c5493c42c18d220b0219cc16b06712c060a186cf04760c2a0bdc17b093614ba272c4e508192bde10e808508ca1e343328e4495eb083c0dd4aed9e662c0255ac5c718752a76572939d15bd2a6e3cc816d0a7a49fa540c63f25bd29ee38b91dc94eb013c523c5b90842376a517c27320d515a61b2856890db1ebc436494782ee456c2aa81bb1ac206f2480c6990ead23de12f808726c923be4e789cd005123a64a389450051234e18e831b15d1232e0a988b184064a22451c62708892286304860d0b61227673281f4913709a47bd489980720f6c949809a910316942ce861290ff2d941b9835b17c521f6a2390a90596403a43cc5c70b764332325c5ab0b3a192a435c595081521862cf85970c2520c611294268fdf3dcc83c826b1f491dbe6a882368ec747340a84737873e0e746cd47198b8239dc61e470b862a2ad2358c5df0c01191e30c86468d1301cc3da40b5816a15ac33bc5712815178606f8ddc87df4a54473410b91ce21743ec917c816b19dc3858e43078600fc2e3868919e20fbc73a810b1a561c6400580750bc2239c05a91fc821719dc678810b016b013c05a82491b25042e3858e430d623a8c34485c719e2239c42e87d104ee3884085803f0cee01b49bc814701b233549918d6b059601e46ec46b182164b6c13f8cf10d121c2c72185c7007e0a246c9804f11ce214c42e86550fa24d3c119806d006a0c44358410b87de39d467886890e16390c2e3803f078615bc2b88db104d209ac03e861f1c4234ac35488e70896214c42e8e610fa248846c9804f1bb601b43da80d9028e042c66a8d6a87df19dc9d58db104da0fbc99a8ea28e3319dc13c826b04ea3a8c6d88e210c521d342ff46898e161a24721470b897219de75386771b6209a41358e211a560b7c16682d51ad6376453d8dfa8d5321ac9814689883e33c233bcea705be19dc34486a9006a1b7631486c98b92193a358c24b1bf51a2633b8d6b1d4609e434446a99ad617ec00586899a561a0e04180411bf919de75382db1c4117fe2e4864c87df09b413483ef1d45178607680eb1bb24e3c74445d38f320c7447788491e7a211a249c67b0925170e69e822c8ad30c4c15486bf0e0e15a44718d1e8ad320c441b89008a8b0e0490044398d621aa42d843dd8746199c3c741c983fe46c207dc5eb0809000600084e901f617fa000c0fb0ad2158c2b38c7909d6) (ReplayFast.packedGroup 6 0x253a011c19d13b5005600a801d07960f343de86ff0045066e00a83cb079a107c86440b9a7223c6a011cf0f08223c4200ac9ff002a11ec00a819b004611dc4964015833a00544a185010039005600a831b1a49008e1e683cf08da11dc5938a0a802b067400a80231a4202e4498846d124d02e6690846f08f6283a011cd21123e277423a89e6802b005448f819b07e2278a00ac015061a00741e082491ad616b405c8022839f2f3477840278efe1d5a011c027057d005618680b9054223bc18880230b52099c00a89a9039e244c4ce83d112ba029c4bc825101323afa1e8c59b0b5234a44de89790c9a26e4128863f1df50a8618a8913135a11ec4dc419d89fa007205cc31b0171066e27c801c81730f441e780c1066e0c3400e82a111de1ebc417888f033a47841df896703ee086c2b385a3033602e449a87e1125a245c454890f126223741be84d48173478405b80b908fa268a2d1c01d0f5e0efc10d81db111e051c0138023002a1b1c46d812104921c0405384b509fa484c69c89da83370c3415088ef105e00743d7888f033a0f441e780c123c2259c2b383bf043616b42cd85a90b46273c3f48129033624b450e875e833700743d783bf04360f441e780c1066e242c48d8a2703361e8451c491b9aa211f4510490b926a35443f047e98fd226d246dc6c706111fa600e89bd13663544276812b13610fc623c83f08acf00743d783bf0436242c8f08566833b0c34477801d0f5e223c0ce801d0546242c27c856792de25aa0cec3d1079e03041e682a111de0c34417801d0f5e223c46d8d450ace00540118147004e04841ab81f9021e0a8c053891b02da067450d89a5133624d41cd80b701321f143f481949237008c2d482630b3624a44c680991e9209b43268f56833b07e400e816d0a7a4ae43f487eb1152245c0ce84f91429067600e84f90339245e3cb857891b70d5c46d831103f2273c00e89bd1366267429e84ed0aca05b44d892b902561fa415187c5016e244a46dc31112b9223e1bf84c2905f007447787af0542008c2d4871707020efc0ec882d84c60d4a3f2c03319711f861e783d11252030448b47df8efa1d5a2c5c79b0b151b7e10190768d7313843684685a296451231dc55711e1007600e8a048913043c24441cf935a019c489401d803a13ac1e6801d079e0f440e7863b13dd007600e89f28c77007427484f713be236c1e0c3cb079a1ef200ec01d078213ec4fc43c1878218ec23c89228cdb0cb4694463b8782007427f83f1923e11f44f343c1803a13ec1e683cf09fe2c9c4f743ab8aba131a16ec7a923d908a63ce8684833b25ac4d0892d02da02e43e24199a45e503a00ecda502560c7c35e801d033223bc3cf82030c420674943831f0fc623940a882dd0dbd0676101879f063e0f2c1e883ab0cea2124426810911ca22b436f8699098e14dc2ae8557243e25aa0ccc01d004600540cc855d070a06740df82a30155067600e81990aba12f42d483850eb6166c3274199803a06640ce81f912c9067635e831f025600540138121033a0e9415080230b52098c39283cb07a205443ef87e10fca223c41688eb25da4be41e084c70d32356c370879b0c7626141e583cf045608a41f88fc51f92104c1ed850f28010fc6115822904d20b8420b83cb079e382c45e88c3110a216c1f883db200d18ee2ee83cb2012104c2dc803f115d0f062ab89f8833b0f2c1e8879d040a45640a886990fc6131c4558537281d06660878964803b00744cd801d147a06644aa831f143616b42cd86b507960f440ce88ef0f3e18ec101836b12ea0eac33a884d021222b426385370ab2487c518419d8b36007451e819912aa0c7c2d686b5004e008c2d483cb07a20e94150826307820c8c4de82bd0d72131c29b866d033a20ac08789750ab228c43ce940f1a7e22aa415cfbf059a3f420cec0230b520e941508263134a286c12889cb0d7625d448d810f04d6067235cc0230b520e941508263134a005401381211a32289c25b86b904a2272c35dc37f1ad11ae61e783d10d7620ac28786b89057420c166905a8d7741fc16690588d73417416690888cdb08140fc8a310ab225d21e0c01d0cda0f04518466d804616a41d282a104c6166c00e8a3d0332255418f82a31472193449a84f713d2236c2fe80672722438a0ccc01d03310f0651c847d1b3d066627d8a1080a70ec4801401d9456007447780530f3225044be859b0b5a1ad40cc8951190e212442687e3115a18ec4b883c11a3228b49468a228c77009c1e5801507a206143f9812125310f061e583d11aea131c274810914320ace09586d683331e640cc82b32836347a159c5ad0b3616a42d183cd07a21af435f866d1a8a24ea0ccc69f0f320f041e583d1190e080c6d08849108a174c3b286b90d761afc3f1882f106e18ec9ec91e90a6e131c08486d705c2072c092826d0b260cf441582b280a71e642d6859b0b52168c49c89911312368200ec97d145616b42cd86b5004e16a41e585a3002a0f4400e8121098e014c49c899112b24ea40fc810f0ebe06642a5898c80a700744be8053004616a41d282a104c6166c00a8653015e1ce61d893ce80a70f2c2d6859b0d6a0f4400a8a2b004e007409084c70a6e16a44be83cf1b6a0e3c060864d13a2014c4a8869f21ca0b4c81640538b5a166c35a873900a5274631f89fe8e73)))) (q (q (ReplayFast.packedGroup 6 0x16bc2ce85ab0b4a0cbc1968323121a264c4c58991132e25dc05b865b0aca20d205dc0bb12c50ac6012801309f6048205dc98105024f0405d8227044a48642ce85ab066226fc1ae82b081770e9415180bb044e0894140921910620084009890d122a029c17340bb817620c41cd85af044e167401085ab0b4a004c06c80b703f612bc35d83a523c21c340b580a70ec2249c197832d12ee26444cb82a91b8e2f8a3b0c2e710611c3605d86bb23c212bc06c8227044a0a0490c80250042004c053897b01323e04196812105963d3a35dc227044a0a0490c89c10d76260406c80210026029c0fd8831016e089404c94070ec11aee06c8227044a0a0490c89bf1062008400980a712fe0b9e12882e6895f0a041138225243223ba199c2c91f650b9690b893e83874b3c8da82868177260405d883104a203ce1138225050248644e040bb81762602075c831017f09fc15240bb844e089414092191062070c48489c3066626fc1ae82e5259e415c06c88451042271432d8285017e02ec23b8ef5006201ac3e487d10f6a217407580f326063f0c83784af20d90cce113822505024864151891508fa27120e1c1c327820cc611283670b3a16ac158c64f279d070e1988227044a0a0490c896911de0ccc112883112da088c818865b120a0a8c4b08ef5259e070c02788450e1a1c24158882101760a12199c225044e415c1619060856308941139057044640c412590711dea177c2dd80310ffa22cc3e0880f05624af2198c0210026029c172896305cf089c112836720ae3dc404c8919124e0aa448842e5802600840538227044a0a0490c835d1ee2258c04c8920850320c44c082e704a20b94112864b050241ca173c2e713810a064c082810c7e27ea173c2e7044e08941a6817527810b9e17289810b3a16ac112864d279d0b9614089810662089c112837306fa243c6b48960850326041988227044a275c140835b06e227246b489728503260441885af044e167411282811392094482b82a9059a26ec83a89230d690a06172830d13020cc44eb82270b3a16ac112834d02ea05a44b981fd074e21343f8828120ae0b2c326819501264f3a140c2e5061a0cc44eb8831044e08941a6817512e607f41d38845109a008c51285650d7626ec0b4834f0e060e6c140833314761e7c35f88b70cb628da140c33113ae25cc0fe883107360094111801312a60484094810f03ae0a047db42e5930220c419889d7044e089417282511392008c1a686bb02ea28940b489bb12e615940fe830f05ce21341d342e58662275c1138223044a40c482b906105ca26ec491921714760c844a94929934e248c4e342e790620e6c1138223044a0c3c847903f20c20b9c14081d6924b0aa44d742eb85d6075a491c22704460cac6b5482590de0e4a3fbc0391b011bce113822312451aee1138223044a0d3c1a6877d1d650cc6151833086cb26542b4897a866320c4113859d0b5608944938825066226dc1b286bb134e19344bb863f06d209448394365904a0cc4493895b0b3a00842d5822500261934053897706fa4f3a198c6f30b5e089c012859d004216ac1128013225a1ad43d7833109860efc09081d9069a19340538365279e304418889368de70cb4197859d0b5e1ad41138025044a004c3798ce302421aec1b246f3904a0cb4197859d0b5e1ad43fb82270b56089437986bb124a15a434f864d12f618fc88049259062089c11289c70552415c12889948de7089c0128013024230bc37947f7925e20c405b8227044a253451982010ad2271401186bb069a287c4b681690aca14f41bd87f6904b249c49989bb124a0cb44128a36924b24942d782270b3a1ad48964927844e088c191830506061dd40ed83be904b254c1008925147620c405b8927139220944cc49278f3620c432d839b044e0894011834f069a289438181690aca3472412c953124a28ec418825123b6209441982a91d592496113802504460894009832f0f5e0cc426183bf1ad6254c4b9812103b226ec087834d06220d947f14923864e35aa48dc21723fd23be477897b06ee257a477c36106c6255a1b2c8ef06ca0de44bd48ef93320d844e44831933e23bc14f891b106211cc497483190622832477c8ef133e28a414f891a923f463c1c3491b91de267c418891f123624aa48fc8ef133e20c423e84751411246e238892491b34f1c46c93049227089c1128af886bb244c4ab835d12f5244e1ad837112bd243e4bf89d706d226fa485c5af0b3a3582477c99f053e267c27b8921106227ac23789d8906303543348830906b1c3c0b782010f363472417c59d0b56193a3f4d0fb059a42723f0c7150ead1d7e26e840a8dff089c1668fd28de7089c60640238302008a331c663053516b610991c08b530ad41aa45a3802a0f8c052927a8b370e148ee456789ae237a1f8c351069a0fa631886da87a305d435d83530d2a36aa1e7c6e90de61e3a1e6c58910690f2e6228b310a7a30e21e0c383037506762ef85bb0c05066e0ff81fd03f629da011c227044a1c841aa401d803a3c7c20d90e8803b10542098f24802b007427c80150336008c00e40158336005400e84fd1b25066e00e84f9002a11dc4fc402389fa278a00ac19d004600741e583cd079e005403387bd12621bfc593819b141e0fa42768a16802b005401142a1841e39220cec01d0a02) (ReplayFast.packedGroup 6 0x9ac7b041318d8604c2198c2df1ae50bb616f8f5685cb3ec4135908c858f06ac8a942b18d0a4c1a129c1810e42490c1a88c7923220302118c2850ece49820e9c40b0f7903ae7cb82cd1efd00961638479017620c40e9823101d60ec44978993004a09441c089c48463074c1638479106209fc15280bb10620ee41d8888f125624ba0e9c2e5058e11e405d822701d60ee41d881d3111e0e14118909906620b2c477897c84630b1c11888ef05be1bfa118c59d0b56193423c82c7125e0b944188227044625cc4bb897b120e266415482530d3a1a8c7bf9035212e08c496b8c3c83a702ec1d888310cb60b94163892108f2008400980a705da00941c0833103a625cc4bd41d3925e20c4113822304a2094c1588977120e255c10482a902d63dfc81a81d3006e171411887090ffd0cc61138225213235c44bb82a912f500960108013014e11e4163892f017616742d5864d071e0cdc01290e51f2e4d148e98c3c804b004c163802512e617fc4ab8147021e048437f42ed8042004c05380bb07620b9416384790b3a16ac11287a10f2a0ac4176864d133225cc51742ed8042004c0538479017608941c0897b12e635c2158c92f1062089c1288977131e0aa4158909905d70b7c7e941d3906202dc05d835707360cec41d883f107a210441988270bc60bac0e9876d05d90bae175877085cb0b8c16382e508f220c413f80bb0b5e089c2ce85ab0446169411282a512460ec44c8892f060a0c0c128877d03c60d5449442c785ca16bc113859d0b56088c2d2830d058e35ac4c8944906c90b1e17280bb0042004c1988311063626ac4bb82c712520dfc28342c786620c444bb814708f202ec4188227044a09441b2898519aa0b1c16b8fbe86630b9423c833112fe1404418893d126d25fe41885af0b3a16ac2d28991127b094416a898486630cc42ffc2e5132a140449b4331861a0b94490883104fe02ec15283b90bfe223c19845ff8042004c283c0a706c90cc64e389c5127a141c198436585aa11e44c2826b08f2089c1618f8685cb0d9416a836505ca0c3460242e588f20d944c2830d063e0c7418982e5017620c411385ab044625fc12889870bfe0e044d392171279261e1b2830d06260c7c4bf8479130a089c161826d2175261611382250586417a4bfc227044625dc90b893686cb20c413f80bb123a0d924bacc2d0062200440488030caa1a04379c7bb26820b8c4bc46a1825619d21b2c97f08f2089c2ce85ab125e0d9434f86a105be1bfc477864f0de523be05d8021002634ca379c2cd212e3dfc6808c3c86cb11e44bf8921106209fc113909905963fcc1528227004a088c00983650242485c05d8357132625dc4ab879b055207ec4bd897511de0e044cc43658da602ec1138223070a0d944cc8c8f242e0c0c49b89870de61e4c091820122b125fe23c883104fe02ec1138021044a004c15283b112fe42646b882cb014e06bc7f9497f906202ec13f82a5076225ce23c892f0176089c010801304d60b3416f8f7f1a661bfa497c227044a4154166906a86cb02ec1c2837f06c924ae4b98992923b0ec41524479923a13e427e8478923b02ec2d782270b3a089435a892b13ea25fc4904479923a27945148479125d25fe23e89fa92571d3c2ad91df11e2076448f491d92fe24ac23b891c92ff11ec23e89e092fb089c05d8fe105860ec47f946478c8e450c98c49798c06336c036497592f6008c4c546f38b5e16742d585a50d7a1b0c4c886f312ed0d964cc836512ed25ce12889c492e3079c0ef942a910f018444347358f2a1a7c18e873524ca4c124b7c95903710f060ba83c092db05d41c18af492d74c84222862f0eb125a682b826d2141259e10887ab070a05dc5a9855524dd2596069802892c7028c052813292c3453ca22495f8ba24682303c081269118163c287770e01160630385810c091a9e2f79262802b005435348a1802a228221cc0150871148600a852090cb005443241d5802a07520bfc01502fd257600a8a6e92b700548dc4959802a49ea089c0150225255600a925692a700549f8478b802a1e2a4a8c0152249163600a858c914f0054453494f802a4bea4a6c01525e1250e00a919a928300548f8493f802a474249dc015235d24e600a913e82670054099413d802a04f2014c015005116c600a85b082bf1cb40af42e5844e088c17289aa926b1074658438ba2ae0e2a499c26d04f23d6a498d03304d63daa0aac20302a900e601c83d6925b079c6b740bd83fe02f2493c06318f924963cd8c0a92331c549de49158b96504a310c79f0c411ff614687fc92232d3405d45a982f216a2272c5f309c9243e1928c8a921b1e949d0490981064aea068c01504fe20c406849058f264612477c53d22e522ce1898d3e906b0c44747480f9df2147a310c3210c411ff631691748fe70c846bf47c1863a4dfa372c79f0dc91d8618d87f28e1b0dec92f464188363f62173c1f9223d0a0618c8a0280cb034c03240f38b7e190205dc98105ce089441880f304a2089c82b892501760a042ae85ab0b3a02ec32782810eb6088c1139271061612f468d46bb8cb623622b2c16f25350b9e1138225050248644c082e706b62702173c9cd05460b9a257c9f508e227aa1aec0cb10250b9e11382250502486417389c0866311f44e142e781760a0407582111a52251c1b088310736)) (q (ReplayFast.packedGroup 6 0x196454b842125ee214c42a81470caa1eec9a086c107620b8c98446a3801612cc05a46a18926357416f8e6e8d3b124c68182df199119662498e5305be35622f1c2791cc512b624985e31c620b642568d7c8bc70b6c2f145ff80623a522f1c2df095a354a227c44f0926382416f84ad1a9915b614e825e8ad7007c13240dd849603722b0c00d254514466818e53082a39ba227c00b016a124c25b844e895b002c25b80b48927002c25a80b4889f0b4c16a8d7c8293217c4428148864f0c445d141c18b76013c4ba40e18ada15bc0708d110382359a167c4370012124a07dc56f0ae210a407d41f394ae294429c8a5283df080c35041e9862a2ee20f0d3b1164506564698bff063e2b32081ca950a722a32077cbf90a723002005c56d0206002c0c285ff0dfe03bc34e856b18d604245c183770cb206542808c6d0f3615bc62d86bd030a07840f482a3015907a62b5856d18c607bc2b087871a2a32a41c08bdd0e1e440c3b88bb910820c9494b919883c315ac0498099151e07cc0f080e6832b15ac2b68c6302da31ac5c181f303c22fec61a81fd109a1fc40ca80930132039c54740ef820604242b580ef170631ac0f4832717f507a62b580ef001606145c186ff020604242b58ae503d20ddc2b7856b18b604ac2b68c6302da39ec04c82a3151d07a60f787790ad61e1c186831f062231b45dc86af0612092438040ef80160614384400b820604242b5856d03d203bc22791eb0236002c2f1890d059e4e04095856d0ae21a8c102853906f219d45fc400b8ca204242b58571170631445fd91c918de2b9432c8373040638ac9e281af0bf6002c69a444f820612f429b810303d212ec08b87250f021de42b685710ea61d5c9b18685035e0e0c25682bf089e0b3474c8e531a0a3a12227cd0f1bae37546e68ab50a1e4ffa193c56b15ca080c2b78c5b02561e8c1b5867481df15ac2278c6b0ae2314432c856d18c62e0c2b78c5b020604240778651239231bc65d879506f238ac0d7837f1a6a2f7400585fb0a221ffc19382d51c050c9e186832719062ee23ffc4bd1d7114462b5856d18c61c142b78c5b0ac231b435e869f247903be08181090a6e1e043bc83851a521d5c12580ee889f040c08485370f021de42b7856d0ae2113c28887a108e231346278adf0a72081462b83851a521d5c452830d0d32356c62a4511889e040c08485370f021de42b5856f0ada15c48f58c5d15ce0e1469482050eae22941868699155615d46ad444f8236040a167d38515c507a62b5856d0bfe1a7459f41038a6e07840f4856d020606e42ff869d0a6e07a40f0810303721bfc227856b0ada15c46318b3f0322063c68a851126c61d346918d3b0a1e349c9c782cf1a1d1446227853703d2078408181b90ad62cfc0c785ff18d6196437f87810ef21d4c69a86af18da1e6c2888673006914462b7856b18b614dc0f481e103721bfc3578c6d0d7a1a64654856d18c615842fd84a5247a144469346ff8ad615b433bc59b18de318c29e8b3e8b371ffc5a285391679113e29b81e903c2040c0dc85ff0ada1a740818d0901ba15ac5c1844f0b92193c314826b1a85113e13c8d76820714dc3c087790ad615b42b891bd0206166c6b186770ea61bfc2278c628dff166c3c081030ef214dc33b87530ada15c48de8d630e121bfc632844f8a1e113a384c56d10651bfe3c087790a6e1d643a98d770ae20e0c37f847116f91bfe2b68571237a358c1368d430106097c2528d670a1e313c23a829f151919de081859b0dfe35da2cdc1030a6e15ac2cd938f0cee1c248e482cb1bc51c262b5856d0a6e040c2cd867723d615b42b8883b0a721c2241dc5710d451ffe29d853f18d119de3c08779094a1d4a2cdc1030ada15c48de85370f021de42b5856f0ac219dc3ff8cb51cfe1bfc3a987590d5e0d5c2cd8c5b170631446318c6b18da09b4288879b0cb21af41658dad118e375441c833f23322f722cdc56d0b3620ce34e85fe8b371ffc2b68571237a1e0408187790a6e39fc37f87590ea60d5c35786990ad615bc2cd93870aee2a9c18e84b910a211343398c5c8fff040c33b856b0ada15c42878c6518c61c262388c4e8cef14dc3c087791d261bfc3a986ab0eb21c243ff83830ad60b2c6eb82bf003e4c8c33b826d1b5e0a7c12f47ff8ad615b41c382cb1bae0cfc6d7826d0edb46b45c147098f021de429b87590ea6166c986838127460b2c6eb46ff8ad615b42b891c923d6178c31f86a388e2315a2f1cb810a722e22081c56d0ade178c0708d110205070616f8e9881c307040708d7c83830b7c1658de8820719443c087790a6e178c3ab86a3070a0d5c2b68571237a15ac263867d085613f427f80dd15562a749c392d50406234c9d9884911ca0b7c2b7856d1d0a3a6408181c08d471a142f185370ade15b4986849f098e4c542f18537261a15b42b78685093e131c33e84ff0bfe15c42b580dd153a1a740878b3e8d3b11c45a0853b18c91a162d385990c9d178e328856d0a6e15bc0f081e90b9e1d3432781bb0b3e169c98692e1093e473c29b81e103d206ec2b68571237a178c3428d5d1c2a396c0c88e8a8d0b14dc0f081e90376112c2ffc56b0ada15c46278c510a762ce22f1c1e90a6e07840dd856b0ae2358c70c81910a0f2cfc59c8471168111e60068e04871f0c7c9dd43658a9a47b219dd3f92062) (q (ReplayFast.packedGroup 6 0x9b413b9030985f30bc211841f21992f865f08efa9863418413690c4985f3c3c20e8f18982f167c2064c0fa87a32c2606c03f1931302e13682791ef12fc62dd8bf0980f09b413b8ef4871b068c1a0838c97f312e42164bf18062338244dd3cf04ea226a138cf6f04e23e225f1c41f17952f861348f26969b107c5a64bcd99820f625e5c5c71a952f0682190d721b6222e30f807d0896222c1fb4ba3a0d209a48624b91a06609a48254b4d809e4de25a5cefb083241f25a2c4110fdd2cf613c8f5e965f09e47c84b0d9d8609e478d4af984ea3e52576c27704f23e2213dc279219d09ce25981b884df09cc13d826f20d109ce862827320c121061d08143108245b232fc405080e165432f487fa7ca09e41368f6e86d321fc5e5836918010de61b5837706f22caa568c7410c4a194a560cc23171e30945f392e317a12ad62b48ac0954f022c67e4a8784062992537c33f0576169c28d468f8d221a3a371c79b0dc529863ce8793194927e62e5873d0d410d561aa871b13f1296e2e586910d6929663fc887d111a337c3fc887d082a223252bc10f1fd929462e4943b168e1d243a086a08c0f010430348a1897a483a266c4cd0a7e14e45a5471f8e361c7c45049bd937a3c6a51ac77d146927264e486c0947b1d342e78a3b8ee2193251cd2250e021b1c122495b8146256a51bcc7906b9288e3188a22946b18d44f54a338e4236324f2c1ab13c928c62e78ad30c9928b634e80ae945705e405a80fd06a9276e00b89da9453171c43e4a2780161032512c10f1b31288e1a3826091ff2b345ff820511fd280e5ea8a03175528862ca866e943f002c2054a1d8662414a50dc20f037128663be83430615285e0fa866e942b13f427f833494272a1c0ee91770b3e19ba508c00b080d283e0238028826709fc41881a3014a04ca4f0c9e11fe128363d386589417303c60d4a09a61a4852193c32715a12816312871b0b61261e4c38c1686332e8c18c8c16940715a4621468f8d1e131a4ffc0150c090ac62db86d9056127e638f85b093e70e8c35391be93df27bc8058ee5082a40524f7c9ef0842104c76f49ef9dba106c80249eb8d9a1b2c2d849e989ba48824f3c4eb0da1279699180ab028a1a72317c62f01b9278e3d6857e93c30b2c84b46f5802a12cc28c46eb8dd61bd406e49df90fa223421087e693bb18a42d849db803e05124ebc4f70f65266e3a88390895b12b40d481a1133527462888ac4939f0d141c349cb868a022c09749c9868a02d24e3c7410e9203724e2c165066a270e37786fd01b926fe4df8f2108223c7a4dfc419083e439a47bcb9f06262fc2099c3a3026623da18cc31915a126f620f90ce93773bcc20f90629183021c06b47118ca61c442d84829905223024dcc9bb13723c924ddc9b9083243ba4dcc41708463c824ccc15b02c202d200ec01d1332439a4dbc4df085926d604183f104bd26ce04080a69363337c85f49af845e0aac28882fd0ee216c24d6c22f055602d449c866e93571e9c3aa49a989da237a4d3c1e5134b07740dd49a38efa1dcc38045f5835a069405a450989c217d418081450a121b424d0c41b19c1267e11080b4933b172c346920a9337051405a4999a1de10847904997a18e0b7c7f14995808602aa457c5b9115d264e02785df1c95264634e80aa931f07d4122498d81f200a24c5c0e501c602d2278c16d0e0a13c24c4c5bb0b823eb24c3c31317450c5e52d8a59062e29824c2c17f0a6125fe00c849e92fb03f40a2497b9e664c4c5764977980e0c545e0497591b60c242f4861292e717042e2902c92af18a48aa494b806e4d4a4a1c6171b7524fe15786890fa524f616d82df059a3fe41a08fda85db0bb47d848b58a220af23dfc7bf1f4e09ac83e47bf84da09e47ba45bd83aa14ca2c9c90324763442167c5bd0c2e0f1c287867b116a164c43787bf059d24de29f8539165d24be2b892e092572534073492983ba496a490c3a1026e02d2483cb0d069d04e61078492822704e4106811302cd23de10a80c9016923be19f890291a7171c73440d181a20a6a463c28918f1227602f805b0169221e0f291bb226e1984233410b8066042a428c05108360534017806c90830d2405a483d833e02d241dce2d059a3712419c71707021d5a3ffc08b01691f76108817506fe06da3c7cb710f0f363c61344418886110431785308f0302d44ac87788017002c44346a780161a9a1e7c00b079d1a4e00586928ef3002c6744771801630c2394c00b19f51c260058cdc8dff002c44e4649801619220b2c00b02c91b0600588f68583002c16043dd80160f72351c00b0e511a860058b908227002c089469d80164dba347c00b0d1d1a4600592348cdf002c89146598016512a2b8c00b0fb915be005894a8a23002c34844ad80164b92249c00b17c1113e005894281ff002c07f4435801649b20fac00b240903ee005893e81ef002c8af40f5801603d2070c00b01ed0376005878e816b002c0fa409d80161a3c6674009a29e4a12001c0090006027204acc79247501ee2c4843480ef0c84337403590061eec705400b801602d425b8035089e0b7c06e4035801602d425984931afa00ec07080ed006a0f9c1e484ad001602d432c85c70d3a144402883db10a61ed47318ddb01b202546768d3a806b12b4227856f0ae21a8491080fb00f600d434e80770d46) (ReplayFast.packedGroup 6 0x2cb22fcc7770bf11f7e3ba87de9c7b44a46134e39a7ea4d8a71ac2db05b23e12718d1bf053538be0fa866a8b87177c2e14e2d92761d5a715d09b059a43b2714d2af158a389634a8b989c4324e41854e1f8b8e17142dd9106880f140c2034e1da1e2427c68290e89c374afc97c4e1982ee14ba709c7170d251fa670987e89c2f453402c4e15a3222a02709c2db059242d223fc62708fd31f663e82bc9bf71a9c2d84643834e26422b5cdfb0c850b06318834b0ad60b02250cbe7063a30a21adc35b279a2c8a060c55f09420302706ca8f01322cfa01ec03d00663b6a5e2c93b0ea9261e4c3830f063a2f123ffc0870ffd38268bb89c89c0f03e435140c1946631e40604e0589ba36025cfc39f25e63472203c4f3080d2b2e00c80d718892aee55d8acb06222e7a603d191098d279605680ab002e2792398ce3f21ca1cc486f454f8f32153a391c34b0e452f866038be09c0713b434792ac9c031fbc20f81ce9bfb09dc7314dfba2e20f6a048c1eb012137e604480b49be312dc3ad4b7d97f64f5c636447397062df42398a5e86d30da46574deb822e067c00580289bd3126c47043cd87b60f344574a4983f6292251fc20903fe28fa6f3c10f25e930c65e490ce97472e8c13b8c309bc71aac35985b09bc310847314dd99e3a0b7c76c4dd785aa0b0c7854dd5a1220b348684dd1857e2a026e7c74b0ca11c8e31887229b9b4f4c7c94dcb8192336a464d4451191371e62282bc9b8b155c3ad4dbf9cc642f26ddc3b91446037250fc5eb143d36e632d81c284bb097414d49f3a44227cc3314db58ce61602464ce0f080a23242f983089b634d748e2829a9b5f4d3c65bccb7102136b63348dab81aa0a6a4d9c9b306a5360606e86a70da127ae4f5830495f300cc01e8ed884e32b9c31f8aea84df09bc1388f9495db2bb457c8d809b2336445fe42ef87720edc51182ef259a44f406e8301139136a60d78a0881c3038c0704da5a1ca0b7c1668ff1158a425a6d0c0831b3f0a349b34d998b1a0d72550c53d1541364e1b5920c9b1f04041a94d8d988a0afa6c0cf8904f243126bfc59318f2490a6bec62f088614a422e80b49aef16342304d75a0ee0ebc96a8ca2933f0be44cf4d738596426a415c82b05960b7c82f4d6f84ea3eb26b5d3d121f935a67d182792209359e6158be706ea2cb26b1c4b723d93586612811517cd3576165903a9ab736a47d8489ba80e226a6acc3470711222e7e18fb71fee222c7fc4d5385e60d0405a4d51a23a09e47d74d4d85b60b248544d459a8a3e840c88f509a8b064c0c690089a8719a49d74d3fa6aa453a5dfc793177d2d3e0f18b4e9a77453c9104d398356068c05a4d35874231149594a358f0a28d2699c5952459349e15f92670d45311607e8c449a4b3064328478184460bdc3c04d2382ee154c50d4d219fde0b2c84a464d8b9e1dc439d864c9a3b18bc21f4d01a476240a671cbcf0d1a31f608080fd18fa0aea628c62f08892bee3d3870095df34049814add8f56338a317c62b0c5d2b6668e8c5088d72b7456c8aef08d62bea0a9c10f02a5347e2c6851e8e1b31ac639870d168134768db8a9108e6314a60ad127182910e621c860481f703ec4e380ba8d8b1e141ae86c48dd718c431686ea9a3329145738d1588fa2b92684cd0918f1340e01f8d029a1f1e9c3ab4d09a5d21912681c03700763d42628ca8f18a211d46354b6f82ea2dba680d17b1b85305660a8c2499fb16342334cc396822ff46358f2b18e530662e787430ee2193a5f8cb8514be11f45c14baf975e0b641648fdc975f427c1658ffe969f076c0db44cd8ae61332284c05f0a11042e20f810a960b0dac5824b0786f22c1a57fc41b17e104ce051813294270a545094a618f362982419c7ab10650d963d4836489cb018427241f5845e07d21f7c03307dd19d61018674920b1a7c48243d186fe0f4238cc2790e311136105844c95fb0b6416d8ff2944b3ee4165903892ab30ac6148b2d15ae308c0fc8a248b7b16f41b7895495b7300429f8b2295930c1c8f38938956b2b2c0878b2092ab0dec59245bd969e0db460c453595b61d82255c535095616f247bd1e712a9115647b830f175d0c9e57e8ac9156a2bfa18cc455063107a60f4832695770c3c18d8aba83d307a45724c45820202d259bc53f18552cd66148bd1185615a45d44b15962a2cd2501ca0318892c661028acc962b2c6459b856916292dbe0458266893314dc24c859a960f2c1c6618b6e99f7080c2e9c36f0ba500764f782d9003933a605180a5005104e61c881390711338e38a80dc96231dfc3ac4417882e3cda583c36f06da2c42450c4b71141247e48f8390839333940e48b0684e7083c98a827283eb0aac0fa4ce18b3e469a66fc1a313152c263538a1e95372dec5b38b0915362dd266ec20f04e70f8c1394c3f8b3e4a1420649378b6e264a1e5c3cb126e2cdc29d8c3e99b70874073417f82fe14ba66cc26b1de902460f180911271168e05d85a303750d6e1ad83711635333e05180a5196933269f3826917dd3306643899899773e241359060996b0e8449c8029016a04041854ca98aba06fa652c3e314350556094815499170af45a44a2787c646cc8e38a26990f181c1f148ffa41a23fc6004c83a0c609ac7c54c7d873e02d2634c6af2861315e13b826d20e1313e0d78390901b177c40693409887)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c2c94dfb849610b472e87490e821a9c2068019002e1d441238e310d1e272c24f935724210f562dc83d49a9b35347154233809e08ca6e8cd5f0da230624cfc6691b5a0e0c4e389cb133d36ae6af8685238a1b444e34d8387f235da601d42515b1035e06b8d8308fa300a53cc1f703722ac24f9d2431ba122d653c88b48c8702b4020864283431dc46fd4121834204824eec3dd0b9e250421885b113ba03748a786cf13e52b3e1d88104955b36ac26346cd8c4a38143b843dd8d9a0f7230dc61b15592afe55f8ace9d2714fc54a4bdb83ea0912460c42508c517e63ba85f88e0f1c1c3828bda8207040c5474295852a230257ec2d115f939be0448cfc9bd33ffc7e18edb1e9e16ec2f048a3a2ae228a5d0c997030e44b24fcc42513f124be497847892ef2e844bb4cbfa5b2265a54fc75d1cdd034e06992828f2f15cc3cb45538aa637a212ec799153d0336066825c94270e0465f462d83ca284a0bec62d02f92636113898c93bb08944ee48ff832a23fa37ac5a10de912ae0ea84aa999f083c66749f98bd64fea2d1c20f0b4509ce25d8272935f1d144fc44f18a7a13c24d6c223135925ae11389ae8e6b02144b5436f86de1cd2748c41f26f1055618a81549d1b3a347cf42c19b3e0b02747d26910664d7a746c26b20e93a26744899697430c845d04e83804e47ca73acd3f032606447a64e31854a38c42164e69848e36b4152465d801e19724aec3351272257405a4e5782e63922726cd9f01b9045e08f81170051392e06d92149b1f0af46c782ba9b5706ec0b88177093d34fe7f190c1031e3e2256ecadd06ee0db45b54add961e0dac592435b86b6502248dc24b0859024604883068f0318a493b926885830b0406e47799a7e36b21b1c7a925890cee196891a820b04143428651004a0cec2828163123644b456287e1114e10a48d18e7486771de408286850f0212dc3288833030e44b4191830d0fd21f7c1ce87ab0ee21b240138add09ee13ac25384bb021202b4207829d0776091c6fc8dab17e20cec1b18e2b226638746068e0d18ce2c6e23e8a4e86c70d8c1b08b1a9b5732a44ed88a28ef304143c08e4b04961e040828e4b066a0e8432884b7004e13ac2b084bb1abe452427b8221094e12dc15282471b5603543bc800f025e4bcc69f4e4b89ee129c25b8685004a44b40c38ac508a64bcc00788a30fc217242148e68820b13fc0824df98c5249a48bb8dc724ed28fe1028a3e82030af415d810123f51536117824c820b041432887ab073a357c3428a81132e0c8c15e82bb003e040438b91fb258a18a413184eb0da203743348ad8820b153408247e1849a1c2611d82a48a9b357c01285d10ca239ac32786270d0a00942128e6885331ea42a687e0820b1e04540899722620cd427b899715020bd417983a10d0a194411081050c520a6438484c712061c5c1a492c101690a661d0817d1cae36320bec29922ed0416540868502fa131c481810509d639320bec99715020bd41d080ad0d0a1944384817d1b1a0a4e14982a482fb265c54082f3004a47ec15a817d008e00a40328ad8995311fc6fc88a28f03392c08d8ca91c9601043428651196649d40c380ab00fe069c0cf8479225a1e041ce832309d61bfa3c0d275030e44b40d38041264602ac03f81b1004e11e419a83a10f0203441524e4b950232a499186850ca218dc15e82bf074249d496d935d196612fc145829d0b6617442e4802b049a0c3417984930bea07dc109824f01260614392840f098e13ac688850d17e23a0c7258547113e21641ed8a4b06d63992741cbfb06d648dc6ba4ca99952046c7414e8b8b3e1b42741c6511d0608444a384f70ca208447439135004e06f423f8e5e9d0713dc1528ca90ca21a140128e8b066a091c2ae91352272009c3ef829b0616061c07c825915b23a0c08f80289d170a9465486850ca23a1c89c87df19963a26562912c9d0f15743284ca999521942738c2491ce13a1673190d095fb0b5487d49979d022bf44cb4e83848204fc032420984124652502ca0506a53a0616982d105aa400a73fc2491c1d39f62169327049939ee62282b88ed71dac46c4a7788c2118c3bb8a769cf33ff416f90fa8ccb0fec33284609cef204c2318665081502a64d380a89ceb118456c496595b225942c688129ce7351c0dc4e6f88c2118c02d93509cdb1f9c211888c81e31af409580f109a539ae3d4893b258939a66bb8ad89ccf0bd41a180dc9ccb3fd416f90ec94f30e7c15c40d781ae29e2728d00b0596429a508c72714210ed61da87b29bd7002c203441388263c1265ace51083a107c7a14a7783ba15fa4a8c951196929ce0d38dea81af29cc53b405d80ba035a730c73b0e861a824d2c467110e269272fc81315b115a65ee856918dd34ee48184c695bb0e7456e85510fbd296669d842c8ec31e8c3b04a299452296272dce81268139660f281dd036d394e04493569c3b387487a4e43974e387c7214e519e62108c8834e4da486127a539c47108fa29ca70ace15098d300e23a8c029c970454525ca4b14e122ee32d88ba899b11f42664e4788b210b23cbca610f2e1e846534e2f9c5e03724b2c0cf12c9391602d84669c7b21c471e4e43845a398c40090e9208e4eb478f4e4198ba4df462d40278eee009a633c53b15c6316497a8c6686c70d8c5ef8bdd08fa29b271fcbe706da) (ReplayFast.packedGroup 6 0x4b65838c4719824c34096832b05720a7c12984f90abe19dc73c412d8ca24c345838c471982024c18680bd066a0bcc4c5829f01ca28b402193e71b8e2ac4675878f239210b44868499030219dc09644998f6602f415f872b0b421a5405884990a69371e58393e70ca233ac670c4f70f1d33066238a80987f30fc36d4a37946e30520dbc20f036d326e212859922b93246259842c836f0f8c0db464ba09218747924495892a10221aacb470ba2192c9af83548ffb288c3fe80dc9917073c2118c0a989717bc05844179896108c20b4c4ba21e10647a147298e52445a624cc49170d09865c58260989302f45c18b8515662da403b8b7e982f2e0c23b8b8497b301840a24bd78086457468585951aaa262a4c9c6731325197e274865e969f2d3c3608b4f0925258e1798962978f323c0a18963820e02d23e7c9630f7e302c3e781ce97631fe444687e722821f3e2ee805100d616ec3e74bada0a2376a04ac095146519063df8c0b0c82073a5c9cc750c7e31c2138c0bd04e10b3e2ee82ce9667031c0658c171935164e26384d70b25282e5058c6a8e47144439180dc878b0f140288e9e92ff25fc2064b298e92194258fc62f19351d563bb877f0ea92c760f2939b289d2c562e093dd187920b673d8ac50d2a169c416492d8d4e102a0f6cc8f25de1032046c08d03da24b2560c5fd0dc128865c18b6906b63392414c5b50ce620a461b4a0580c6280e214824c936b1b6c4da85a718f92576430829f0db5254e19890bb059640b24a6c5c722112486833826d21bd1ca6136908483932e1c96a81c88cdf02ec502452b839e1fbc2e3806e8a4b1d240b14215845e0aaca1092070cdd058e11782ab0ee2058a0f6c52b0889058e3a48741138e0a44717415d839e1fbc2108c0a826b02ec49d8d0e820f022c1a493731b1902f628084ff017a288405180a50236041c9738952820f02f408d8a2101c6041c0498cd702ba34e41948729053e0cb40b2817709fe092c27d813502b72b045b84135817a046c083821503d9047696a938c817b02f41d08215026e0ca490d811d145a288205ec135017a085425e81630a0213fc510834f02b604740b1824d045e0aac516434f98663a220f6d3e71c6a0b240f6859e817b041c510809319ae140427f84ef026a085405e8929240e4b8449082a3053e0d3c4a684551b8e0fc45af8c10869f4b840498cd705460a7c4df894d1b8e0fc41ad417986d60ddc59040bd842a041c510813509de13fc27d850102ba0cb40bc809319ae1a7418681470496038c14f898b048e0d3c58380bd1cf60d246e3818124ba2a6c6458b33079719cc62b40bd82d20f2c0c08a03162a02f40ff8c4b17e62dec6248bb117262f64532867325a10f2e1e58b29096a2a021a7c09319ae0d3c0f691911b8e131c2d385251c55101673b8c14869f2f1c5af930b0126335c5408baf12ba322c3398b7917ae2eb4154896882f3024c66b869d0496038c14f898b27ce2c1c0bc8b1f08ee2c720bcc7bd0e2e05e46608bcf069e32449428404998338d49f34bc78e2e0d3c9428c14826b0a8c09a430f861e0c745e34a0ba41a282a09aca2101c604d41c3839f1981167e2cf8f07083a3c0a2cfc423083e429a09ac2a319c2288410a89292436481c09a84ff0a020e1c1cf829f129a371c48f86db0b3e2184337824c9d2b4b4c48f4e2d8d0a127a257c4af13f5338651080e319c2288404180810126041c196891f19ce0592670c4ef065a0e1c1cf84fb144213fc0b28387030202bc0068c15101e39dc670840a9c0b44142118f2e9af71e049af4c4785460e4253acef514ea41b2130c25f04c2005c60b4c4191be0a6c6d693969667311c59991d91881322e8758f2725ee412a4aec95d146107b60f381e503d9291e3f78c0b148e073a510c4ff09f63812326c77d0ee619320f6cc45179d059e86e8fef031e3e4a083c4ff1d2a08540838167026e07b40f1829f12924574510824c87174bcc1c541678976059a4b1cc0b039e106c3df494d8b4216643098d7a9243287c099c8df0499041e716811b042a3a54083822712c613fc259915d0b32038c39481330376079c6c641338346248415d41079c5a3a5408d84b9096613fc0ae84a30cfa45742cb85990b3a2a040528215034604cc08386db129a34e449083b10ef61e0c3a98c8a9d2b38b408d8cdc9c633c241668f4482ff4b840bf471da2260b34857452da5e647dc132871d0a5938b627f84fb09de38140718a831c5730549708e769c0b08546fdd1c71829379e3288d5f1c5910162cf84049b5717446d54dd18ba24d72605cc0b27c515260c7854898272dc4595ceeb17092ca684e82cb1ff929260fc8a48920b27541d3412d99ca15e45948ce5120a2cac0968c129aff09b47be4b0f9a2235fc4814acf85ea0d4251fc6770a6927762f9840c91ff04545fb8b231bce2b3229acb0711fe2cfc6368bfb0a6a2b920e4c1c916d649fc587499f84da41b248dd43f147e2cfa090c4fd09d613fc01281211462267c39d8743066a0e84355891b13ba0a924cfc39d064625763558dd0824313dc27f8acf066a3974125842d0ca204143a487410d4e0a94123802509d646fc4cf840d001a005c00c8dfb0ac204840d4895c9bf71d446fd84c6933f0a9472e899f284937ee72e824b085a1d243a086a70ea2091c2068017027e37ec3c286230616)) (q (ReplayFast.packedGroup 6 0x13ac27e85a8807344841ab840f017a29e40e882b31abe1a1404b8065007227345fe8acd0f42043c8f1825303c100e60658d5f0d0a0d5c89080bd01b20e9c67287a50a7600e44a28ae3071614cc21e88650936174402388e8807321343f888490fc611242078357021e145c8cf8cf703de049c03587c90fa21edc42e83f3007204944ab8c79118221f2092c22b1bba3f142128fc6812f02f406c8a9d270e043c3d288cb0cea072c093812524fa01ac04b87c90f9616bc23889fd0f7116be4f687b483a302f406c8b3f17f62b9463589f7172a0e9c08787a30cb621244268845119619d43f187f110420744093812519ee0a1403586890f9114d601180810a6a157465245358102008c1518247053e4a040a983870e2e02f4558835722420c34159853516462d045578b3f08e2364c59c85370a3250c464685a9968601dc59d453586ae0c3405e85350a6e15446c98bfd27322b322a8c0bd18d62fec3b08ae48a6b1c5c1f193c3017a1464a18875302720cd43c8822727160adc29a851f191a10941fd85d5098e21946884535a24202f406c8a9d270e2aac8cf8621024e19042128a46856702f406c8b0b16d2260c5598b57170a0e9c3d1865b10922134422919f0fc61fc441081d1024e049467b893f0509094e1c58533087a219424d85d1141d054e01182a3053e0204940835707c60c3405e82530c6e1d446508a7916c60e9c424884d0fc61fc45b180bd05660d5c7368c172716054c290cb4108ee2cfa0a9c0bd09122b9c0878cf702a6108c1358fcc891311dc5ca8ae50cb6054c21188d884a7008c0409281034a0d5c15183e3061a02f45588b63074e212442687e30fe2094c159cb2d06ae309456b8489021e308c1598551080f0e2c24b8c2084a739b49c58170834b083c6fd41719916305a09cd20f28624e2204ed121013a09e4816411d961e131a040c0230546020408e830d054606dc58382470ca233ac8e48139224203640b88449034a387c7328bcd0ce6500c32541a5861a0a8c14f81b7160e194467581710196472409c878f118231e444d84fd09d631220b8c0bd28162a74a01870c827311dc661411d8ca206dc5838ceb023a4f9c670411d836e2c1c9fe865119d613dc3c7865f13710206011829f048e0a8c04040fb89ea289a040c081278604e4890865101f6047427e93c3027207746fd411d8da6032c06381dd278603643d685030dde101c3fe87bd0f9e2dc2040c389278602f419a8a19122204e406580c7018a077406c865101f6011c49582b50b5231e404040fb99ba0e4204ec9891f623ebc7b689931da102061c48a1922422d240f68e6d111a1f9c13187f90b76185402889a100d619cc3e48d5b0e3a217c7114023817a020401182a3048e027408e83350f4e487407d8253034a05c40138e0284a7157457a40fb8aba1d6c3ef80271abe174407d411d8176038c05180a5041e24e44c585f5092605c43ad87df0d0a4cda04ec0e3053e0a8c040802301460294107838319be4c2c08e832b1cf6027410780bd01b228a426f8bd901fe0eaa04ec25307be0272129c7a70ab619f45eb8919101e305208ec0bd066a24e41798831138220ac12889808047020410782a3048e0a7c0718023023a0cac1298a8087974f9c6648cae84a739ec63e81750e3626d41a9414b90d60f9208ec0bb01c6028c052820f017a0cd449c898b0bea124c4ac9395023a34ec1078c8f06161b2c556411d823a326c6c6411d817a323c185877523da052a011c29f0546020418681b500460cac08e8c070046068c0718253144647944e242538712068c64289071466469c3b9877f06ba31dc096c4fd18290476071820f025a047463e8599013904b636d85970139047636980e30272048c1c481a306ae02f406c8c85120e28cc8d387730efe0d7463b888d182a2a749c3842504062ec41d3802f0ec5008e1c480e30272028c05280bd066a24e42d285ab0b3a16bc48880230a421dcc3bf835d18ee12ba04ec4fd22b902060968081013a0cac07280e30f4e4c345408c7d116a1a143aa409d810204b405e82a3048e038c072833515020bcc4c58a81250202f419a82f30d3a02bc021802b25c205a417a8c4512c6024c18683cb03020adc04e811d04a610b41fc938706d6502a129cb6306da0dac60b8b2c823b4f9c04984eb182a2cb45b1880f023a135c94c927e813b060405e850b093e103c21684c70a6e027456e81c9822a23fc5ff409d8a6e060438b8e1f02d203647328a0b03920f6c429885f080a02743a38252813b06043538c51081a34f404e4405a06229d483843cb988a060c4818551098d027649e90f2810304b4186809d05460cac3d383870e2e0a7c07180e501020d046228c7d131622d42d382270f4e02f4970868512fa1d4c37a84f309ea137c29b87bd1ac1020607183870e2e270c8f2918f010228cc37787a725c20f2c628802b0a6a13f427684048a6b0e1c38b87a70da603642768503125a2ec204ec12d017a0a8c123829f01c603941c383350e2e354c64785350ea21d2496d925914661e1404e8387098e010c1e54535817a0cd464792810a16103c64783870e2e0d5c04980d925c20f2c00780431c3e10b461f92591466483c29b8a0b111a1f9c43e86730a6a376a1e5cd0b079514d60278a1c8933020c94243cb815e020c8c7412d854604b2129c3cb19d5) (q (ReplayFast.packedGroup 6 0x42ec9ad8087068a266209bc347068a0dfc1db83b90cba382409b8a168f1b3c2c3fc8f87105a092485c8c2d1012216c713878c905b1fe43d08f868f1b42b412490b90b76249c46f840f084a1e32415c27904d642ec934905e81c3038472547f98ff2091c89647fd8d8e2bea3f6c2470fda42623fcc24721321ee43f6c2d31fc11f3e0d780e119a91ee60d780ad035e379407047b580ea01cc85888c720bd0c5e06f83168f43037c785478d996242a23b1c5bf083a19cc64e476181761e9c304860d17891d565258bfa8e5726948d5471da0ca09b486b471b804a004400c932312dd1c3699182be8e171c5c6f646f59ce606fa377ca7108f62ff2365c23f053508f611e82a48d8b0a9434ac28f04991a4e0128941054905c60de817302e1071e0e383348ceb1e143c6802718320a02325c037263e094a320cb7314ba11d45bc463d8c8209ac31e4641a1120b54833463d9f220b547d54181830228cc31e80b48c631dec3c187568c43464497992b48b5f108c6c445a990ee13ac52c457184061af419093288aa3189c67a452ba36600e2260c27728050666102819902a112261798c7c880f14d406e427b84f63e2a182d1e7060a1a342d84405a57639321e5cf4904da3d5a1d3cb450f7d0e2e1c58bfb04062b921c5c20b16310ace5b680bd0e162d72140c777162104ce980813280a7014c7f9426781ba0bd43494253806e08b2115c031231507b626f8bd883c34c9c722824483a3309c53e8475183d07265bc8a5d08fa2dda09ac2810fda3ab2096c9d304ea3362093d04b1b5e43aa07ac4df0a15038605e80e08073049419582a3004600e4093812d07c6091c14f824b0ca21a146af8ac501ea1e049008135041e4b740de93830e7e270a09ac0bd01b2158427c84ed09fa102c3de8b5f080a44cc1358516825b008c0928039024e04e40d88651004e0b743d3921d26420d74096412786560a8c05e8da927860f8c14f86510d0a1d243a88ac523da03ec10792dd0ae2039c9c18e53138e1b1412584bb085a37ea07dc65d1d2903d626085d1026900e612581250656008c0e4820f01f60a7c07a89ab0072156c3ad92c90e2606c472b826725ba074207ac1c9053e03ec093812506560a8c01180f5041e039c06292dd07c61bf437781ed113607846c3940a83db0b0465e41e19c520d3444d83cb16e103d601181c9033e028c107829f01f602ec093812506560a8c06c80e31c3e03d441689b519d20fc41e584fd009250643c78d4d1bb63c9a07dc023039206bc09381b3041e0a7c96e93c3024a1b4c06c86fd0dde47b43fe940b0fde302c0e78033091637ec3e785d701f5074644d940a839304941518023024e13f412381c91be2036458393e70f1e43ac7938bcb209507261c883870e2e12dca184139817a2822093c4bb00450496125822b004602f49e183e30546091c14f8335024e19443428125041e4b742b8855b01ce03149699275030e323c0f684bb17a5049611581270d0a194405e82a3066a008c14f824707c64f0c32e92d3024a47ec0c3830b096e1f7a092c29f017a1974969865105460cd41f18749056647142d980bd053e197496982a3123e114c022802b13360d5c3289281156218dc084830d027207440f084eb094e07241c58c67024907865968d6118522f9c56b853b0c42101c6114139817a2ac406c840f17de14845b18ddd074e212442687e30fe2122467b8ae6824f08ac01183e32786049c107857101ce031409c81718176045a09cc22b024e083c07380c507c64f0c2b880bd05460cd40118247036604e4907830b044e045a09cd3c30546091c05e8335041e039c06283891432244408b4127804612dc011822b0546091c14f80bd066a049c09c865d05c60f8c3ad87b3160e12ec9f38e431136098c9b3825f0c622b3c06e4139817a197417193c31ac637143ba8773160e0c2c229804527ce390c44d84b7017a493427b8954824f12dc05e82a322c64a0455883870e2e0d5c14f824707c64f0c084830d01b21d4c09c879108a64e2c015804502e2094c523852b024e154427584a722ae074433a81e1039115461ab82a30cea2d8a29ac63104c50f7e89c91f90d8108ae1ef80bb0046010405e8a090c0e028c05e82a30456262a28bcc1716e10fce25d842c87bf008c05e8da88047092c01142b3870e399c48f422b92720cd20a9c11516c502062e683e480731e9c3aa8e131355008e011803901020a7c12382a302a64a0411580bd036e0f8c18682b307be14dc27e84eb096607221efc40f004e2a042758b0f023a10941ef851f26ba38e49c3940b23f62c1474682df11150ace940840f061a06dc56e80bd156244840e8422b836e0c343ad87550a6e0acc115875a856704549c3835d18f2226c5b4422b8a6e154459f4153804600e4040829f048e0a8c0a98b63182a0c34115868507c60fcc08a8537004e0d7463c91fb05662a021f9c30d036e2b741f9853709664f9c6b043f3861a08ac6af83e3278602f41f98335026a174470a43f3804e1f7c342830b056628dc8fd42b3857e240c0089443098d094e05e8ab1056508ae0db83e30eb61d5429b8c1506ba31e444d91fb1441054e94080808073008c1518247053e0204940830d02a614d41f1875119421d0405e83e314f2103c1ab93c32242074401c812580ca2d0204bc64f0c4e3662032caaf1646) (ReplayFast.packedGroup 6 0x1bfc27e84f7008202ac25b8cb3035e12f43c183f30f1a0bdc1a68c028f0713f40d784bd02091cde134908a87e707340ca83f317462e22398c3610ac91bce29f8aa08c7b2f048344631827e0c0a300c4e91c791536429885d10aa19543e886f2836306c43ad449b896e15fa0f3c4b70976024c673849b03ce12f43c1877b0f11126e04984bb19ce12f43c1877b073a1d4c627849a8a531534155449b873e0e741b4883a83cf4c440f3839d035e247a240cbb71d510fce39890c721821cb486243e18b9e39821ebc46102fa118a139c289049904760f181e7139102c630e904080cb20b401388e901620f8c908806481f71eac435406584e6019412640b189d6257c4168027017a29fc1f180b1094e197445140b1853e0472032c82d005618c401382a109d609cc3ef80bd00ca47ec900935d1a221744263865d26b5019601c8097053e39f49e18065060d025e25d899680cb1a140c389968057009c14f91b3012e0a8c13984fd0e9213dc3a0882d017a13ac12681f50e6e126c25d84a707e639c496e802b0162271c17e80fa80574b74224915702124f0c05e80d9081e0d7462487850c460c1c0ca91550c020f8401583d710aa21ec24084830c7a02f40ca8c6700c9126e1398749012e13f401391b3053e1cdc3a0824d03ea4f0c151882d194a126c90885288e6f36ac73e45298a5217446e893f312d6247a294ce71098e0d746888785060d126e3a08749049a07d414f82a312be31e473e842d0162271c17e891e87c3320c62441639e3a0b3477f40978a56009e04b80270762230450a40978936009c34285d10c9e16ac04b83e11a1609cc27e84eb0d0a357c1268749045e058c15586d10602262a24dc49b004e024c01c873719ad126e275882d04e6009c24d839f049a1d0405e80e301ca1f3c25f829f098e28ac0c08e2c893709cc12684eb04e610b411782ab0446009c3428d5f287213f43a48741105a018c91089031aca4c8422c84c7138e3604294849b06020bf43938ce90436247a481d2210196453c151838701ca028c05281a31359009e47f882d0c6209cc013890309d602ec483851f06ba123c4cb804114e648ca483d22107e6265a481c8ff04e60932303c0e301ca113c6e8842d0c0e002a47fc82d11d318c401c48cb997636fa139c429105a09cc3ba87730ef61e9c3a485c926ba232c09284eb085617249ae91a30d0a357c12480e301ca0a7c47488ff0cde4864303811c91ff02ec47f80a3014a254465f48ff817a4c3424f8a09098d23a62998607132d232e09283e3278609248fd8309197d09ce2e4882d09ee1a1436485ab1bce025c139861123661dc415186b7119509ce47485c90d9216ac4168de711fe06bc139897091ff0e7c1ce838691d320b42e486110d921dc435b86850b56025c6f384f70546232e1ab85fb017a2a749c387f3155523061d08038911702f454e887da70e0c84555482d8ea221dc416822f055600e2416c82d0ea2092c43bc4b7132d20b6648882d140521ae10d83be905b00e421284b7285246ca415c82b04f209dc7b0482ba09609d47b542af806e09ac1574817a19e19cc866418b8316265a3fcd3c920c51fb610193288f734e8c4cb47b59d0228c480040cd8b62250406647a193b61ffa3c6c69d01060bcc714471197e62fac5df8b208c4b1894388460181f2089c05e892b0352114a2c4c01f001e09640684355924e237a18bc5cb1bed08ae2ef85bb0062013c30188c3054a1a048c14137a5a649a431480bf05860b2c11582a5039204dc029425584aa3a347cf8d7b068e17446a64255845e17ec05f81c905860b2c11591b3007235c2115c0bd0c52272c915917701ce083c10d80fb00723fca0e4c2a50762093205fc255207a0c5c85c83551e16108c02780bf1f0e037ca298347231a1f24854826b04ea09e432a905f214642ec9a791790ba209fc070ce8f054902fe18b90b91e1602fc7f08255207a177c21187b9214616ec0e486011b12231413f880b01c230b413b90ba83930c5c85c8f0b017e3f8412a903d00621ee48518041009e0d542dd86732176038413f85c304d232cc82f40e1862e42e4785822b028e02fc7f0825508461ee485183551bca0a9496d824d20be0cbc134810501c207240d888f084570c5c85c8255207a177c7858423009e0d542dd85ff04561f243e88655118a4af49a78c7f0c0609fc85d831325b60a9484c905f076209a485140bf84aa40f478583172172108c2dd82d32132042454083b106aa162405f8d888b133c2c12a903d062e42e4018804f0b760b4c84c810915020ec41aa8673054a42ec13f881710221954433868110b622f454b8def215215ec85643558b120d54854458981b2095481e8317217210745e58f0a86ab12ec7f08de505a6008c84c434781be2f8a18bc255207a3c2c02783171bca0d1c85485c7083e376c3f280df028e3e1c3e7824b22590d1e25d83179fc2092c1aa425584aa092485c4255868e0a2482f827f0b763c2c1239099053a0a7c11d87f91f0e1ed413582531002200c40a87bb04aa162421186030da60c5a01ac5bb185a106c01a4347868e1fb21aac2d321310d1e3fc8f870f6a00dc12490b90b761e3413c827504d620ac85d90a320be0d149ad87a1068e19740c292c901361f6442e8c3b06aa42a21a3cde50ff23e1c3c6882b04ea428c135905f04f2)))) (q (q (ReplayFast.packedGroup 6 0x22c2b2862904c6005c91586c91abe0914092824c8b0f39d469f8f91031a3fb2270c7170e92263c126408b8ace0b742b286dd0ace18a4131808b017a160c3fe84e10fbe1b3c015850a89c3159496d856724d220cc314826309c202f432e85830b0e4e2c4cb4587a7860c1a2c1c565245600e22b3c5650ace0e8401c87510aca21da2b3c62904c6007c3a887810d0a0af2270c629041e194427092db16de49a46508383096e47e2270c6510aba138406480bd0ca248ac2ad820f0aca18a42b38741154e02d40a1802b0a160a3450644e18ca2032405e922b041e18a47438567154e0e0c05a812f0f42138414689c68acf032405e86512456156c10785650c5208948d4943901060294364871712da124c09e8d0f0c0e142a2b2c5cf26b911ce88591e087d30e7423982a316e2194434283e90646040471e821f053a37e229ccc2b0a72308a26cc4b311e10406239810106ee0d84596927517a111ce151865116e229f41ab838117a20a745c78c2708fa1594612944d18450fa68f08e3c820304041518651184e02b453e855b08fa3092080c6850ca20a8c71e855b23de3dc48f0829d171e0c8c080825124322f4218cc97b08ee0c621e3cee5083a3b72156c6731a8108de136906a80d70b7c88340538b4216548ef86b4800f001c816823700a609e47ac4053800e40b4029902b1dd208dc13682771fa2400c3e78273078d014e003902d00d6403c1f4847307b2214c3db8053203a136421482ad202d13666bc806b201e0fa4003902d046e178c7ac826d1fa2020c6cf827720062424324824b10c23fcc3b7851a88e701ac01f900e846f01ac80783e91cc5014e035900f07d2014c815824b1cc63fcc003902d04da08da029c0531dd10fbe02780330b7e2a5c21085df10a632646ed87e5091619543388201251e4d021e3d30b0ede3fca029c007205a01ac80780530842398c13688c71fa1034621085b907dd001e035900f0b8e3ba40688ff3000e265c16180bf066e3d6406f83471bba3ef47e8828912ad0cde328868526464d2c05640079dd203447f9806b201e0fa42e380d9066e4c0c5e5806f1bb6214c7de831f000e014444290170ace092446f90232056132499e848a866f03440358643049a10b4502829f054602f47f98651132e06543a48a3881a33ba412587cf205501ae068842b00d50ab61fb860080d70f1c03580d10b9a0f940068ee9083221c460a9017019617ac20584ed09b1095e8d2886480d7034477485cd07ca00340358051202e17aca2b840a80d7034477489491eb2037c2e683e50022448403587c90f9620544018c3d205a11cc2c185870c8e192c7e8868904ae0ab419b80bf0d0a0afa325c0d10b9a4d72323c26b26ba3f42239cc3d205a094c1358dd11fa10f1e06885cd07ca003c00689491eb23ba42398647205a25cc61e88010f6e12cc27484f9204e4c043098861078e405c2eb901d00a22e72323c0d10b9a13e46af861288e703442e683e5001a11cc80b85eb232511ce20c8ee888af143c32340d181a23ba21e3c075187a250c30b82790c9614f458a413788ae21d2068c473205a03444af901c81a340ac09b8c2d10121f5c06883c71eb104de815805308e640b40688f591af209ac13a8fd1200618a41449155026d01ee03a802d01be01ec6984473a05616d40688f59005a108c06f86731342405c212847284ab108c12a40d1a0561e2406886730ba240b2068c0430ce603448164789a0561e243e7824d0b76010c3c6840f084a405c57f8e0b01b222f405587b7010a4d1c225901c8f9f091c029478d8cfa40b48ae8597112e09b47e84789a0561e242118b788f131e2421290168f1300d481543ef9bb600141f7476f85860cfc05f45ff808632ca2d5c2790f8511ce339827916f10fa620f8ee8878f252c06f8ee884ab16ec33991510e3108de4cb82c31fa24dc405f40e984fe03640e440d18cfa257c32886850c9e009c27b85ab013b4c8c4b240538062108c7de85df009e17ec0298f5901be4f248c6806b1fa2027413a87c90c52400c32a823704fe455412a405388463ef42ef85bb009e35e4068902d0ce631fc2d788bd1186231413f86550d02202c11c85ff185a0b8c0a3831104da09dc7f98fd100a60cd48f283e9138503467de8789201e010c01885df009e17ec2e8895f26ba40747e883c700fa11cc134878d04fe1dbc07491c501a111ce33e84230062013c8c6935901b2200442f84f707261124239478d849a35e4801802303911e2601884230bbe16ec0278cb7068e08e411b8f5905c609fc73180551932122c65c8ff30ce61b4c0a38335205a014c96d82691fa11e0e66688108dff0b0c05f46438c0210ac207900f0852405c3218853081e4c0a321c7b707ee370c80e844919f23d641a38ee88c0309247de459f95262914538932d1515130e65a82cd0b3d07860fa81e0891f0c6c56b43f5a2323ebc0c7902a87e70aac11783a1073a2854126407b90be1edc028844b00f60fd21a6c8df1b5a508c62042f7815a0bdc247855b0ca10bde17b8601097a06bc17b804103ce190c0f58cb308f212dc0d3811b033e1bfc1a6848f09f215fc1f987770a29123e17b8e3c869b21b4478850a85ef046c27584f705ee11e40d381e7033e190c0f586ff008202ac0d7832309861ddc2478ad885ef11e40d381e70236067c32181eb09d6) (ReplayFast.packedGroup 6 0xacc7ff808b1fea3b6c02780311ff200dc20784271fee0fdc43487c70fa20274036403785663ffc0458ff51292000e7a78edb007a400461e88090fae00f480088d71f8609e48bf80050b8200dc8b08ff901be000c0508805119a201c4688681100222140458ff505663ffc2e688f900d210640fc8ff70bd6482c33c84b30972128c7fe80071ff6027c0af84910f360b5495b42b39db600f480082b31e9e095612a926b18790ace1598ff901163fd402a83118086331a159c03d200219cc76d808b1fea015430b8d410e3209b47a785ff1f85022e0458eda833b19cc606408b81163ffc210803d20020acc1368fc30bc63d3c0418d9f00aa06747db8289112e097c29a81df048e0a944cb83cf10ea2b4a0ceca9710aa1eec42984210b7e0f0c60685df07de067431c869a8567022c6f08ffe829f09b498b408b807a400420f803307b221743e888530caa398c2f1826d1e9e3f0c04584291fee334404ec24b04923f8c2f28fb68117092c4cb85cb0dee092430988611f6e175c36d804f1929015601e90010b82015476d8031081e03640458ff5260621543dd887b013a3ffc339858118fe3a4403783cd090a1e4c18f869f0bb601346ce409d81b2015476d840f011602747fa408b80aa10ac76d80d9007a40047ff867315fe10947fb4055811601540a7803d200209e44a48f4e829f3b6c01e90011ffe016621180588117015401e90011db6022c3398fff0b9a09247db80d9007a40040a78ff708324f2a0a7c24b0bd6184c37b899681172de420c84231fee3ffc12582a3049217ac2e68fe3056635544ba4055807a40047fa85bf00aa022c76d80d90492352c7db409d97960c42045c055007a40047ff80598ce6309a02acff5083e3b6a01ecedb00b23d3c01e80551fc619f4021895f0ba202ec34293f30ca213dc27e809d0cfa13dc4af835d01f6222a02ac0591e9e00f405d85d10cfa01546af86510c4a229425c88ff020901563ff8e87015900f602a8fff1fea00f41f98247080e3eda01ec1df1fea00cc02a8fff084216e402c8f4f1a9e02ec7f183db10a6093442f84bf007a3a041618fc31bb601bc2e78fd5009a012c028831f029e1a347fb84b5091617dc7fe85db0bb210c42d8864d1ff2188c6c7931912d61e44265405980aa024c6f48dd100aa3ffc2dd809301763fd421080df068e376c7db8de900920a249ad862924d2007c123808a80ab016402a8ff4862309247db40559db6107c12480551f6d016625c824b132d01560ef85c71db6013c31b93030fca214c32a824b1fc6265c18886f700b21ed47fb842907c100f61e98edb007a3edc02a8fe307e6101a01ecedb007a037c7a7408b9fc6265c16185cf01163f5201ed30301b221543dd885310be171c01e84bf09c622bc70585d71fee12fc7e1852908920e4c2408ff88a53018c20484eb2441138e7e180d909023fe423a83928903331c99080110d0a15444f944079db62a5c42e803d10aa1eec3e888530caa10842dc804f0bbe4d0417183e912f10fce7fa840f0242036476d83f327be3fda1f9c121081e3fd41f9824b1ffd0fce1f9855100710fce0ef86850ca2357c2dc8edb11ce214c42f80171f863fe498c83930a1a112401c874b1a4a345c271897e8073077c01c43a3874609d413c910087473ec413b8f9e8743077c2c1439f874a2c1a155c53d0e0a211c46e91f48457229c30241e7873622ea0bec1df02fa101a0efc1df118614a20efc1df0972079a0efc39f0746077c11582ab07e63ad413c826d1a6e4c2c6de42ab99fe0fcc75a88c31d5e30b440187bb0556177c63f422b8ef6077c461822b19e600c41f98ea9090222c41d0822c9163230c1cf83a304f209b4696930b1b650e8640288cd0ef6230c48691811d3508ae115890b120d08ae211822a873b22c436b422b87420e7411586d3066a02f472e422b873a0aac1d1822a920f0b7c66243f387e6510c0f3477b918616ec99841df8ef6079c02183f303be37ec71e48c3920e230a486c4b303cd242e25d81e6920f079c1f989488c3725dc55f8af087e7079c21583f289c31384526861a8ef7079c3bd81df265d240e23b8aba91d316e449a48c5809e036474841e783ce230e8d98e5c83cf024c0f38cd691831e8c94848a38db24512416c27704d23f3a0c9c82d27c106360c690011eae064c8124875896a1f2a436d229209521ae2d384448e5f1cbc7914191884232620c6c86b032206347d4486b9f3a063c87c4865a1ee44643979116878f3bdc21183c6907b107c473483b9cb22d3a416c277133d20561bd8b88833f028c0cf893913151ffe3e7865080f7014403d47598b6224ec3b88758819b4b0c4e840218042033208ec1e502391f3e3a5882c8cbf109432f41f183e22c7a227c1e7089d1f2e1c08a7a8f930f4c681478d83fe292214ac05b05291e2600b8cb28f03156c48540a78082029c105c1a703ce20f2104c20b0ae62ac405e82088edf1e146be43cd8b6a0f32344d19d1ae902468f380908ad716fc2b54671873a36ea325c20f12b5191e70b8dc28c87398c7c5460786c2492a300c21d0a96278a2c1c7ff04c510fe2228e6f087d159e2748d1089c307e40fd81fd148504967cd8f611f3236bc7624017853e005c328408ba25e16c412182bc802f18a42b3808b024a160c36492690aca1c5c687862904c6005c91584e0824b)) (q (ReplayFast.packedGroup 6 0x2b6218ec68d1b0a0e043a2873d044e1acc357858d11621fd415dc4dd0cf1036e3a7873d18d1035e1db838680430aec1c0868d04ce036c15e8709067e0a946d687450e7a0f743a782270d321acc3578de3129e008433188b10d7e493c0ee89290d6e15fc27083c315320c7406b43c395324ca406b42bb8d1a099c06d82be84cf1a341e18383057e4c8c1e1838304ce47dc34682bf003e0aec9d2874f1a260e1437a81dd190222c417e829385360a92133c3c30d1a0e0c15f82bb003e1d1439e83850cda0bd4133840505261acc3f2466d8d1a0f0c1c182bb057e04ec1c2866d07860e0c34682bf003e0aec09d872b0bfe097c11386b31469097e145825e8e570f0c1c193a50d1a1d3c37a81dd057e0aec09d83850ab619b43c28e5e8cdb22c43eb830887871acc1e145f98d1227541b582e0878715742fc83c28c0f30e43038bd48bf349c42ad868d044e19b493a87cb0e1632cc0088041054a346c144825b0b620af4665824b0bf238f41fd8ad88e1b0f1c16c93e68cdb1a3438645f38e761d0c14180dd0b9e4712258c0bd0cda0a92141c2830e9a1d2c1e1c4bd037d0a0e25e83c305460f0c25893210f0a0d7405e86b70d5e1a642ad8283153a4e1c18e87ec8787357c2e7874d0e96346c4d386870e861abc2ad83c3054a36c411d86d109d638f21e1c55b04220efc1e18995024238f2258c6870f0a1d3405d874b22b62d4c21886270be612c439581be8c73038c31c48b98a3e1fd20f3c28d2599000600081e6916f000472747fb80021fea0ebc00103ad1f1600087c49167000445b48b18e8a1cf406e48af931a2b22106c20d240e06e22a6c04f0bbe1532453c8610d9106c60d781b0914b357c2e4943b0c4a101a44ed0e1059a424a442d0df0ce64372077c0ef17f5194e21386529077172c1cc85b0906b084c0dc4807819618e496e47018b9e1e143bb85c900721c0405e82a3019617448b484630f7a4c8496e8da718463094596853b1ac1201632885c315f5200e249864c8fff398c78741bb82ea0dfc0dd47f5a5d20a92278c44b07d506ce0d991e083f707ec278449d80164dda014c029093a26123f4c67307990fae9a3805107d51f9601282a5128214523ebc29105491f1e0fa8bdb0b62250431a47b595720baa3d2c27907951e8681482791ea91e4e33382a485d70bac003877b859602fa175c2cd05d51b2e6b882df1f8209ac7a646678cce1b2a3b8c37703bf043c001419f83be067a3acc1df0eb11dbe0ef8f2c8e63077c3d043e183be0f82393c1df1bd50bbe0ef82ee8303077c0c0440583be10121efc1df07bd1c8e0ef883a8047077c011426783be099a38cc1df12591bc60ef89628dd7077c6a946e783be2f1a083c1df020d1b360ef87228d83077c73d46bf83be399a0d0c1df03411a9e0ef86cc8d47077c4f242c183be0b02350c1df19511a760ef8a108d37077c70345f583be17d2348c1df13211a3e0ef876e8cf3077c6c0464d83be3632325c1df143d19260ef8c508c77077c622463983be192a317c1df0c9918260ef86ea8bff077c69c45e583be18ba2edc1df1a39175e0ef8a3c8b87077c692458b83be271a2c1c1df139115e60ef8b088adf077c66f456983be26ba2b1c1df0d1d15160ef8a5a8a6b077c51644ad83be12b2294c1df133114460ef8a5089c7077c4e244cb83be285a248c1df1139122e0ef892e890b077c4c5400b83be002a240c1df0d4d0f3e0ef83ce884f077c3b8440783be19220b2c1df02c90fce0ef86c087df077c35143d783be1a821e1c1df0d390e660ef869086c3077c39342b383be15ba154c1df0a2103fe0ef80fe81ef077c07b40dd83be037205ac1df01690a6616182d31fb907f6169900a83f30b5400341d383be349c00f8aca826b080c5b240cd85460332094c20503f22cfa066c32f065a0c8c18680cd14d22ef45dd8abd04021e6c23e8bb90ab62c5c08784f709d22ea45da85fd256d033619680cd02032914573863b1a29033619780cd0c764b1a066c10102520e64191832d065e074c3d580cd152204d463585630f3a22cc45585790a6e07f45a08385053a08444a392730cea2e5c63288b5016e4b243fa816f17bd07f604c8377045220d4632816902d618842a28bde826b03345488323065a0cbc0e9855b03fa0ddc08782b309ee155c61384bd106604d41548bde819b040406641fd820203345a04101840a08040fc8a8f0ab6293a066c6bf025207f4191832d065e074c3cd855b015a13dc0668a4f08f62cb2066c1df0aae0ec433a829d049613dc2ad832d06460c343d58377021e456400186990cba12ec25380cd0eb60a643f487df25a631446a68e1d0202108409642b38762000a0fece3d0f361afc191832d065e074c18687ab04960ec41dd829d03fa02b426082b3167e38341bb810f1f3a3d3c09084c502090ace000879b0d7e04a41cc847d14c6293c459865b021e22e40cc91590e0614dc48041fd928e157433a9273116a4b240fe847d14c62a34536865b06c2440a0feca8f172a318c3988bdc83a72e145ad8ab3170e297c2c58b7109ee2fc20afcc6d0ad22ee2050c5bb0b85027e0fd81fd159a02f4538409d88f611b4544406d82561e948cf4069a5e647da00ac1df0b921bc437386090ee2005451d4055881e074a01bd2e918f20f5a001c2b31ffe09240458ff50006010c02a8cc71f6e) (q (ReplayFast.packedGroup 6 0x3de7f88fe5007e0b1c1368fc10106367c484841f0b96092407b8fb51796036426b88b10e8a15a42f48687241613dc56c80ad229e1c2c5c544d7921203dc918854518660ee44eb43d59fca00fc2df81b5107a217440582c7022209b43a78fc10722020c48483b91b3e03dc2a241119fca4cec13681111f810b1e99d880910b6107c1ec41bb842206ea0f3cdc91fc904464cb82eb00230cfc28d808314de169c12f82bf1a8e1934008813b090a0b1a018c54d000e17144cb82eb084600c406f8f4d02223fc433982ad1f820cfc537930b05c60a244068fb48223037c7a6811109ae3f02088c0df1e9a04bc0888fe6825f38cc225882510c504468bc842f0af6164a018c54d084600c421780070b8a265c17584f11fce04447f8812f0892453c4ab8fc100fa187c2f086a91e9a15ec7f24111884600c44cb82eb000e19cc12a82ad126e3d347e081111f6904be2a6803109e23f9c21180070b8a265c17583d51e9a37747e0833f025e079c00f83ef057e1d2492e43d5932e0bac1ea84d7867e50e21eac99722f23fb42a68fc10af63f941ea8bcb10a63ed442f92211a5e135c7f544f1884613c2156c61f04da0ab22a6c1f91bb1148621483168997010c04280630bee088c54180ab0c7225640728b33053e26b2129c0df0b82094c47c8809000a3842240c5870809114e22984fd084f120421384cb08a60c3412485210d8e207c49188db08824f0a290c30d1a52156c28944cb88a61abc3d3830d0ffa268c126829f041e132c0d183e2884f114c18684268a2707a44818ac2884f1abc3d385130c1a1bb43b084270c9d144e3578afb0aba1f7a240c55b1c790a0e93882830fbd114e1868d29032909061208630888315bc09d8ce882e3083c93980bb19d205c40df423182d60944118409f8e4a1944559863f080a0df404f8a45015a02641c88f9c813f2acc2028acd08822e3442688ad013e487c572409f956618fc202809f159a0df4220924115c61c94328854b072243e2220c63f171a212c46a853f0a7a2b94571860115d213dc56b85fd278e196c14f8ab6880b120459d840508822c8c2898b3f168211f403b8453149d144e2208b230a2613ec5574513880a120459d932d0a2511061518a4f08822d0423d851389ee2cb2220cb3f08822d02240c4eb165a13a42904453817a2aba220c2a3163510165a184050ae6148427e8b2c880b2d0c27c8b3e87bb1ddc3c284270d910f5e8dd844087873b3c13b8ec486db00c49ed41f383e61bcc551853b15510c9616f901a83ab075408188e1063b293c7498a8e85c32c1c5cc836883f30b4c0fc42b5860202d2150c1e707de007c12f863a844f043c1b6800281b71bc4671407985461abc05e833505e6036c03c82f5226212e412580d90042170c9f78227032633245f08ddb009e0a4e6218b90844f02f4357833501b6039407182f30d1a1934249928115620c34153869916162da41b6829281b702f4357833505ea092c346822701b61d2c3a185cf0e7606848f686a517f2142a06dc6af053e0c34010868d054e089c34c80db18f21acc6cc9281281602f41c583e3056a0a8428342b5817a4e1c54e810f0bf1036e010889b01b64e8c0dbc71707c60d4a06dc6af017a0cd41868021054e1a6407c82b5036e4a04558835b052501e607280e3020e1212010c68d0e9e1d143a6873d044e036c01080bd23da01e435980d70d9e22c42c68c1481af31a428540798042036c3468d470e9e1d143a6873d06ae089c06b848501ca0bec07e82f3027e0bfc6cd807919d2093405e91ed1562103c06c868d054e089c34c85cb056612e437b84290b6217940ca82930c7a02e45e48b4d205d035e3a2874f004247b405e868d1a8e1d3406b84bd0dee092c50d84a50546455c9c581950649035e01087450e9e1a346a3873d05c24e9450d8bf9090213ac06b8a2685c312943a7874d0e7a31a43468d470e9e455c01080bd0e8a47b41c18381097a0cfc06d874d17f20654170832505ea1afc22c8b9e85c31a6415383570706008405e87450e9e47b41c08ab10e9a1a345fc8425032a0a4c39e8481067e103c06c82270d6613ac6cc840d00924fbc3f78ddb039d00863a6826701b60b849d283870042243c3a7874d04ce0e1c478831d258e0c7c68c431d853a1d1439e868d044e1ab432c858d076e074a010c74f0e9a099c17083870d1a0afc00f8d13274a12e401080db0e4a0c742b6838711e20ec4192c87f16162acc3b68a56863b23c400f8501042e0c9431d825f10fe2c2c5b08b8717062e043b6851321be1d8c86542e185c21d3425c8021097a011a170c38101b61d1439e82e1063a14041e185cb09fe0f5a1e1c30d0fc10c76170838101b61d1439e868d032a1ab4349865885c31d3425c802104ce036c34c833f05c213ec194887f17e10b861c0833f06ae0a9c392845309c20a4c43f87ef05e2092c3e485c7181605740e783db0a9a1fa4498429396162acc5b4810f120a0b8206dc74d05260c746c28381067e0e0c3a786210e8a1d3405e91ed261e0f0c43f8b0b01b61db45c18b691c6e2e1a06dc74d01b50f0e6c28381017a1d3c3a6873d18d22ae218ec68d1956351c3a6848500410a4e6c28381044e0a4c4a782a485270c741e18d85067e1a3415e80191a8e007c8c8874f08821cf43a282270d661f1c1c0829287871d3c3a281dd0afe) (ReplayFast.packedGroup 6 0x40448098fc70e5a115a0c8c26d08323f1a0a7d281182901d62348c14807b3fc416f90e4806b4c5425c84bb0cfa053c01e84bb03d6076c8ae85990cfa12e401a800705a643941658489017d00d625d84b9002607ac0ed915d0b3219f416f833103f218ec15e82f3006900f633e84bb0972010c03a803d029315bc0d5869080eb010c03a80ac80d3308c596853d1855004e21284b900d212ec00980430cfa45742ca8d5503ce00f203ac0e50a6900f61a3800705b24402009c4b3084a01d42e883e5001a004c01e8ad116521c6426e8685034100f625d84b9025e12e425d8075029206fc01e82df079a3e7a0a4ce79025f0b6416d800680eb12ec2518069097201d488a82df204101d621284bb00d212e403a819111be0bb4097814f0846037c17f8a7c80eb12ec03484b905da12e4212806909460d3425d84c9224213bc274812f05520c9403a850f066e001c1ea80ed031e38640a48c2315c61f4c033809a866f143c03a867b091a2224437843308923052192c32522250aa625c8069069a109425d84a3032204bc27482a9223a0f5465283368553171416f90290846037c60a85e114fa3f3c14f82a926a90f567d88007079b063c202434d80d212e488d84bb05be40921a3c2db04ab0b7c0014069884a01a412a8e3c866f108c06f8a7c84ab10940348255032212cc25d84a309720cdc27680bd182a18dc1f191c725ba086c5b180390a2e10141b8833d068e31ac29f853b18e6455c63243478c6e19cc1fa82d51b990cf69068c6b16fa221219bc425032212e446f82ff80720932034c2550cbe4ff421284e90966197c26c84a300d20a92157c2c7184d0aa69798bb3163a14ba034c8df229e0d34034877884ab12cc25c863704aa1d6c1578191084a0aa44328673184e108c3978f3e858f13a426c84fb09f231745fe8ae7265a31c212ac42522ba16540218254855f10948ae85950086095425c8191055e12cc31b875b05521cb439990fe855310948ae8595008612cc25c82a9185611ec23b8a9518de02f427484d909f22bac6308c01265a31d2157c42522ba165402184b30c6e12e433982a90ce610943968733184e108c212915d0b2a010c25c82551e510aa6639875b04ab35540f3cd0b090a122c8c98e3c83231094a2c414fa23a0b7c814412f9dce0b7c7a2411185aa1bfa085c6511b9e1d4408240f79f9609b481240e981d211b45818c1d194e4cb464b40e995e63024644932d18f5038638f8406811f05ac0eb883f067900c64998930805b00c47f2808f005a4c547a6408f805a3d340188fe5011e257c7f480430f123f0476c867d1fde04bc2128fe6811f00c40f38fe4805b3b640188fe5011e3fbc2e680e11fe200b47f485c104f2094c2f0840f08323f047f385eb24160c5c30989f90df6116415482ea805b03847f8802d26f50386070808f1fde037c0188fe50b9a09247da804f28a61f343ea82af022103860188fe5011e3fbc2e6840f08323f9c25985eb287614844fc80070b8a17847e080172346453c070408f8b7600c47f282551fe217442f08110806300c414f810b1fe23b6420f80f71fde023c7a681912606214c32a814f1f8209a47f180e900620a4416381818c5e0f3c11a403182163fc457c808f01ee3fbc2dc8ed91e9a064420f930326ea3f9c4298655029e3f041348fe301d2018c9938031054a0604163c33705d506061dc82350dd2175a018c223011e3d3407b8fef02163fc407180e5054611041c3839103021d34990803081d34c0c42986551fde3b647da8bcb01d24d3a0a7ced925b612fc13f934f1f69023e0858ff11db203dc7f7841f00e60d1c7318fc11f6a09d49ad8fe3011e015c018c0311fd103de0858ff10b923b641e9819101ee3f8c1348111a6ba3f02085ced9083e042c3398fef1db20f4c07b8dfd1fc5042e0c8810b1e9a0f4c0a78ff102223fbc13b8fe301ee3b620a7c10b1e9a0b1c7e084bf1f6a18a40a786c91fdd0b1e0858f4d07a6064413682691fe23f8c8bc8ed91fda107c07b8fef2606216442a889f0f7621ec2c086d3046a001c018869f1fd233e499084490a1a120c6cb854683233b6420f8e6282173b640c88fc100e701cc2e3826b0215064676c80df083e06447f783d317964c0c07b8fb510ba3f8c2f687d904ea0b2416d894b1fa6001c4ce8fe8833317ac18b41919a923b6420e85b901be303c47488550f7621743e8858128a601bc002804b009a066410288990313062445b411182223fc20a7ced915f20642088cfe5083a19cc2da85fb2606217442b880b119a053c7e08ed9079a044201acfe71fe219cc76c80430069067620e819c83cf3fc476c8fef0ce609547a68043006a3f9c1268c0500c6132c7f48617055a35047e08277196609cc33f8fe308824c9a01ac03515fe09b406c8cb31f8103de1ea82c71f8203dc0f38ff081ef3f9416380f71cc60bac365865107ba1a1419b858b1a8e038c072848505fe31f2163c0f71fca00cc1ea82c70dba3fc21eac41f1fc90b1e7f283d90bc621747a6880b022103de163805701ed0b1e7e085cb1fca00cc37b82c70e9a45e499f84a5088e3fb47f48feb1a0a3f4a163cff104da0b1a07bc2491f6a3f9407b83471e9903de7f2803f1fe20b1c1368fc1079a0f5407b43cd883e16fc41e88550f7600fc7f7824d0ce6225c1e685810b2e169c39286d30d69))))) (q (q (q (ReplayFast.packedGroup 6 0x10b41f384cf090e14c464384c687831a645598ae702022b341b583c10ab6101491c884911ca1abc574819509ee2b0456b43c18d5e2b94573847702022b3434c8ae9089a2b842758ad682030a8c080435987820d6438b83831732005c0e643c187821a642ad8ae509fa2ba44a2844d15c21aac3598a9d07f2347a1acc35907830a8c56643598ab62b1c1ac8a9d041e2b1c22991c715660a7c01c8ab717160944830906b1b520ed616f802c869b13f40ca434786e62aca1a1c4f715ad0cf631f8ab2866f073c43f814d00fd0cc660a851f1c790c9634285d112be00946c18ad8862746fc17443118d320e2c9c3932915550c3e1e1827904ea3c9a045c2d305a2022a17dc10d05b90bb64c3847d061e2e941898c1a812f2b548ea8096859f3ea4135908684631ec410f849a8457208441b8230828b044444e40ff92be468c07f842d01fe1a143288d65267e33e48bc845b08b2162c0139323015a06ac1e085ff070a1424a1240ff8c4e193c2ce86510e821d243428d5f1aca4cfc67c932122f20b3c97482ed08ba0bec0f181db0a6203fc2bf8145070a12c41528023045638ea0a2c4db015a4b8405e870102890bee67c845d0e92257c6b2933f264245e404285ff015a039434784c685db22e428f838501590b3e67c88831aaa11642ff858b25c21d7a0fdc79503f50b1e20484f508190aee36388f6813b074404e8c5308de2a42019c421006616fc6fa8810855f374409042ad8d3200e2154cc332461086e00182d3182107ae6b581e784ee35ba0d0c00304ee40a20c8c277201905ee0bd8d5681d317ac074417f9cb62a5a09bc7fb104e0a1200dc17f003647fc0ee87ab004a18443058105026e188c6f141379026189c41d401b8f56009409b801b002a0f8200dc5c9004a379a006c00d00360064970892a82cf0a8c0b3417fa3c22b620b3c24708e62b6200fc01f0b120afa0a7c2bb08590526104819b164904de3a3873f0566172430991c5080d04363a8874b10ed03de05e8ad681db13dc55540e988523552057cda715ae309c6148be71842230409586bd0ae2212434c889109a2131a054c7a71231025e3cf8799194d02063778be680ff1e941e5826b1f9d016622285230a4e14b447d400f8026003c02c8e3d15b201ec00884bb08564ba4224887117e200dc890889b0f7e073c6058357054a4d1c1f5873910d2037c43f87d110a20f2a03dc95f27e61182007c059096612ec25c80110026003c21584fd00fe147c295840f0546329428380bd153a4e1c03d940b12be34241b8888b005a059c517833d031e3e547c68f6f0e5a1864414407b81b2222c0168167021a02040c790d921a601ec78b40819f1e3e342788ec280ff004425984bb001e32941f184fd085602f402c84a30972004c3bb877f0a620204593850700fe0a8c9c3829f2706502c3a9867706e20cf2040c4b30946004400783e30efe14c43bb87850976329427e80590972176c8e3821b12be1dfc3bb80bd0ea628fa007c059182a004c28f8785017a004400793c322d5003e00884a30966004c02c8c15164e147c3c287770efe003c25c852b0c09003e04083e3001e14c4324407187c614c202cc4b3097612e4008801309d213ec27c84d909ee025c03891ed25021e443bb851f27aa0abc02c80e908da2b7c62a8bf51b6e313202ccda718522b5c6108be71ace04ac35e8d950fe601642958651007901c6009807125d213641524097896612ec00880130b5a221c53b8ca500e313dc0e8809d058d01a63b9857e80bf028c49c85fe80771bf41da4011808601a402f8011096612ec01d84f7002601c202fc05f00ff12e401c406980be12e401c8013008601a40a481eb002213dc038405f8972017c04b407d8572389415e405f80be4c54126405f80fa010c034814903d6004c02f80710e1213a427d86a280bf010c034814900be088c03e84b903d606ac0d780bd19d21104008863b09fa1ed203ec04300d205240f581b5002623c415180718622118c56c4069815a12ec021867f262a02f40728011097213ac0348d0b25c24c3429a8145054601c203ac0dd06860fba038c91f00720bec1264069932e00e4056403b81c601fc0544035877a1eca017cc7308fa31ba008c013096645742518597005e004470c88e1010a110c3bf851f0621004600984b9097612cc251802f007600d498a80110f1e105c16f8ee30832404a008d15d0b2e469c00984b9097612cc251802f007600d498a80430022269c68d846300d201d4072878f0926146c03840758d22084c60a4011802612e425d84b3094600bc01d8035262a01a43c79141002201c620b826d05be064476a406996e2343420b403ba2ba165c33e80430a321d6c5a9855b0292469c0f58074805f004c01780ad15062c9c0a7402f950645742ce84a30966010c0bf8043006a45742d984a30cfa12cc25d84b9262a004c01d8069005e3cec0f382df1e7d00be33f806900e200bc003901f202603dc80c867b0792177436a8c2c805f01a433f802f21020ab488840718e522dc2017c0ed005e01a433f809305a601c483d910d21a609b41a383b1153501c605780711ada0f1201dc03522ba16cc25184b3097612e498a80430026233c33f81a103ce00ec16f8f3f1e723d0c77e807d0a1e09b409b843683cf001c7718ee11dca0b3c76f41a18cfe105c16f81910832) (ReplayFast.packedGroup 6 0xb3e1dd8220858b0d6c38b8b0683bf0dec0ef42bf83da02d2159c4b500710aa69f38013137108de11b90e4837f06fc2098f06837f105421090aa803717cc05640158036005437b82a8802b0f843a680bb0029006e25e824b0c22006411a8a31003617cc25a84ff015a06540df42ab8b92471445241b798ba2a2c23e8c5a82432e545cb847d14c503ae0759132822f0ff440740c7841e079406280c7022e06e206bc2031c364bf2032c019024100ae520897b08ea186a013c2791afd00660158065004e10b42e780fb002e18bc3288d5f0d0a20bc2e185510c9e47141e787430be61d346cc84e513d2137406b8303081a006497081b7057d019625c802b8ca203ec0158064837f06fc24040fb807219443a685510e9619d41ae82a30b861adc37c82dd061a02f418840278496194416280270ca21d0c39d82b3055603ec05e87cf05ba468c05d85c909fa1aac3ac8d990d6e065418842c5858a194416787430e760acc15580fb0f9e0b7453f801707c647ec1ad80bb0b921aac35784311b32502c4458cba859f265c155c2ab0ca100ae013802a858b194415584bd00cb019489642ab855600ae1f1802a85571d3401340af815e101212fc0bd157109761258e7e84530edc152400b80160baa0f7c4610cc201ec364842c80170b5400541d9802210b20e5c11b0419071617b84bd00710706580833482fb43a48238f1f02e7177c0e04171859e09b413c8f7682df107464c415b970a297c23d8b70829709dc9e84087810e05f20a0c5b7114504f614482ee811b179404640a98d5e02a209dc08704bd04d62f58520826317cc133411d807e0db2083c1d9023901660f2805881ef02ec6f3402b8e9a00aa06bc5a70d4d02fe1d2868880eb04446ea4071817639aa02cc1d9020d00a645a82fd00e9002e00380bf058a0baa000c57302b6002c07b82a316c60c6c0ad85730a6e035c02c800b00022cb41518b6301ee1c542ba8c27118221343f888490fc638fc08781ef19ee3084049849700e1002e2b9815b027a0004202815b017a11dc573805901ae14dc0058bbb062a50cc0ad84770a6e035c02c8001080a002c5dd80bd15ce15d43f1889111ca04d405e8ae70846106472a925318e213b462e400b88ee1c540058573182a032c0988c5d092e1b3c20081430a624d842739223001e076421d84030052378c26380411bf504c605e847700da2b9a02cc00100b211dc9d3405980022cdc596400182b6002c2b98c15017a035c29b81770ede000428f877f11c223d42a9848702de04fc28b814108ee31745dd8131112a213c02c813b18e505062b98c1502b6000428f853701ae05dc3bf85530016145c3b7816f027e238424388f5017a2ea46108131112a213c02c8c2b02770eb409e40598ae6259c213919d16c5002e2b993ea800315cc60a853701ae056c065813b08b2083c0bb800b02e210ec21e800108ee4fa408b880702de348c0a088df0c96052c2a989090e42145c02c8bdf172e09445f740018a6e15cc60a80d702b6032c09d857513b2000209dc8130efe4912000cc27041e05dc00583e7182a1dbc21e843b08b2201c0b788df1842154c09d87031752016492986c3171e224c000416f99d24b7206bc1c502b60a8c0ad80d708ee319429d8405041e15cc60a80cb0a6e2d8c14f8517172e4b8c5ef9275070612648fc415b8ae638f206bc5730aea15dc29b8c230a76101471e8c2313b2305406580f7041e003c0ad935524ea2f44387816f0396035c09ec2a316c5035e21780bd084e083c1d7884d10861474243813d06c205cc89b88870e2618ac06b84dd080603740b881170e8a0eaa09ec0bd084e083c09181e3073a042450d81410756346c40780a3027a1d1439e8578839702f4213820f01ee4c8423f8ca10d420fa40848123073a2d8a0adc9d91026453c23187770efe17bc3308d551bc6124c3ab838502b507162b9853908ee47aa0cbc73910fd03ae1d8811101d5054604c8a910c7e2a52080cb93170d027e45588a90fc61fac0a881cb032d025e573810115d608a404f809715ca2b9c238810115d62b9c19e809715be346404b8ae504ba093c1148acd041e071406592cf108e206c073809304fa2aca12ec2ab041e097404b8ae515ce11c48e38ade84bb2b9c0808aeb067a025c54e8093012e08a41c58acd15ca04045758ae7128a0d0c55b847d148a083c05280a301962acc1b992d104ba2b1c423849311ba24e426a8ae3248628cc0da862086870a7c155c0971a3108a604b82a31a31025e04b8342838b04041a38aea812f103c0808aeb15ce251423d846d148a2b7c10e80cb09f20a8c5668229080a156427491ed15c21dcc3bb835d08ce0f9c46f81c526aa025c1ab835f17322b1a0e2c17711c2154c1b0800b094e33a445f409795d21af41ca8ae702022bac3ca8ae30ef21c1455b80010cb6224c45984d3108a071404b422995ce11ec52284f915d211b456f80cb081e04045758b8d06ea2124155889111ca2b8c2a591ed0eea1ddc27484670dca2b841f388df157a1af449284d3061a4ed2080cae702022b5c114847b25022912114c10115ae2b9c23b8ae4820313dc68c84fd15d20d642028ae5156604045668ae7186a21344568371045248345718537078213ac57043c18e2a2acc0808acd15ce0d642028c351092224427e8ae907821af43e085fb001e)) (q (ReplayFast.packedGroup 6 0x2ce09f80b309ee2dc2059c2a3043a039c0598dcb238e0aec27b813f017a128404b8c2717ce2e3c08c86df108a2084142824f10fd04fe20782ed02da218445382ef043a0a8c14f8241027e4f0c1d08e00848302f404b8b8716d209749968b7e827f0bb4207816d10c20bbc10e829f0db60a8c45388811866038c12e82491a6a00349ca8ce9250209045a58269027e26fa120c271172609b46c8832113750036980824100c2200c00642ef85da05b420780bd04ba142a0b6c4f902da103c17680e30d8e207c8f38249199e101412e930105561834151840f182e449c1988b6319fa203c1b893b9072226fa0b6c2ed278605b2176c40f0f7a0bb44d4824c85db30bc05e82a303290bae2188d9882df19cc0b742bb85f61942141c78f0ca2433c43f8e6284cf02f418c84a0833f02f40cf8a0884671b6c6d0858315a60be4458414b814a017a09fc0bd07224a0428540838236480a02cc05921fa003c87480552186020c0454059801e016206dcf9b0296094a02cd0e927ce016473140a780aa0064056801b05062bec082405980b2315a041d0c305aa12f487f40598296020c06d8041038a430c16182d5213e43fc4c68059227604fc2429209014e04c4913805b05762b4a06dc14b00062ebc16982df00b2430c87f868d01b632b424240db85a6430c16f90ff0c6e036c913860915a6099c05640db81b60eec152827f0512412411984b921d108ce46988530caa4c8c5e78f2505c608ca173c7b901910b167c18279216d09ae0e2824c806700cc9a742438d0e0e6445883b9071104de1cd8136843716841218ac4841b249c91041d79d8609ac7794167854a059c0e441558972002a064c21b05a20b6401640c583ae083422940c3818a2f9c14380c527fa307c5f380bd012e080c61391d5108a208466d80c9171e030c117815509d2308427c8be7017a025c61485710d320bfa0f4c4f9185105560628be702aa07a4143c15d184907a62fd80bd012e080c61391d5108a208406c8cdb1b964ff40598b8f02320a1c14293c5009e093c9bc8f7316e105560628be7017a025c0aa8ba904962dc49e180bd0492236c6d38b0c82bb000490640c582ba08040ae93c307c607a410e8cdb1b964ff4062849d16560e9c11283a107e6367c070886083d34f0c0f48517161a107c13d41e996c602f404b831506424b2c12488db03d211dc5dd415d858a05743de93e916c6305406588130cc217bc21c80bd012e4b2c1908c2e858b05749fe87bd1192087405e8c2f15720f8c393415d8f7a057410e83e3278613a434e415d982a032c4098c170f0a02f49e193e725ba091c01c815d19a64c3a15ccb07055f05d41b44201805e00e20f2c94d005e4fba0d9c1b311e1075e08d845282770ec407c938b067e06a409d86f105710756086865083a302f404b419985a60b0c7ef416d8492236a0acc6330cc504d606a881282430bb453540ef905a000a034cedd05963c0a017c02f00d21bdc18b85e7096a066469982dd066101a6017809d0dee00bc1258317097a172c25285e70b4a21842d084b50bd206640ac8d7719fa10fc0f281dd125214c4034850a805f10a437b802f01de13dc151830d017a025c30585cb157221f428f87850cc2092418240ef89ee00bc151802f017a005421486f70b961a642fd838b02422ffc5fd9387139a1b8428f8d1f11d622b4a078537249214dc5fd8adb0d1603ba090c02f017a0e2c00a84290dee172c34c85fb017e4edc4268c711556280463688ad0a3e347c90f86570a6e2f0c9248100805f1bdc34c85fb03a200bc27b92c70dc223b44278755283e4674547402f89fe1bdc0e881d509ee10a456c92e90242172c30585fb012e05b41088ad925d204841cd8699258e1b8447588ad11c629842528025096a13ac25e81b7026a06ec09586bd005e080405b81d702d2095c0dc870715a6469c6c588b282db025c1cd869909ee4b1c37088eb115a2b642528025080a12d448d84eb036e04d4095802f016e0b9c0eb816902da095c63141d589ee092c0e88015085234a420281d5012e12f4087802c83ab34a456c833b06ae2fc401b80ad032d074627b84ff012e1bdc18f92c6826b2a2c54781350d7a07543ed4135952a2a3c0818205122d049600a81351e220494207842b1e1e092477687ff15de02e4224844b0c8a3c4a092c135002a3c6c48a8317097217b425a8f0f1dda3c4420883310f1e2bbc16e8449013903ee78d861d208503de2ff85f50eb501ee615809717ce33ec614407180060196202810f012d015607b807100ca03ec2e8802500aa0abc56c86851abe4fcc312807b1cd20ef419783230cf103de038806501f6015419240af87f207ba00dc01b0ca101c607d80551c7900d637e803480ab13e403886510ba2019405784fb048e173c02a40af80e2173c01c407180e202bc32887a90e9647b2057c03900e319442ad935d1abe1a140578247049601c403280cd1cd20a943f2827f03ca4da4092866f0f7a2d7a038c0af1abe194425c8070815f1944342935d0f521d4416e88f10afe07743f2405580aa0334734809c80ab03dc9ae85d10c5203346af855b0a221d043d483352716323c1529227051a02bc2b0871900aa119c0e840af8ab6033407b85110aae130c05740f78f52155c06680f70ba2229c1b1855b048e0a9413f82c5024b02b49f391ef0249) (q (ReplayFast.packedGroup 6 0x3458382a8801b0034613404d873e4e7a025c2a90033080400240178566001200ac039000900360068005061a02f400b87a3002a0064339809709f21b7c614884911ca13a4a1b8c208033003400b84f9185202f404b8203000a0c345b8837300721a642a787651bbd005600a8c2a802f0a8c5f34015a5020036612800505460c340008d60800b005427e80170546001400680190546001405e84fd1571006605e8512802b0054151825f0009005600a8017800a0a8c0068017017a123c5b14017801e04fa00ac2a3000a02f41a64005801e0a8c00b8019002a001402581d5017a36a407f85930015005e00a804b000a005c05d8997225a010409c819f1c510066031800501b2006485e808b009a4f7c85f4019800a00640288063000a006431b800d184e01bc2fd91a3164e2fa446c829f023101be002800d009603fc59382ee802b018c00280150e9a194200ac005002a30bc602824d053e01cc43c80d9217a26c40454063800a005c00c80d906ae02ec0268063049a0a7c0378073010e4334787906304d2389c86440879cc6505c2f9817880e7173c00c944506aa17dc34682ea80df0014026801705b63a14134906a80c700640068c2703aa18dc05e85fb002a17248d18e83053e0d745f4846b02325012026c01900a1012e002801900960134028c241185d01361ab83e3003238fca0c820f021a06f2025c0050032003402681a50095013614f8017185e17ec0268c83083e075a026c637001a2e1423b8b6b0d762d62025c0bd001a2ac414f8005002e006431b80d9184e012c3218b670ffe2d5432d93c501a21fe2025c005002e232c00c800d184e02f4558829f07c6036464181d70b8e2f2c9818ddb00de214c025804d00a20e4448f899b10be02cc3a68749021e1b2c07c80631ede3d7c7c68029288a312c22483931f1d018e002801703ae320c0398da30312419a002c063000a021c04d90cf18620a7c0178277261642f419f8dd4813700fc0028063010e02c407180d901ca0a7c124802f03ca09c40618c7901360f6c42987b701c23a444628049208a113c1da40e19dda3c4c1fb84291e21030e05c88c5205d02c620780b1083e026c05c40b1881e30c404dc29f044a368498580e112b9021e0068c1700c61ffc73180d9049207940584063985e018c5c28e63102d018e00280e3049a4fbc6178c0501b2021c04d80b91862376c028871d05f6052c031840481672cc45898db91641018e05e80d900c601ba04dc0e301ca0a7c006809a810f02cc07180e5053e30bc5d1912b09324c2c0438c268167038c072829f001a0d5c5d1809b89324c2c60a8087853e093473e88411ce100160598c2f053e0a8c00680d927de2e9c126822f010e21fc576827b161a37344638357152e376c061885d10aa00140258e7d0fb21eec04d867318fe2ff46358b970bb2070a04dc0bd012e0a8c9e180d91f2a026c087818507224e2c01688a1060d021e0598c2f010e398c86740b3801a0924017894d033202cc60b80fa816709ec58688c51679018e0878da90059016e16f90d08087381420e8dfe801b003414f805b016605b40a184cb008610940718063043a51141aa8af70f1611920b6c00d0166018c28184f30265050e006824900b6087414f825d01c602cc99380630546088c27b944502660d542508af7100e12640a1863b090a0aec0b68ba3071a0d041b28182816713dc006824900b60a7c059801104b902ce05982dd09f20a8c16a40b3801a092427c82a3043a0a7c259842d04ba0bb2043cb850ce63e4c1298f1880b700341248cdb00b60f8c9fe82a3043a0a7c15d80b30f5a140c3938a390dd212e404381f10f7a030c5b88357113502ce006824919b6016c9fe82a306624a0427b800f01661ef4133862d05050cc6910944507fe1252176d1df05ab02f43c7807a81f71ffc1298642801b13e400682a304be03ec00780b281f70a8c008813f09ee1282006c24d05aa00341ab82a309f200bc07d84f7069d03ee940801109ee04fca0b816c801b0b5427c9281043a036407d8e0f057600bc071801109ee04fc4a68c3302da25743c7800d01722eb486740fb85aa0044151802f057625342fd82d509f24a0407d84f71866257405c8da51792107c3c740fb857603ec27c928105d903ee06c89bd01f50bb608081d116d22a1c5ad42d5849a336c9fe84f9250213dc4308651244e21fc6094199937a0bb2096c19913c102a635787a70152483c32440f3895214ca045c08b01e6022c16a833081e7092c786408b801e022c0798f2700aa3c3416a85651e5103ce78f803f27ce022c02c86370ce6067464f8eef10aa215c14487bb119a04b418786db0c2a03cc39282471e1a36d416a86d315a63ca2096cf1f27ce398a045c0591dea003c78f93e7007e022c7938be10ce618642b5408b817601547868e63025a0b54161808b1e523c04020913b274a18bc0cf8b9913650cc60178f2885cb1b64013c02705c906fe0df90a7214a106c7814325848e439218dcc79123d0c667a98f91029a3b2a18bd2c9070604c43ad4315805e0932188c27704ea3e92182c05500b2000c339886d1e4e108c9f642ff89fa26a217dc29f264d0bbe0ec8c1485db09c48674267817a25ec22a826708da4ff430d42ab89ba2772138c0d91e36352c821425d8f7a04fc9934241905e0aaa0b6c13f16e1) (ReplayFast.packedGroup 6 0x1d3402a804703ba47fc0814047817a194405380470aa2024402a842d1026281415540a7817a13f40078651017a011c048877d0eea1a1402a80a71a52017c081827305d2053a053c0bd001e194402380910efa1dd43428055049a029c11d814e814f194405e80bf00be02ac053804701220154126835702ce1df43ba81e105fa03aa055c055049a02f405f800f0ca2011c048877d0eea357c34281770156059c065842d03c20fe417e800b021202ec0b484ff1a56025a055c24d0476279a048c055100a170c2c580be808f02f41ee93f30f0a170c6af80550c46194405580bf049a1494723810b027e20cc47983b7052203941ab80a70d0a10b473e80af08be19340489251008e025c08480cb00ee05a4075831f25ea02ea072c0551a520392053c65100aa018c69480a707ba039609f824c814f02f43288063026a0924072862701fe469c2aa80a681cb02f4328805500c634a402f8135051e12fc124801b002202cc6af81d9229e0b1c07280be826b194402a80631a52017c12691a3026a02c20bbc405170e026400c40e79a0205ea009c2070025014e1648fd6800b091c0318055036a001400083b1013600ee2ad80b0800b014c0a98247049602cc1d88063036a001437c83891a6613ac25292f303b21de4206400580a613dc01d801100c607140da84c700a613ac02a824b0baa054c04f80b3034607646a18563093e02c41fd800481cb17fc33389b70819014e05e815300a6035404e405380c606ac0da857f0eee00444f184fb0ab6092c04f83b1038a0d5c049830d0bfe0394127805311721ef4613878f01ce09f440e884b260a2f9a029c0551aaa07b402982f313be1e3c4a9400180020c5a0b6c0010f25059e000816682430004090405d800201720b4c001036d006e000801a82bb0004167402b800200aa0adc0010451054e000891c82a300040ad414b800205420a4c001029102060008080821700040854143800207ca098c001026104fe00087d6827300040e941298002138204ec001013904660008708822f000417b41158002167a002c00504ad044e00081c8820b000438d410380021b1207dc0051c4103d6000823c81db00042d440e780021902072c0010a29038e0008e6881c300043c640db80020c7206cc0010205034600289ea819700045f840c780020a52061c001149502fe0008104817b000471e40bb80023832059c00108f102c60008ad8815b001425540ab800a27fa054c005022502960008cb2814700040cd409f80024c8a04dc0012849021e0008cec80f30004438407780024b1a039c001241101be002893a80db00040554063800202b202fc001054901460008220809b00142d8404b8002299a021c00114b900e60008a84804b0004552402380022a3a00cc0011525005e0008a8a802b000452a40138002294a006c001152100264f782cb037d001601280018012005400084f7001e006400687bd0096003400280550026010c13b8b2a800300240008005002e00e43c08cdb00021564063401785460004004855b036a47b43b9802301c6005a011c83113f627344c08a07122650544e0401585460004004855b27fa032c00a8c770ee6244400b4015800a000400482a327fa07142ad84f70ab2003457a82af009500261518023000a000400a81c5001213ac186804d1c82316c5fb81150072080429b8bf907fa168a026c00909fa02f404b8005009a2fec63682ad0ae1013600480bd071613f404b8005061a01345ff803904021a645fc83e700c5013605e8009012e04ac0118005000200540e284fd061a0e5405f8115108a14dc57a85a302d205dc3e2811701da01dc06b845118a5008e00a800901c613ac27e80bd012e00141d8801713f627344fa89f100ee280200bc001000a071405280bd00be4c3c01140158002083c96e80e7095e005c0634009801a00141518001041e015405e8dfb182a2d8c00780a30196145c12580430f7a09dc13682a902ba2fbc2ff81b52392002405480f4800300040288c6b03a204a400280390d320c3400a8079054631b45fd93b70ae217f462d8073001900560e880050072005402880bd0a0e0a8c9c381c5009a0cd44398226809b00540028039038a0a7c07180e500a20a8c9c3850703a2024c186832b15564b54087822724fa0e441c386eb046605a48c74001817a025c026806d00020a8c0398bf700de0134002803900021014039806d061a3cac62f86af18c100060288005061a0a8c000815280db01bc151840500f201b45ff4079800a1be401c406f880a0814002801501260c34037940f021e027a039c005040200e41fc8bf880df013400280390d32080418680010a7e14ec5fc83fb07f20f9c0318c6118b227c435986ab0b6210ec6cc40638f3a03c2026c0050402005402882ef07ce02f454e8c1500721a6418686f909d62aac3ce80f11c8100560028201000a015400a8063096a101425e8051061a0a8c6618391009a484c0c68b070ce6036a026c0510552013423b85bc80c70f8c0028055017a00e4100829f0546091c03c806300de48041ad83350552323c0068bf900e6098444d4073800a03645c28b0b097a0c12037c063017a01441518ab1000a00e403c8699048e0a7c1f193c3061a0d5c18d833506161adc3c2835d270e377c5554063800a1abc01c4051a5020a8c27b83910032)))) (q (q (ReplayFast.packedGroup 6 0x2165f081930842315c39b80588057017c144802917462f84015914f153a053408b80ee8057017c1448ba3010600bc08c80110052453c01584f314b20272041c2470106045c4cb40838492091c014808300be04fc081823f051202140d781b50bfe002c07e81310ee600440bd800b0c6a175434b40858106021406a8390810b0044124808300be00a48a780ec8107091c071405d89fe025a028c1ab19c501061868104805300a425e804100a2018c123817b118e0cdc04b80b10a0a0272020c02902f6231c02880630306010402e829d04760e4406a86af02410176463805100c605ec01480410306112402e87bf0bee091c0ad84bd00db05ec19b8215012d0176017817b1916073c60585dd268e21a43db87d1117a214403f84c527de2e9c301831f19a10146123802900a204fc3158291189644dc0178bf9017a08c404685ac80a3091c014802f00da0144081828f00ba23c45fc80bc80a301b402082470052231c0418085013e17fc028811901661df43b9873d0c921c841c440b3805e053c0598745094a33c41eb84fb03da119a059c39901ba1ba435c40518082020c2ff80b3053a0ee4028877d06022f6a028c0410772021403685e50c9246ac2868449008200a404f80a5274606bc123817b025a34a414e81ab002202cc0c2802f0d32231c02881051a6604040558c311242348410a824508422a5c04b916d0f0e214c42c84f70f6e227c53093470a8e03c431f8c5c810701b4123802902f6231c0e58097097a0cda036c4b500510106123802902f6231c5f0889b174602140368063008203bc0a68097096a020a028c6f90d5e00bc0bd809f00c6004408b80a52746041409680ab18623484210816c8053091c014808500da01044cb80f90232014207cc02901c7043c0314051810a01b4020809f010e001409a4029918e05ec01481cf0492060c186805f0d2a046407a813f004e302c0c5889b022203e49b5818d01c61efc0288529157101463d6850100a20afa071c89b056213240a4852907221e9c55c402982f6231c1248c0b0316060c013889b07720a740e7811101f200a410d862b01c6312c22487bf268e452c0a0418d8306226c0148110831705ec4638027031301fc16b8183848e21fa0bdc04702f30354328413580160af4310886a826300a40054105821e04340da8211022e02940988105274504c608681b511e2045c086810f026208d409680bd1a5213fc04b831f020104c627c84fd0179043e08681b50022045c0528d3b0015012e5d5847d0095017622d805c821b084408b80a5132e0b9c25a927280871e1c5bd8b750086309c0fd8b0a814b02941bf8062814b018c0ba80a506460a741de83f1013e22d48f283d0814b018c0ba888f0ee60d4c05281bb096a265a052c041014903fe23e8b5081ef0ec45f040e3852219aa06ac55b080a477c0fb8219043e025c04084f909ee13a40ca80e31092035462e8c2108f6005a071d2fd20ee31c206ac12b0fc6043c36b40c590fe0b4c03f406b80d6402a046d1e1009b021c478403b80760e14086803b096a03fc1c292710502259c3d582110e6a02340de403b80de013401d406f8b1e00048fb404d81c601342ae855b01fe031443f80ca809b0134307806f026203dc964873d23ee038c06a406f802203fc2ea404d80be19a445c83fb00de03dc214804c81ef017c33488b907f650bc3578131259247dc071831301aa1d14121867881ab04c425e80c8809b017c06a80f703b619a445c83fb00de04d40bc80a3009905e60ed81e301aa19a436084e304e649d209ac13502f2021c5404179826a03fc3ad8005001505de02f92e909ee02c20b6c4fd0f0d052e0a5840482cf084c953401d897a00720b1c3771029058617a86cc8267018c05980050bfe137c09940c7818e124415a8bda82b33d741658f46824b0d5c19a8b0705720da4170821306a24b04378410b8b7621fc01381cf0f7e1b6447e40d184f23b32044d0cd21c6178c7c9405d8112017205ccb2f21bd02ae055800f1e1d02ae05c8f1b0156042c32840ab815602e43288f1a815702ac78e8f1701723c6c02385730e4a156c0688ec30a86216444f85410a92143401682cd1dfe159c78a850f1e26189c27d865d0889034605c8f1b008e156c03140ab824a3c642dc80d11e2e02e478d85cf02164ccc78981591d8630ec429885f26be3bcc1c984490155034606881598172006c78d40d181723c6c2e781251e3216e47618c3b10ba1f6442c889f01a212f401640d19d8602e478d80470ae615240c7872526be3bcc0eb87f68173056405c808b04ee1f0a05cc0d10c6e1a0c05c87c282b316ac76140d187a600b431b80d1161a09dc05c808b02b20a24985833f05963bfa0acc24d024a1532068c7c31e1d030e16181be8103020427b80c317f5013633480d504760ba48a783b301360564026860f04e5013602682b701a1053e081816c8293046c25640d78642035a07bc0ff01ed050e02a889a824b092c092413581fe06c2086c0ff0399000607f80008217015408640ff8ab6011a072c18b0015023e1cb808e817f0d9c11540bb9bae058a051c6f105e20a6a009c0a30412004c0a440af899a050a055c04709ee0272028c161076e06a402840a78e9a18bc2e791f3079e4efa048c7a90ca1011e05e80470852468c0f780b0808f029c25c8651014e) (ReplayFast.packedGroup 6 0xc5400581b3171602c201ec29d00760dfc1d883b906ae004c108817b0036065c018803d004e04e416b844900fe1a6c957818705c61664023840f0c8e093421487be808f006c02386d32396093201dc29d005e006c0894013853a00ec04f80a52616045c008801302f6006c1d8832f04960c8c07b808303260a4c03e8b3527de352c5d78c0d09ee11f40af403b80360c5408740138026017c0668d288027000401d914f0025018600d9324808b0b3425e9052807319cc6c4401f82f6006c093401381aa02c2000c013003e000400280b9003f004c08b802f008e1b4c4308c33049605ec0058997003e07e41da8236802705ec01c824b005e004c43f802700c20112009c039005e011c36988611866092c009828b00de007c00580bb0976107c03a401f851a006c19f801f04c901be0bd8aed174244b44cb831f069214a404b4061802612ec05940398072004c211801300721074007817b1e5e09e47634039801e05ec01c8012809705ec7ef82791e95010e0bd8d508003004c0008cc9000205ec008889a807335a420f809080270a7404e801b1b5a453c9748be7008e1b4c250817b007217ec017824b01d2004c1ab899700c22bb2009c047184e1e6c00d83a9009621243c388e501aa01bc37180130d6e0c240214039807215cc05e404b8f360ea442488e50ed61b8a021cc2714ca012a01cc29d00020a34145801b017200e406a838927260e446ac8259068a084c27180b505f203ec2ac811f000a06e201cc29d008e2fb401c820700861e1c2e98c2a8087011c369829d0942309c3cd835717da0ea44228837049e02342858043038212cc19f937101ce181a046c357015a0ca41c1806f22b62eac5ea92b11871010e146828b008e1b4c00d83350a161b3c05486e7038222c40ae88ef0755000605e84fb053a05ec00081eb061e02e405e80d504fe010c1b485bb003a4d3c408885b07da05ec04684b9097609541d14043808e1b4c19a82e301aa0a34145801b04b6024c06380a30616078c72483790085024e02386d3066a0b8c06a877d05ea0494021c01d02fe023425c84bb150100760bd801b1055000605c830d008e1b4c0e28011053a026c12d80c50002035400e86b70efa0bd41a8812515022ebc0ba808b00061a640948d732652108455a401d851602e414e809b018a000406a8011038a024c14680470da6006c06380a315021da41858699096a34cc0f18d5502ce0d4400e83790252010c3818c2718560dbc38840c781aa076c2be81c7232e0582000c28d0516011c369801b0a16070437386cf0696057406e81ad000200d2062c29d01724c24023409b853a006c04d809c80af05ec3d04047808e015a05fc01b062902e600d824c80e705ec18840618516018403940b382f63802056c05f0516273c0b24061834e082c030844e8153017c09d81c0812305ec0688f40811b05ec7cc827921d5021e25b83de81070a741d883bb00da020c042c7230285020e0bd930b00220212036c0a50fb9015e638805708f6006202bc1e90179011e27c80bc80830b4c001403d822221fa015c1f9007900a6128827d017e206200dc02b01aa19440208699048e006c023806d0015006e0418041003609246058699048e00a402b805f010e0cdc89089610215021e124824700ae040c08c80f50036226c0c1802b01aa0e440a4811b09e62ae202bc057046200aa02bc04100360622022c2d700fd010601580d50ca2006c1238041008a009c25e80c4808b091c01580d500360a24023805f09f21ec410f91e104920d5c51181f501d6015c25e8ad3042a04b41d0809702020c7c27b84b91aaa50443c34041803601040438045008212f4023808704f20444192408782f200aa041c4f7005501b601582890462017a022c4bd004d010603680450082011e0158289008e478402f40418d1a00ac06a84f909d213ec02085cf168e02448f9865312d61b42020c01b008101b6022802b01aa006c036404780560354023406d932e19440138047867e04f49c9404580560354328801b025a032401580d509f6025c19b828900be04f41bf814a80830cdc04b40378ee2025a015c047006e01140368289048e288c083805f264e04f41bf8381067e01043c28d9f24a2025c32e800b025a0bfc0154041806e0114036828900be04f419f820d264e091c1c0837f0772041c51183570bee006c01488130cb2489c2cb8ad301d6039405d80df015a036c020406d805201140588247006e17dc00d914f02b601b402381830492302c17f804700ee12f41724045808e006c44d80b10512017c02281dd0422085c94280970cba01363b88404808b0a2402f801b0162011c12481eb048e2bb401491ff077e1ddc3d7881300ee489c36c8ad3074500de02280370161011602280470036226a022c01b0052013405880bd0eba2a7c23184610cca034c123824902b6033c3c2806d085a0114457404d851200dc511810700be056c14b83b9018e19c2020c55f028900ae023801b00520404079831f0cee157c05c401b8052020c0158117011a02941d8813d0036027c0318087274634a40208921025a129470c804d2392036423e91ea811b017c147802b0022020c017802900c617fc04689b714b10236099875d013900ae123802b021a018a015c011010600bc014805f01ea006c0158063015213ec8a78a591829)) (q (ReplayFast.packedGroup 6 0x12c73681728003003c0098001005e092c00e40018006005c14e82470002004c010840f1cc605f416c801500650086009851701aa0084731941902f9008600a80288003003400040178026093400d8015002d000e01080130056000c00a8055004e361402f832d014a01b401a82d9006e09d413b8f56806f00545858e63096a351201ac01500e100ce7dc900b02e63b72001c0150496091c0978e650006016416f904d002a0154097819d19d500ae00a8021049600a6009870c804f0c8c02f4021802a004c4cb802f017e005e01380ab005a0b6485e8059084236fa009c015002e00a400280290762004c01086f9096a00bc3468d4706ae00ac6158c2701020a1c27d807b012e30a4339838e80570f1c03c84fb106a0192014c013005e02e401580291cc500ae009802b005e00cc052809f274500ce18a80210722040c08c80508057004c0178029014e00ac01a800d00662e1201ac013014e00bc0148c27006600ae0fe80888053004c0178c2f05a60f1a009c029000a00a401b802b006a398c0098062806b00d40088e62806f00ac20f854c805300a42078035006d00a601483b100221f0c01bc0290072103c1d88037001a091c01d8173049601aa01cc0290762004412580388077413c16f8fb8807300a4035811d006e091c01d82df0072413a01dc24700d600dc7dc811d0073013c050827f02a500de76e82df1e6100d60068e62805707e41da8cee805307e40bd802d00560b7c014805a806719cc86782d3201900c616f877a805316ac7cb402785a20102012c2991a41007e00f80028047008c16c8d728047014c001401f859640da00ec015132d006606190d4802b005400bc00d09ee032a00ac0150022054200ac23101790046000805e801b003c27e8011001a0054125842d07ce035427f805f016250bc04b808100ee035c0b44015801a004406a805f0036093421492e9016100460068015001e004400c817b1be6006c006824d002e017c13f840f003a008c00f80268047003402f827f002e0064008801d003609340bd81cf00463d1416f8ee7027638c2011c4bd2726374a00fc17b27de017c13f8023269e007c4088ccd1f49008e0bd801b0062008c7dd93931ab9008e0bd801b006204ec022903a803f017c13f80df0b21007602c801f0115004600c801b001a005c02f827f02f6103c00893ef0046016404590eb20961e0c9a74019803a006400d82790b82009401480331ec63af47b4842509723d947b68c37117a1edc71982cd1ece4dc47ae4033801a017c00c82790b82009413f817b081e00cc76380391ad100ce01285c104f20074006805f04fe103c21280270ce616bc35885851d9100a6006805f04fe05ec00d840f1816073c01c8030804b008c00ec019002e006c13c801d1ec20044823401d802e022c02c85bb001a017c13f840f0071006600c801b001a005c02f827f04f209b4012801d004e00cc7ad93931eba056416684bd1ed9009e0bd8c0b27260b1416582cd00ae12f4021401d80b200cc00e40258032006c006824d002e017c13f802300b200cc621826b00060b7c82686f91b42005c27f800d00360b2c9878ad3206e13dc28d834b05ea00d406e40238036001412640198036093400b808b000a00fc13c801b1d9a05bc75e401782f6006c00b8019004609ac13b82d91dcd008e00b817b0032004400d802304d60b640c84023801a005c00d8019004600941ab805f04fe05ec6d7826b05b20682012c17b003609ac16c8fba804700341b58d908033003402f827f06ae09d40bd801b10560c3c0f3934f0caa22f4408868110ce103c4c48d89098237cc65b8def00e610947d34017801a00562148176801b13fc011801309fa005c00c800d097a00dc00a400d8032005c0118573001a004c0bd8a13004a12dc25392f3015e2bf200ac097063e0052012c019002e3a0200ac0ff0029006600b8013003212f402680968033003401184fd003212dc25392f3021205ec50987970026025c2cd840502c6478a00cc0171502003427e801709d6029400c8349014a0a7401283bd07760c8c398936704c60b0421a8e8a804b05ec576401982f6050c1374017801a02941d8803b002e0cfc00c817b004e01fc16b887e8033003400b833f0702008c052801302f612dc25392f30b3605c200bc03b001a0e041d880230026005c25b84a725e6166c0a24017801a00ec1d88023070215cc00980a5053a030404a859b02f6341c0a58319012d003627e801309d6008c00684ff08fa003c04b8065002e34ac00c400d804615cc0588029012e008c01e806109d62e5c5ef81ff06ce05ac128800d18ba02dc095808f0ece04da011c4f700460a745ca402389d6009401e84ff01c2025c02380b70045011e1288367008e1d9c32d808f0256324a023c25102d60d9c00d8285026e208c09185f110720c8c18182a7067100965ee802502f631bc43a8a12804b009401ec0130809009627b872523920092014c14700b9009601e8025053a2e6c05b809909fa328c1be817b00522f940528f9d07623e5418f805c807b008c31f84fd013211d427f837d053a05ec00d803d049a044c1918f9d0e4a045c05281df064d00f60bd801b081e10a4215802f049600ac08b8f6b1f4e2bbc7d24013853a004c01e817b113608440438722807b0dfc01e83b904220a841d8801b053a) (q (ReplayFast.packedGroup 4 0x342fd80090036000400a8005001e0b4c7318fd6801f00140008e6321210036000801502a9001e001800700170054000800b005e0092003c0030002001c00a80c8800f005400340098002103c1aa8018800f000c2fd824d0002006c5c2800b027e0604339812c800b0b0c165802c8007092c0018005053a0ec41dd800f000212e40038015175d001e00a80550002008c6f08009014a4c2c0034009865a021401a800105b200a2003c0ef05b20b2c4b440058006091c12580130012001400681c5000d0036000800d038a2eba006c011038a003400f40118002108425e8022800b0014004400f802a001a006c00f02e5002612582470006004c00a80550002003400e8021002200242f180268013005c2ef800880230004034400980aa4fbc5d3840f002208b4400865500121be403c80d509f634cc98784e908160b8c0248238801b00040158033001a00c2019c001002200c67318e5102e62892015c6f900f213ec274811500ce025a004c001001100a6164804a803f000400f82d90665007e000801e804f3aec1658ec0804300046e9401d8002370476940178002055a009c4b90005003e0068010800f000404582d905923b5a001c00100060ec400a8a808007000c0e28001000a2a02001c24b048e00540008031111a1f9c00382cd1f66) (ReplayFast.packedGroup 0 0x1800b000617ec1268007053a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34649 : (runProg 6 (evenMask 217) (s34649,get4 s34649 0) p34649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h68 h82 h84 h86 h88 h102 h104 h106 h108 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34649 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7126,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4614 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,(R (R Z5724 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2670 u20 20),Z6487,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3694,Z7475,(R u65 Z225 65)⟩,⟨Z1141,Z4862,Z1141,Z1141⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5830,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u49 Z2927 49),Z6626,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7732,(R u65 Z449 65)⟩,⟨Z1387,(R Z5054 u120 120),Z1387,Z1387⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6027 u68 68),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3119,(R Z6807 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6960,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7161,(R u65 Z29 65)⟩,⟨Z810,(R Z4700 u120 120),Z810,Z810⟩,⟨Z1834,(R (R Z5755 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2724,Z6520,Z2724,Z2724⟩⟩,⟨⟨(R Z273 u38 38),Z3747,Z7586,(R Z273 u38 38)⟩,⟨(R u88 Z1216 88),Z4894,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5867 u120 120),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u26 Z2980 26),Z6695,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4014 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2327,Z6071,Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6830 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,Z4356,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5600,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6997,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7333,(R u65 Z66 65)⟩,⟨(R u84 Z951 84),Z4738,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1919 u102 102),(R Z5783 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2774 u38 38),Z6555,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3795,Z7639,(R u15 Z318 15)⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R u106 Z2180 106),(R Z5955 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3035 63),(R Z6718 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4080,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1479,Z1479⟩,⟨(R (R Z2369 u38 38) u42 42),Z6110,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3212,(R Z6881 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z723,(R (R Z4478 u38 38) u102 102),Z723,Z723⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6348,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7423,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R Z4797 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z5806 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3854,Z7684,(R u40 Z368 40)⟩,⟨(R u26 Z1311 26),(R (R Z5023 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2225 108),(R Z5994 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3095 u44 44),(R Z6740 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4146,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u26 Z1505 26),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2401,Z6139,Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6921,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4574,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1753 106),(R (R Z5678 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2606 49),Z6443,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3433,Z7106,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7133,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4634,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z5731,Z1814,Z1814⟩,⟨(R u84 Z2682 84),Z6492,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7485,(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R (R Z4868 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,Z5837,Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6660,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3927,Z7768,Z459⟩,⟨Z1392,(R Z5078 u86 86),Z1392,Z1392⟩,⟨(R u108 Z2288 108),Z6032,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3137 63),(R Z6816 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z680,(R Z4292 u86 86),Z680,Z680⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5389 u38 38) u86 86) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6252,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6971,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,Z7170,(R u65 Z34 65)⟩,⟨(R u26 (R u18 Z881 18) 26),(R Z4710 u120 120),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u108 Z1852 108),(R (R Z5759 u38 38) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2733 113),Z6527,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3759,Z7596,(R Z295 u102 102)⟩,⟨(R u26 Z1236 26),Z4900,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u106 Z2168 106),Z5878,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),Z6702,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4032,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1428 84),Z5146,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,Z6087,Z2339,Z2339⟩,⟨Z3189,(R Z6838 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z709,Z4424,Z709,Z709⟩,⟨(R Z1628 u24 24),(R (R Z5608 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2535 113),Z6316,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z7032,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7350,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4747,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1977,(R Z5787 u120 120),Z1977,Z1977⟩,⟨(R Z2779 u38 38),Z6560,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z7643,(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z4998,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2189,(R Z5960 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6722 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,Z4098,Z567,Z567⟩,⟨Z1490,Z5181,Z1490,Z1490⟩,⟨(R (R Z2374 u38 38) u42 42),Z6121,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3218,Z6886,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5653,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6410,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,Z7074,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3651,Z7432,(R Z162 u20 20)⟩,⟨(R u18 Z1081 18),(R (R Z4829 u38 38) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2029,(R (R Z5810 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6596,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3862,Z7694,Z406⟩,⟨Z1356,(R (R Z5027 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6000 u68 68),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6747 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z618,Z4174,Z618,Z618⟩,⟨Z1509,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6155,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z6929,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4588,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5709,Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z6448,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7137,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4648,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1819 40),Z5745,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u84 Z2693 84),Z6498,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z244,Z3719,Z7568,Z244⟩,⟨(R u88 Z1162 88),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z5856,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),Z6667,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3998,Z7804,(R Z481 u42 42)⟩,⟨(R u26 Z1397 26),(R Z5087 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2301,Z6056,Z2301,Z2301⟩,⟨(R u127 Z3151 127),(R Z6820 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4300 u86 86),Z690,Z690⟩,⟨(R (R Z1552 u86 86) u90 90),Z5465,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2521 49),Z6272,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3264,Z6978,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3572,Z7296,(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,Z4720,Z935,Z935⟩,⟨(R Z1892 u38 38),(R Z5765 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3765,Z7611,(R (R Z299 u86 86) u102 102)⟩,⟨Z1247,Z4917,Z1247,Z1247⟩,⟨(R u106 Z2172 106),Z5915,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),Z6707,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4040 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,Z5153,Z1439,Z1439⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3196,(R Z6847 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4448,Z715,Z715⟩,⟨(R u88 Z1643 88),Z5616,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2540 113),Z6336,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),Z7036,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7368,(R u1 Z92 1)⟩,⟨Z1025,Z4763,Z1025,Z1025⟩,⟨(R u40 Z1984 40),(R (R Z5792 u38 38) u102 102),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6567,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7651,(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5008,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2212 u44 44),(R Z5978 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z6730 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),Z4116,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1496,(R Z5190 u120 120),Z1496,Z1496⟩,⟨(R u106 Z2380 106),Z6126,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3223,Z6891,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z735 15),Z4524,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5663 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z6416,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7081,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z194,Z3666,Z7441,Z194⟩,⟨Z1085,(R (R Z4850 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u40 Z2038 40),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2870,Z6608,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3868,Z7709,(R u1 Z424 1)⟩,⟨Z1369,Z5034,Z1369,Z1369⟩,⟨(R u108 Z2273 108),(R Z6016 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3108,(R Z6778 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6160,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6935,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4598 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1786,Z5715,Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z6459,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7116,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7148,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4688,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1825 40),Z5749,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2707 49),Z6504,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3742,Z7577,Z261⟩,⟨Z1171,Z4881,Z1171,Z1171⟩,⟨(R u106 Z2115 106),(R Z5863 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨Z496,Z4006,Z7850,Z496⟩,⟨Z1404,Z5128,Z1404,Z1404⟩,⟨Z2313,Z6063,Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R Z6826 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4310 u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5479 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6288,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6982,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7322,(R u1 Z42 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4728 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1897,Z5779,Z1897,Z1897⟩,⟨Z2757,Z6539,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z309 15),Z3773,Z7631,(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),Z4980,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5942,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3019 63),Z6712,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4060 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1468,(R (R Z5157 u38 38) u102 102),Z1468,Z1468⟩,⟨Z2351,Z6099,Z2351,Z2351⟩,⟨Z3201,(R Z6862 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z719,(R Z4460 u120 120),Z719,Z719⟩,⟨(R u88 Z1647 88),(R (R Z5621 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2544 49),Z6343,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7415,(R u1 Z104 1)⟩,⟨Z1063,(R Z4786 u86 86),Z1063,Z1063⟩,⟨Z2015,(R (R Z5802 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3832,Z7663,Z353⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5013,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u108 Z2218 108),(R Z5988 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,(R Z6736 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4128 u86 86),Z594,Z594⟩,⟨(R u26 Z1501 26),(R Z5323 u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u106 Z2387 106),Z6132,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3227,Z6900,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4554 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),Z5671,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2595 49),Z6436,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3689,Z7451,(R u1 Z211 1)⟩,⟨(R u18 Z1095 18),(R Z4856 u120 120),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u40 Z2048 40),Z5824,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2912,Z6619,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7728,(R u65 Z440 65)⟩,⟨Z1377,Z5050,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6022 u68 68),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6790 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4264 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R (R Z5379 u86 86) u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2477 u44 44),Z6166,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z6943,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4608 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,(R (R Z5720 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2645,Z6471,Z2645,Z2645⟩,⟨Z3463,Z7120,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7127,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4615 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1809,Z5728,Z1809,Z1809⟩,⟨(R Z2671 u20 20),Z6488,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3696,Z7478,(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),Z4863,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5833,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u49 Z2929 49),Z6627,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7738,(R u65 Z450 65)⟩,⟨Z1388,(R Z5055 u120 120),Z1388,Z1388⟩,⟨(R u108 Z2285 108),(R Z6028 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3124,(R Z6808 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z669,(R (R (R Z4279 u38 38) u86 86) u102 102),Z669,Z669⟩,⟨Z1536,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z6244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z6968,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z7162,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1837 40),(R (R Z5756 u38 38) u102 102),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2727 113),Z6522,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3749,Z7587,Z275⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4897,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5869 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u26 Z2983 26),Z6696,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z512,(R (R Z4016 u38 38) u102 102),Z512,Z512⟩,⟨(R u84 Z1425 84),(R (R Z5139 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨Z3175,(R Z6835 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z705,(R Z4360 u120 120),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5604,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6301,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z6998,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7341,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z4740,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1920 u102 102),Z5784,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2776 u38 38),Z6556,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,Z7640,(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z4988 u120 120),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u106 Z2181 106),(R Z5956 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3037 63),(R Z6719 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4084,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R (R Z5163 u38 38) u102 102),Z1480,Z1480⟩,⟨(R (R Z2370 u38 38) u42 42),Z6112,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3214,(R Z6882 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6402,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z7071,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7424,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R (R Z4804 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5807 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6592,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3858,Z7685,(R u88 Z382 88)⟩,⟨Z1341,(R (R Z5024 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2229,(R Z5995 u68 68),Z2229,Z2229⟩,⟨(R Z3096 u44 44),(R Z6744 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4154 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u26 Z1506 26),(R Z5359 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6140,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6922,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4576,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1758 106),(R (R Z5679 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2609 49),Z6444,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3496,Z7134,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨(R u84 Z2683 84),Z6494,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7486,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R Z4870 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6662,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3980,Z7784,(R u26 Z462 26)⟩,⟨Z1393,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1393,Z1393⟩,⟨(R u108 Z2293 108),Z6040,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3138 63),(R Z6817 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z686,(R Z4294 u86 86),Z686,Z686⟩,⟨(R Z1549 u90 90),(R Z5408 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6256,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z6972,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z7171,Z35⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z4712 u120 120),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u108 Z1858 108),(R (R Z5760 u38 38) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2738 113),Z6528,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3760,Z7602,(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1239 26),(R Z4901 u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u106 Z2169 106),Z5882,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2997 106),Z6703,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4034,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),Z5147,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨Z3191,(R Z6839 u68 68),Z3191,Z3191⟩⟩,⟨⟨Z711,Z4426,Z711,Z711⟩,⟨Z1629,Z5613,Z1629,Z1629⟩,⟨(R u113 Z2536 113),Z6319,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z7033,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7351,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4749,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 Z1978 40),Z5788,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6562,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3811,Z7648,(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5002,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2203,(R Z5968 u68 68),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6727 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,Z4100,Z576,Z576⟩,⟨Z1491,(R Z5184 u120 120),Z1491,Z1491⟩,⟨(R u106 Z2375 106),Z6122,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,Z6888,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),Z4512,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5654 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6411,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,Z7433,(R Z164 u20 20)⟩,⟨(R u18 Z1082 18),Z4836,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 Z2035 40),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2855 u120 120),Z6598,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,Z7695,(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5028 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6007 u68 68),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3101,(R Z6766 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1511 26),(R Z5369 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6156,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z6930,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4590 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5712,Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z6455,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7112,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7141,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4676,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,Z5746,Z1821,Z1821⟩,⟨(R Z2694 u120 120),Z6499,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z247,Z3722,Z7574,Z247⟩,⟨(R u88 Z1165 88),(R (R Z4874 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),(R Z5857 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),Z6668,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z486,Z4000,Z7817,Z486⟩,⟨(R u26 Z1398 26),Z5092,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,Z6059,Z2302,Z2302⟩,⟨(R u127 Z3152 127),(R Z6821 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R (R Z4302 u86 86) u120 120),Z691,Z691⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6280,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3265 63),Z6979,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7305,(R u1 Z39 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4722 u120 120),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1893 u38 38),Z5774,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6534,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3767,Z7628,Z300⟩,⟨(R Z1261 u17 17),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5918,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3008 106),Z6708,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4046,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),(R Z5154 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨Z3197,(R Z6850 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z716,Z4452,Z716,Z716⟩,⟨Z1644,(R (R Z5617 u38 38) u102 102),Z1644,Z1644⟩,⟨Z2541,Z6338,Z2541,Z2541⟩,⟨(R Z3316 u120 120),Z7055,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7397,(R u1 Z100 1)⟩,⟨Z1038,Z4764,Z1038,Z1038⟩,⟨Z1989,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1989,Z1989⟩,⟨(R (R Z2804 u86 86) u102 102),Z6568,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,Z7656,(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5009 u120 120),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2214 u44 44),(R Z5980 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z6732 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4118,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1497,(R Z5191 u120 120),Z1497,Z1497⟩,⟨(R u106 Z2381 106),Z6128,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3224,Z6897,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z737 15),(R Z4544 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6418,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3668,Z7442,(R u1 Z200 1)⟩,⟨Z1086,Z4851,Z1086,Z1086⟩,⟨(R u40 Z2039 40),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2871 40),Z6615,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7711,(R u1 Z426 1)⟩,⟨Z1370,Z5035,Z1370,Z1370⟩,⟨(R u108 Z2274 108),(R Z6018 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3109 108),(R Z6781 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R Z5374 u86 86),Z1515,Z1515⟩,⟨Z2454,Z6162,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6936,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4600 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1787,Z5716,Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7117,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7150,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4692,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,(R Z5750 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2712 49),Z6511,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3743,Z7578,(R Z269 u38 38)⟩,⟨Z1181,Z4889,Z1181,Z1181⟩,⟨(R u106 Z2116 106),Z5864,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u26 Z2969 26),Z6690,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u106 Z498 106),Z4008,Z7851,(R u106 Z498 106)⟩,⟨(R u26 Z1406 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2314,Z6064,Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R Z6827 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4312 u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5503 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6290,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6989,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3593,Z7330,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z948 84),Z4730,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z5780 u120 120),Z1911,Z1911⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z314 15),Z3774,Z7632,(R u15 Z314 15)⟩,⟨(R Z1283 u90 90),Z4981,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5946,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6713 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4072,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R (R Z5159 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2352,Z6100,Z2352,Z2352⟩,⟨Z3208,(R Z6870 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z720,Z4466,Z720,Z720⟩,⟨(R u88 Z1649 88),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6344,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3320,Z7066,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7417,(R u65 Z126 65)⟩,⟨Z1064,(R Z4788 u86 86),Z1064,Z1064⟩,⟨Z2016,(R (R Z5803 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3843,Z7665,Z354⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5017,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u108 Z2219 108),(R Z5990 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),(R Z6737 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4138,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1502,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1502,Z1502⟩,⟨Z2390,Z6134,Z2390,Z2390⟩,⟨Z3228,Z6917,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4556 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R Z5675 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2596 49),Z6438,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,Z7099,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3690,Z7457,(R u1 Z212 1)⟩,⟨Z1096,Z4857,Z1096,Z1096⟩,⟨(R u40 Z2049 40),Z5827,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7729,(R u65 Z441 65)⟩,⟨Z1381,(R Z5051 u120 120),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6023 u68 68),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6791 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4266 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z5381 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u108 Z2492 108),Z6167,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3252 127),Z6944,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5721 u38 38) u102 102),Z1797,Z1797⟩,⟨Z2647,Z6480,Z2647,Z2647⟩,⟨Z3464,Z7122,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7128,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z4616 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,(R Z5729 u120 120),Z1812,Z1812⟩,⟨(R Z2672 u20 20),Z6490,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7483,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z4864,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5834,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3903,Z7766,(R u65 Z452 65)⟩,⟨Z1389,(R Z5076 u86 86),Z1389,Z1389⟩,⟨(R u108 Z2286 108),Z6030,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3127 63),(R Z6809 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R (R (R Z4280 u38 38) u86 86) u102 102),Z671,Z671⟩,⟨Z1542,(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6969,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7168,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1846 108),(R (R Z5757 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2731 113),Z6523,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3756,Z7588,Z284⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4898 u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5870 u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2986 u42 42),Z6699,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),Z4018,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1426,Z5144,Z1426,Z1426⟩,⟨Z2330,Z6079,Z2330,Z2330⟩,⟨Z3177,(R Z6836 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨Z1606,(R Z5605 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6311,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z6999,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7342,(R u65 Z70 65)⟩,⟨Z969,(R (R Z4742 u38 38) u102 102),Z969,Z969⟩,⟨(R Z1922 u102 102),Z5785,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2777 u38 38),Z6558,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,Z7641,(R u79 Z328 79)⟩,⟨(R u26 Z1291 26),Z4989,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2182 106),(R Z5958 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),(R Z6720 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,(R (R Z4086 u38 38) u102 102),Z562,Z562⟩,⟨Z1481,(R (R Z5164 u38 38) u102 102),Z1481,Z1481⟩,⟨(R Z2372 u38 38),Z6118,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3216,(R Z6883 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z727 15),(R Z4502 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6406,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3327,Z7072,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3647,Z7425,(R Z139 u68 68)⟩,⟨(R Z1074 u86 86),Z4827,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R (R Z5808 u38 38) u102 102) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7687,(R u88 Z393 88)⟩,⟨Z1343,(R (R Z5025 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2235,(R Z5996 u68 68),Z2235,Z2235⟩,⟨(R Z3097 u44 44),(R Z6745 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4156 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1507 26),(R Z5362 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6147,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6923,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4578 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1761 u102 102),(R Z5702 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7135,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z4638 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,Z5743,Z1817,Z1817⟩,⟨(R u84 Z2688 84),Z6495,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7488,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R (R Z4871 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),(R Z5854 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),Z6663,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,(R Z3986 u86 86),Z7793,Z470⟩,⟨Z1394,(R Z5083 u86 86),Z1394,Z1394⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R u63 Z3139 63),(R Z6818 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,(R Z4296 u86 86),Z688,Z688⟩,⟨(R Z1550 u86 86),(R Z5411 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2516 49),Z6260,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3261 127),Z6973,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7172,(R u1 Z36 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4716,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5763,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2739 113),Z6530,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3762,Z7604,(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1241 26),Z4910,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u106 Z2170 106),Z5890,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3002,Z6704,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z524 15),Z4036,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1437 84),(R (R Z5148 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨Z3194,(R Z6845 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z712,Z4432,Z712,Z712⟩,⟨(R Z1630 u24 24),(R Z5614 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),Z6320,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z7034,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z7352,(R u1 Z90 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4757,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 Z1980 40),(R (R Z5790 u38 38) u102 102),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6563,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7649,(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5003 u38 38) u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2204,(R Z5970 u68 68),Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6728 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R Z4110 u120 120),Z579,Z579⟩,⟨Z1494,Z5185,Z1494,Z1494⟩,⟨Z2377,Z6124,Z2377,Z2377⟩,⟨Z3221,Z6889,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4518 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6412,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,Z7079,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3663,Z7434,(R Z165 u20 20)⟩,⟨(R u18 Z1083 18),(R (R Z4840 u38 38) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 Z2036 40),(R (R Z5812 u38 38) u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2862 40),Z6599,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,Z7696,(R u1 Z415 1)⟩,⟨Z1364,Z5032,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6008 u68 68),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6767 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4178 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),(R (R Z5370 u86 86) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6158,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z6931,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4591 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z5713,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z6456,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3454,Z7114,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7142,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4680,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1822,(R Z5747 u120 120),Z1822,Z1822⟩,⟨Z2700,Z6500,Z2700,Z2700⟩⟩,⟨⟨Z250,Z3724,Z7575,Z250⟩,⟨Z1167,(R (R Z4875 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2109,Z5858,Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4002,Z7842,(R u106 Z489 106)⟩,⟨Z1400,Z5117,Z1400,Z1400⟩,⟨Z2303,Z6060,Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R Z6823 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R Z4306 u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5477 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6284,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6980,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7320,(R u1 Z40 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4724 u120 120),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1894 u38 38),Z5775,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6535,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z302 15),Z3769,Z7629,(R u15 Z302 15)⟩,⟨Z1273,(R (R Z4949 u86 86) u120 120),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5922,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3013 u90 90),Z6710,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4048,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u90 90),Z5155,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨Z3199,(R Z6853 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z717,Z4456,Z717,Z717⟩,⟨Z1645,(R (R Z5619 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2542 49),Z6339,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7411,(R u1 Z101 1)⟩,⟨(R Z1046 u17 17),Z4766,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1990,(R (R Z5794 u38 38) u102 102),Z1990,Z1990⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6572,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7657,(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5010,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2215,(R Z5984 u68 68),Z2215,Z2215⟩,⟨Z3073,(R Z6733 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R Z590 u44 44),Z4120,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R Z5317 u86 86),Z1499,Z1499⟩,⟨Z2384,Z6130,Z2384,Z2384⟩,⟨Z3225,Z6898,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z739 15),Z4548,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5668,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2593 u82 82),Z6420,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,Z7096,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3670,Z7443,(R u1 Z201 1)⟩,⟨(R u18 Z1093 18),Z4853,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u40 Z2040 40),(R (R Z5816 u38 38) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2873 40),Z6616,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7720,(R u65 Z434 65)⟩,⟨Z1371,Z5042,Z1371,Z1371⟩,⟨(R u108 Z2276 108),(R Z6019 u68 68),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3110,(R Z6782 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5377 u86 86),Z1516,Z1516⟩,⟨(R u40 Z2468 40),Z6163,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3249 127),Z6937,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4606 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,(R (R Z5717 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6462,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7118,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7151,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1830 40),(R Z5751 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2717 49),Z6512,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3745,Z7584,(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4892,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨(R u26 Z2972 26),Z6691,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u106 Z500 106),Z4010,Z7852,(R u106 Z500 106)⟩,⟨(R u26 Z1407 26),Z5134,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2321,Z6066,Z2321,Z2321⟩,⟨(R u127 Z3164 127),(R Z6828 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,Z4320,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5589 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6291,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6990,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7331,(R u1 Z44 1)⟩,⟨(R u84 Z949 84),Z4732,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1912,Z5781,Z1912,Z1912⟩,⟨Z2766,Z6547,Z2766,Z2766⟩⟩,⟨⟨(R u15 Z315 15),Z3793,Z7633,(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),(R (R Z4982 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5947,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6715 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4074,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R Z5160 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨Z3210,(R Z6871 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z721,Z4468,Z721,Z721⟩,⟨(R u88 Z1650 88),(R (R Z5623 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),Z6346,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z7067,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7419,(R u65 Z127 65)⟩,⟨Z1065,(R Z4789 u86 86),Z1065,Z1065⟩,⟨Z2019,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2019,Z2019⟩,⟨(R u63 Z2820 63),Z6586,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z364,Z3847,Z7682,Z364⟩,⟨(R u26 Z1307 26),(R Z5018 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2223 108),(R Z5991 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R Z6738 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z601 108),Z4140,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1503,(R (R Z5349 u86 86) u120 120),Z1503,Z1503⟩,⟨(R u106 Z2393 106),Z6136,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3229,Z6919,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),Z4560,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5676 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3691,Z7459,(R u1 Z213 1)⟩,⟨(R Z1100 u24 24),(R (R Z4859 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2050 40),Z5828,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2921 49),Z6623,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7730,(R u65 Z446 65)⟩,⟨Z1382,Z5052,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6024 u68 68),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6792 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4268 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1520,Z1520⟩,⟨(R u108 Z2499 108),Z6168,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3253 127),Z6945,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4611 u38 38) u102 102) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R (R (R Z5722 u38 38) u102 102) u120 120),Z1798,Z1798⟩,⟨Z2664,Z6482,Z2664,Z2664⟩,⟨Z3465,Z7124,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7129,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4618 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,Z5730,Z1813,Z1813⟩,⟨(R Z2673 u20 20),Z6491,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7484,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z4865 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R Z5835 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,(R Z3911 u86 86),Z7767,Z455⟩,⟨Z1390,(R Z5077 u86 86),Z1390,Z1390⟩,⟨(R u108 Z2287 108),Z6031,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),(R Z6815 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,(R Z4290 u86 86),Z678,Z678⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5388 u38 38) u86 86) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2512 49),Z6248,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3258 127),Z6970,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7169,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1847,(R (R (R Z5758 u38 38) u102 102) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6524,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3758,Z7594,(R Z294 u86 86)⟩,⟨Z1235,Z4899,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5872 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2992,Z6700,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z517 15),Z4020,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1427,(R Z5145 u120 120),Z1427,Z1427⟩,⟨Z2338,Z6080,Z2338,Z2338⟩,⟨Z3183,(R Z6837 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z708,Z4422,Z708,Z708⟩,⟨(R Z1627 u24 24),Z5606,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),Z6312,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z7007,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3615,Z7343,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4745,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1923,(R Z5786 u120 120),Z1923,Z1923⟩,⟨(R Z2778 u38 38),Z6559,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3803,Z7642,(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),(R (R Z4993 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2187 106),(R Z5959 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),(R Z6721 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,(R (R Z4088 u38 38) u102 102),Z565,Z565⟩,⟨Z1482,Z5167,Z1482,Z1482⟩,⟨(R (R Z2373 u38 38) u42 42),Z6120,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3217,Z6885,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4506,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5650 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6407,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3649,Z7430,Z159⟩,⟨Z1075,Z4828,Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5809 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3861,Z7688,(R (R Z401 u68 68) u104 104)⟩,⟨Z1355,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1355,Z1355⟩,⟨Z2241,(R Z5998 u68 68),Z2241,Z2241⟩,⟨Z3099,(R Z6746 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R Z612 u68 68),Z4172,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1508,(R Z5363 u86 86),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6148,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z6924,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4580 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5708 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6447,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3439,Z7109,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7136,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4640 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R Z5744 u120 120),Z1818,Z1818⟩,⟨(R u84 Z2689 84),Z6496,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7567,(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R Z4872 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),Z6664,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z3988 u86 86),Z7795,(R u26 Z471 26)⟩,⟨(R u26 Z1395 26),(R Z5084 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2300,Z6052,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6819 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R Z4298 u86 86),Z689,Z689⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5464 u38 38) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6974,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,Z7295,(R u1 Z37 1)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6531,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3763,Z7610,(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1242 26),(R (R Z4912 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u106 Z2171 106),Z5914,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3003 106),Z6706,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4038 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1438 84),Z5152,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨Z3195,(R Z6846 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z714,(R (R Z4434 u38 38) u102 102),Z714,Z714⟩,⟨(R Z1631 u24 24),Z5615,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),Z6328,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z7035,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7361,(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4759 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u40 Z1983 40),(R (R Z5791 u38 38) u102 102),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6566,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,Z7650,(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),Z5004,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2210 u44 44),(R Z5972 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6729 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z582,(R Z4112 u120 120),Z582,Z582⟩,⟨Z1495,Z5189,Z1495,Z1495⟩,⟨Z2378,Z6125,Z2378,Z2378⟩,⟨Z3222,Z6890,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4520 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5660 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6414,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7080,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3665,Z7438,(R Z167 u20 20)⟩,⟨Z1084,Z4843,Z1084,Z1084⟩,⟨(R u40 Z2037 40),(R (R Z5813 u38 38) u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2865 40),Z6600,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3866,Z7702,(R u1 Z421 1)⟩,⟨Z1366,(R Z5033 u120 120),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6015 u68 68),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6768 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4180 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),(R Z5372 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z6934,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4592 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1785,(R Z5714 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z6458,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7115,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7144,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4684 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1824 40),Z5748,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2706 49),Z6503,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z255,Z3739,Z7576,Z255⟩,⟨Z1168,Z4878,Z1168,Z1168⟩,⟨(R u106 Z2110 106),(R Z5861 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2958 113),Z6671,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4004,Z7849,(R u106 Z492 106)⟩,⟨Z1401,(R (R Z5118 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2304,Z6062,Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R Z6825 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R Z4308 u86 86),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6287,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6981,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3589,Z7321,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4726 u120 120),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1896 u38 38),(R Z5776 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6536,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z7630,(R u15 Z308 15)⟩,⟨Z1274,(R (R Z4957 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5930,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3018,Z6711,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),(R Z4058 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,Z5156,Z1447,Z1447⟩,⟨Z2348,Z6098,Z2348,Z2348⟩,⟨Z3200,(R Z6855 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z718,(R Z4458 u120 120),Z718,Z718⟩,⟨(R u88 Z1646 88),(R (R Z5620 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2543 49),Z6340,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z7412,(R u1 Z103 1)⟩,⟨(R Z1048 u17 17),Z4767,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2003,(R (R Z5795 u38 38) u102 102),Z2003,Z2003⟩,⟨Z2806,Z6578,Z2806,Z2806⟩⟩,⟨⟨Z349,Z3830,Z7658,Z349⟩,⟨(R u26 Z1304 26),(R (R Z5012 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2217 108),(R Z5986 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,(R Z6735 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z591 u44 44),(R Z4126 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1500,Z1500⟩,⟨(R u106 Z2386 106),Z6131,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3226,Z6899,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),Z4550,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5669 u120 120),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨Z3378,Z7097,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3686,Z7450,(R u1 Z206 1)⟩,⟨(R u18 Z1094 18),Z4855,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u40 Z2047 40),Z5823,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2881 u24 24),Z6618,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7727,(R u65 Z437 65)⟩,⟨Z1375,Z5047,Z1375,Z1375⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6020 u68 68),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6783 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),(R Z5378 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u40 Z2469 40),Z6164,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3250 127),Z6942,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,(R (R Z4607 u38 38) u102 102),Z758,Z758⟩,⟨Z1789,(R (R Z5719 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,Z7119,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,Z7159,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R Z4698 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1831 40),(R (R Z5753 u38 38) u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2719 49),Z6519,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3746,Z7585,(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4893,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,(R Z5866 u120 120),Z2135,Z2135⟩,⟨(R u26 Z2978 26),Z6692,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u106 Z503 106),Z4012,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u26 Z1410 26),(R Z5135 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2326,Z6068,Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6829 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,(R (R Z4334 u38 38) u102 102),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5598,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z6991,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3595,Z7332,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z950 84),Z4733,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1918 u102 102),Z5782,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z317 15),Z3794,Z7634,(R u15 Z317 15)⟩,⟨(R Z1286 u90 90),Z4983,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2179 106),Z5951,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),(R Z6716 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4078,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R (R Z5161 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2364,Z6108,Z2364,Z2364⟩,⟨Z3211,(R Z6880 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z722,Z4470,Z722,Z722⟩,⟨Z1655,Z5628,Z1655,Z1655⟩,⟨(R u49 Z2547 49),Z6347,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7069,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7422,(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,(R (R Z5805 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6587,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3849,Z7683,(R u40 Z366 40)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5021 u38 38) u102 102),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u108 Z2224 108),(R Z5992 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6739 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z603,Z4142,Z603,Z603⟩,⟨Z1504,(R Z5353 u86 86),Z1504,Z1504⟩,⟨(R Z2398 u102 102),Z6138,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),Z6920,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4568,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2598 49),Z6442,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7105,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3692,Z7467,(R u65 Z221 65)⟩,⟨Z1129,Z4860,Z1129,Z1129⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5829 u120 120),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u49 Z2926 49),Z6624,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7731,(R u65 Z447 65)⟩,⟨Z1383,Z5053,Z1383,Z1383⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6026 u68 68),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6806 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1529,Z1529⟩,⟨(R Z2504 u104 104),Z6236,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),Z6959,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,(R (R Z5723 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2668,Z6484,Z2668,Z2668⟩,⟨Z3467,Z7125,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34649 ok34649)
