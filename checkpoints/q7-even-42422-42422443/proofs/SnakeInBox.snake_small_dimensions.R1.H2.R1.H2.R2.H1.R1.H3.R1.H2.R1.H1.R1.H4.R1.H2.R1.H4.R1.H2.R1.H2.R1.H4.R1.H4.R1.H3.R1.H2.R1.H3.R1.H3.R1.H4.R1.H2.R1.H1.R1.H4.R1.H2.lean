import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620399128600) (lf 8707908141265799938108) (lf 57349)) (node (lf 160535408844834) (lf 981868289167409176) (lf 160535408844834) (lf 160535408844834)) (node (lf 6241804309) (lf 111063492804616) (lf 6241804309) (lf 6241804309)) (node (lf 16846315707) (lf 8707610877302113878028) (lf 16846315707) (lf 16846315707))) (node (node (lf 2885902347) (lf 13691543616) (lf 2885902347) (lf 2885902347)) (node (lf 1466517) (lf 109963377033262) (lf 1466517) (lf 1466517)) (node (lf 14832853149) (lf 990896932522786854) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 6936804515414115024916) (lf 3326211) (lf 3326211))) (node (node (lf 10268876933) (lf 83570400100368) (lf 10268876933) (lf 10268876933)) (node (lf 1423205656265465914) (lf 1135017069474971702) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638257863) (lf 1062968266563772504) (lf 15638257863) (lf 15638257863)) (node (lf 3309881) (lf 990895278289027108) (lf 3309881) (lf 3309881))) (node (node (lf 33537319477269) (lf 900805697581842456) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663051) (lf 113263389507662) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 909828284765110280) (lf 1990771) (lf 1990771)) (node (lf 3252619) (lf 7748479285549995622450) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 963859940924637212) (lf 7748542346939895201862) (lf 1335431)) (node (lf 15570763942) (lf 6863008536317934354460) (lf 15570763942) (lf 15570763942)) (node (lf 119311441748167) (lf 945860934504169484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599005) (lf 8707691942095406694412) (lf 16980599005) (lf 16980599005))) (node (node (lf 9887580933094851559428) (lf 113263120769102) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968320663) (lf 13690732590) (lf 135801968320663) (lf 135801968320663)) (node (lf 14765719712) (lf 972882534818578482) (lf 14765719712) (lf 14765719712)) (node (lf 3424537) (lf 8117450179329202356244) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 117653515911184) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 102262098100282) (lf 516143) (lf 516143)) (node (lf 15638241481) (lf 1044912086343319560) (lf 15638241481) (lf 15638241481)) (node (lf 3293509) (lf 972892974139195428) (lf 3293509) (lf 3293509))) (node (node (lf 121506840682637) (lf 83570400280600) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 1117012567778066522) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980582629) (lf 1044942872669356040) (lf 16980582629) (lf 16980582629)) (node (lf 3383707) (lf 8117414170323392626744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 113262784528430) (lf 2483200005) (lf 2483200005)) (node (lf 15906201741) (lf 927827290380304412) (lf 15906201741) (lf 15906201741)) (node (lf 16711885015) (lf 945860935041040404) (lf 16711885015) (lf 16711885015)) (node (lf 974943) (lf 8560181039900245147660) (lf 974943) (lf 974943))) (node (node (lf 13892706443) (lf 13691805808) (lf 13892706443) (lf 13892706443)) (node (lf 12416639129) (lf 138552156323886) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 846767993437601828) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252200188107210772) (lf 13422297104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 981886980865081402) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 101158828146696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342673) (lf 7969840207837843128358) (lf 3342673) (lf 3342673))) (node (node (lf 778263) (lf 7600896311467144855576) (lf 778263) (lf 778263)) (node (lf 1062962225558880396) (lf 136353133035632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880247) (lf 1062968266563715080) (lf 16577880247) (lf 16577880247)) (node (lf 10939121680) (lf 7969939296925250109496) (lf 10939121680) (lf 10939121680)))) (node (node (node (lf 11208417415) (lf 100066497790006) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 1117004868243882012) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 115461539381284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 972858889278357524) (lf 8658067569) (lf 8658067569))) (node (node (lf 10403094675) (lf 1117012567442522202) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 9150422830154240180278) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 972888583004946506) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 972875381952888868) (lf 3457327) (lf 3457327))) (node (node (lf 3959644171) (lf 13691125776) (lf 3959644171) (lf 3959644171)) (node (lf 118210990497927) (lf 138552156323904) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484301) (lf 846770192460890120) (lf 16980484301) (lf 16980484301)) (node (lf 3318163) (lf 7453331375972059414570) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1117002668952191000) (lf 4362346525) (lf 4362346525)) (node (lf 22549217296) (lf 9298276023513268551766) (lf 22549217296) (lf 22549217296)) (node (lf 17249018089) (lf 828739301008506892) (lf 17249018089) (lf 17249018089)) (node (lf 10939662352) (lf 7748524327043827548220) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 90119) (lf 89620667023388) (lf 8707755023276515573828) (lf 90119)) (node (lf 1368103) (lf 1134990677303492632) (lf 1368103) (lf 1368103)) (node (lf 5973254165) (lf 127556167467016) (lf 5973254165) (lf 5973254165)) (node (lf 9298289549712696230074) (lf 8560054939110678544396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403029131) (lf 117658683621440) (lf 10403029131) (lf 10403029131)) (node (lf 1548437) (lf 100063074762798) (lf 1548437) (lf 1548437)) (node (lf 14832738461) (lf 860290894329774122) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913))) (node (node (lf 3691192343) (lf 837755296490422288) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 7896134305132256542774) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1062977062656868447) (lf 16577781959) (lf 16577781959)) (node (lf 3178813) (lf 972885277557686308) (lf 3178813) (lf 3178813))) (node (node (lf 51131384569869) (lf 8043483061248158040088) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328513094792527882) (lf 136353133691000) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023667) (lf 1044936275599491080) (lf 2023667) (lf 2023667)) (node (lf 3449251) (lf 7453367409167124955186) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 1116999920441557020) (lf 8560280150977884684358) (lf 1597579)) (node (lf 10994520702000933650442) (lf 7896026204447548293148) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311441649815) (lf 1044940126306500620) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050813) (lf 7748479264659274694668) (lf 17249050813) (lf 17249050813))) (node (node (lf 1206980094371930116) (lf 119860190797914) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651826838) (lf 7516717102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 972882535221231672) (lf 843877) (lf 843877)) (node (lf 3277083) (lf 8707754996888236507156) (lf 3277083) (lf 3277083))) (node (node (lf 31337759301653) (lf 138546786975760) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705601592) (lf 109963645943866) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 828743699054886920) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 1044953867785797668) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939732) (lf 819738699360550936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 121509793849541) (lf 1135043458961997944) (lf 121509793849541) (lf 121509793849541)) (node (lf 138555110080740) (lf 990900775847247880) (lf 138555110080740) (lf 138555110080740)) (node (lf 3506559) (lf 7748515317645549535288) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221601413) (lf 136350381572142) (lf 13221601413) (lf 13221601413)) (node (lf 129754989936780) (lf 1116978477548437532) (lf 129754989936780) (lf 129754989936780)) (node (lf 136903762043033) (lf 1044916484390510612) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105591) (lf 8707809035685718540300) (lf 2105591) (lf 2105591))) (node (node (lf 1140973581) (lf 963883583041880142) (lf 1140973581) (lf 1140973581)) (node (lf 136901614297241) (lf 1117010363385823278) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 990899682979577924) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1062940778772611108) (lf 3326245) (lf 3326245))) (node (node (lf 119309428007061) (lf 7516717072) (lf 119309428007061) (lf 119309428007061)) (node (lf 1026932878649893058) (lf 13691846720) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429788193594314408036) (lf 111055640756232) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539285) (lf 8707745999584586399782) (lf 3539285) (lf 3539285))) (node (node (lf 1319055) (lf 112160387104792) (lf 1319055) (lf 1319055)) (node (lf 5302214727) (lf 963883577471844430) (lf 5302214727) (lf 5302214727)) (node (lf 9150697582724241866934) (lf 666609713080860684) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 102265520603152) (lf 8707836081472738623544) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 13745036271623) (lf 107214866481210) (lf 13745036271623) (lf 13745036271623)) (node (lf 12282388627) (lf 927827292662120476) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241098) (lf 127550328922148) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8657969217) (lf 6789149498030877360148) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161207443) (lf 138549404860528) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 927841584031465526) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941733) (lf 1062960575552520266) (lf 1941733) (lf 1941733)) (node (lf 3195187) (lf 891813885987192868) (lf 3195187) (lf 3195187))) (node (node (lf 10537361547) (lf 117655261069328) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 1117005965339246656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 1062942977795899400) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 8560172049193664806954) (lf 3342691) (lf 3342691))) (node (node (lf 10805813401) (lf 981896879154085912) (lf 10805813401) (lf 10805813401)) (node (lf 63228026183699) (lf 12818571300) (lf 63228026183699) (lf 63228026183699)) (node (lf 141303956054201) (lf 909804095509135372) (lf 141303956054201) (lf 141303956054201)) (node (lf 138549404860432) (lf 8707755018878469062716) (lf 138549404860432) (lf 138549404860432))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85766403784732) (lf 7969939303522319876164) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 85766202310684) (lf 12282290311) (lf 12282290311)) (node (lf 1531274456746983444) (lf 860278797688422412) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 68726792364093) (lf 8560090967907697573900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624270987) (lf 10939662400) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 109963645501486) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 945860936517435434) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 7231970434992514236436) (lf 3195149) (lf 3195149))) (node (node (lf 10268893331) (lf 981870486713761808) (lf 10268893331) (lf 10268893331)) (node (lf 1548445) (lf 9298122883533751631926) (lf 1548445) (lf 1548445)) (node (lf 1908841) (lf 801717702841434120) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 972886377069330468) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663781805736280076) (lf 819738698689396760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206509478091) (lf 113263120351310) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 972880879511109640) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 8707755013380910923826) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 102265520603182) (lf 8707836091368343273546) (lf 1089541)) (node (lf 12550758539) (lf 900822190524940316) (lf 12550758539) (lf 12550758539)) (node (lf 1108004270018969750) (lf 105013292859412) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513899808129212) (lf 8707709956493916209164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 112710479093893) (lf 138551888207996) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023607) (lf 117661166649390) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 909832140706365500) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 8707809040083765051412) (lf 3522845) (lf 3522845))) (node (node (lf 31338296188949) (lf 981884780365135888) (lf 31338296188949) (lf 31338296188949)) (node (lf 565315) (lf 981896881435787322) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 945837291111350280) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 1062977062656868388) (lf 3195211) (lf 3195211))) (node (node (lf 270363) (lf 7896026202248525037592) (lf 270363) (lf 270363)) (node (lf 121509793849485) (lf 1135020369486250062) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986896983) (lf 990902974870536200) (lf 7986896983) (lf 7986896983)) (node (lf 10939293760) (lf 8707746009480191049784) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 1006706695) (lf 107214598045750) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 963880281889751068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136903761928345) (lf 105014769303588) (lf 136903761928345) (lf 136903761928345)) (node (lf 2056431) (lf 8707854071681992327180) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 1117005968225271886) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1135026961187029038) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1062957277017636932) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 909820588183601188) (lf 3326247) (lf 3326247))) (node (node (lf 972878684850667668) (lf 117661166649360) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1026932878448541828) (lf 13422690368) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1639378441399517284) (lf 127550328438792) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490135) (lf 8707854085975643488294) (lf 3490135) (lf 3490135))) (node (node (lf 1564827) (lf 83570400428056) (lf 1564827) (lf 1564827)) (node (lf 131405532684431) (lf 9150566958536455831630) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070710259417144) (lf 7305577262904345001996) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 13423370256) (lf 7305793462074738245692) (lf 13423370256) (lf 13423370256)))) (node (node (node (lf 1188963496839159814) (lf 112163273785402) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16308920467) (lf 9150548916650155622428) (lf 16308920467) (lf 16308920467)) (node (lf 1126020317460381850) (lf 860285396503117862) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 8707610881700160389140) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 819738698689216528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 1116992771199598646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 1044950575089516626) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 990893079265738788) (lf 3359031) (lf 3359031))) (node (node (lf 14698111123) (lf 1117012562409111568) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147973) (lf 1117010363385823296) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407344877774) (lf 909824986230177800) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342697) (lf 8117477213021594533930) (lf 3342697) (lf 3342697))) (node (node (lf 303139) (lf 7896134288639582126104) (lf 303139) (lf 303139)) (node (lf 981902380672499858) (lf 105012755791880) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 1044912086343516172) (lf 8389615675) (lf 8389615675)) (node (lf 819744752580083736) (lf 7969939299124273365052) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 1335429) (lf 112161126055964) (lf 8560262135479863541828) (lf 1335429)) (node (lf 1035927981061849222) (lf 981870486713909276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151174) (lf 860290892316508172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672121417788) (lf 7748461250260765179916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7453250302387237781643) (lf 138549404860480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 102262098051118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836769) (lf 860290894866645042) (lf 14832836769) (lf 14832836769)) (node (lf 3490065) (lf 8117414150532183326740) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 102258474074128) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 112162668806202) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098148) (lf 891789696731021320) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3547567) (lf 972888576092618788) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 112160386957336) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416439435) (lf 117661166862422) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 891820483057057800) (lf 16309182643) (lf 16309182643)) (node (lf 3441021) (lf 7305757431078695960632) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630585349) (lf 13423108142) (lf 8707908153360427843666) (lf 4630585349)) (node (lf 1548459) (lf 9150422815860589019164) (lf 1548459) (lf 1548459)) (node (lf 5973401625) (lf 860290892853379092) (lf 5973401625) (lf 5973401625)) (node (lf 1007735) (lf 8117450174931155845132) (lf 1007735) (lf 1007735))) (node (node (lf 1171471) (lf 117661435977814) (lf 1171471) (lf 1171471)) (node (lf 1405189058732695606) (lf 138551887888430) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1892581) (lf 1044940129527726140) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 8707854076080038838292) (lf 3473695) (lf 3473695))) (node (node (lf 31338296188937) (lf 112162668757008) (lf 31338296188937) (lf 31338296188937)) (node (lf 1614019) (lf 927843785336537146) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1062930883167813640) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 7969822193439333613606) (lf 3178833) (lf 3178833))) (node (node (lf 221199) (lf 9297978751853001097240) (lf 221199) (lf 221199)) (node (lf 130305886822541) (lf 1135024767532761174) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 990907372917112840) (lf 16712130791) (lf 16712130791)) (node (lf 89620398407696) (lf 7969903268128231079992) (lf 89620398407696) (lf 89620398407696)))) (node (node (node (lf 2617434119) (lf 927841589735833654) (lf 2617434119) (lf 2617434119)) (node (lf 32439284424723) (lf 1135017067730141212) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978131) (lf 107764957872164) (lf 67626206978131) (lf 67626206978131)) (node (lf 1958079) (lf 828743699055018004) (lf 1958079) (lf 1958079))) (node (node (lf 3422740499) (lf 117658683834454) (lf 3422740499) (lf 3422740499)) (node (lf 33539064422427) (lf 837769590544482358) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 972886383981690950) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 1062942977795899428) (lf 3309867) (lf 3309867))) (node (node (lf 1946378251) (lf 138551887888400) (lf 1946378251) (lf 1946378251)) (node (lf 118211393167559) (lf 117661435084864) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726093) (lf 909818389160312840) (lf 15906726093) (lf 15906726093)) (node (lf 3440987) (lf 7969822195638356869162) (lf 3440987) (lf 3440987))) (node (node (lf 855771900466610318) (lf 927851484602286104) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 130855776862350) (lf 9150566962934502342742) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872528070709319761976) (lf 8707529812508821061644) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 117658683621392) (lf 8117450201319434911804) (lf 117658683621392) (lf 117658683621392)))) (node (node (node (lf 1812045835) (lf 102265521045562) (lf 1812045835) (lf 1812045835)) (node (lf 12416606357) (lf 1134992876326748188) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605853) (lf 891817740720455718) (lf 68725718605853) (lf 68725718605853)) (node (lf 3252619) (lf 8707628896098669903892) (lf 3252619) (lf 3252619))) (node (node (lf 10182728842672787832836) (lf 112160386777104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311931) (lf 963880283634581558) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 990910678095855704) (lf 7986798631) (lf 7986798631)) (node (lf 3522871) (lf 891816085010481188) (lf 3522871) (lf 3522871))) (node (node (lf 8043618171440365453450) (lf 702645107840745496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127556839325892) (lf 1135026961187029056) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584194665) (lf 1062947375842476040) (lf 7584194665) (lf 7584194665)) (node (lf 3342701) (lf 8707908131370195288106) (lf 3342701) (lf 3342701))) (node (node (lf 1368227) (lf 8043744270026546003992) (lf 1368227) (lf 1368227)) (node (lf 6241853523) (lf 105014769303560) (lf 6241853523) (lf 6241853523)) (node (lf 16980599019) (lf 7305658327697637818380) (lf 16980599019) (lf 16980599019)) (node (lf 109964250251288) (lf 8560262131081817030716) (lf 109964250251288) (lf 109964250251288)))))) (node (node (node (node (node (lf 90117) (lf 1116982327987077144) (lf 7969885260326791331908) (lf 90117)) (node (lf 1315106069256880132) (lf 9150566928849641881624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5570600981) (lf 115461539381256) (lf 5570600981) (lf 5570600981)) (node (lf 16846250203) (lf 6789167508031340363788) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033385995) (lf 13691805760) (lf 5033385995) (lf 5033385995)) (node (lf 12685090965) (lf 112162400288814) (lf 12685090965) (lf 12685090965)) (node (lf 139103053766861) (lf 1044940128051331110) (lf 139103053766861) (lf 139103053766861)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 1116976278524854288) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656064114716) (lf 963882482657837110) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257831) (lf 1044956072647655516) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1044938474622779428) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 918820096091324440) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081278475) (lf 117661436018774) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 945857082320945160) (lf 7986896947) (lf 7986896947)) (node (lf 3375481) (lf 8117414167024857743410) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597575) (lf 981874339434151964) (lf 8117477228414757322822) (lf 1597575)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 135804250415315) (lf 972882532268441612) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598973) (lf 7231970430594467725324) (lf 16980598973) (lf 16980598973))) (node (node (lf 1206973497100812292) (lf 113263121031246) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7010591510958326464662) (lf 113254932676654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752254075040) (lf 990896933328093234) (lf 140752254075040) (lf 140752254075040)) (node (lf 3473689) (lf 8560172037099036901396) (lf 3473689) (lf 3473689))) (node (node (lf 7896026202252887867526) (lf 119852807602192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 1116994970222854202) (lf 1564859) (lf 1564859)) (node (lf 16712016073) (lf 1062926485121237000) (lf 16712016073) (lf 16712016073)) (node (lf 3342661) (lf 990907372917112868) (lf 3342661) (lf 3342661))) (node (node (lf 121506572181645) (lf 1116976278525034520) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634004080183119200394) (lf 1135026966287581274) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2072825) (lf 1062957271447273480) (lf 2072825) (lf 2072825)) (node (lf 3408255) (lf 8560136028093227171896) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 117658683621422) (lf 4630683653) (lf 4630683653)) (node (lf 1548429) (lf 963856087936139292) (lf 1548429) (lf 1548429)) (node (lf 14564384921) (lf 972882532805312532) (lf 14564384921) (lf 14564384921)) (node (lf 909407) (lf 8707754992490189996044) (lf 909407) (lf 909407))) (node (node (lf 13892706439) (lf 136353133650040) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 1117005965339246638) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 945863686705791044) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 882796790993436708) (lf 3227941) (lf 3227941))) (node (node (lf 84628054252200188107210760) (lf 13690732560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 9150566947541339553850) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 103358119837704) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 8117414160427787976742) (lf 3375445) (lf 3375445))) (node (node (lf 86441664369572614215221262) (lf 9150422813661565763608) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1062970472097464460) (lf 138552156323952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781975) (lf 1044956066809085960) (lf 16577781975) (lf 16577781975)) (node (lf 13086605328) (lf 8560235107285029503032) (lf 13086605328) (lf 13086605328)))) (node (node (node (lf 13355901063) (lf 1116992774085738550) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 1135019266753396764) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 118760074313764) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 990873288056274964) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013707411) (lf 1135026963804553306) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 9297996782744185028662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 990902981514461258) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 1044932977064558628) (lf 3506479) (lf 3506479))) (node (node (lf 6107389979) (lf 136353133035536) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 963883575726948416) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135037413930598604) (lf 882798990016725000) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3514795) (lf 8117414162626811232298) (lf 3514795) (lf 3514795))) (node (node (lf 2214797329) (lf 1135017067461705752) (lf 2214797329) (lf 2214797329)) (node (lf 22549495824) (lf 1117012562409291866) (lf 22549495824) (lf 22549495824)) (node (lf 17249018073) (lf 846753699786424332) (lf 17249018073) (lf 17249018073)) (node (lf 13087146000) (lf 7969885255928744820796) (lf 13087146000) (lf 13087146000))))) (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 7748542345840383574084) (lf 155655)) (node (lf 30239724199943) (lf 9298275989428408090648) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689621) (lf 129755190755336) (lf 6241689621) (lf 6241689621)) (node (lf 2072701) (lf 6789203536828359393292) (lf 2072701) (lf 2072701))) (node (node (lf 11476770955) (lf 117660831105088) (lf 11476770955) (lf 11476770955)) (node (lf 103366442500244) (lf 1116992771199516718) (lf 103366442500244) (lf 103366442500244)) (node (lf 16980353181) (lf 882810541734133802) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 8117396136133673811988) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 85766202163216) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 9150512902146787754038) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 666609712007053320) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 990899676335603748) (lf 3277117) (lf 3277117))) (node (node (lf 85835946946058649289785356) (lf 702645112269930520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519691862294538) (lf 138552156946556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056435) (lf 1062950674377408520) (lf 2056435) (lf 2056435)) (node (lf 3506553) (lf 7969876243231931924530) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 8707854103567829532742) (lf 1335443)) (node (lf 10994736881380318601250) (lf 9150404801462079504412) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1108004270019068102) (lf 1062926485121654796) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980484317) (lf 7969840193544191967244) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537246859) (lf 13423370352) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 136347495432238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1044940129259290680) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 7748542319452104507412) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301641) (lf 100059853537296) (lf 31337759301641) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 1117002671233892410) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 846758097832804360) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 1062968266563715108) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615939724) (lf 900819991233216536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130305886871749) (lf 963883583645859918) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 1062958370958917640) (lf 2023543) (lf 2023543)) (node (lf 3539327) (lf 7969876246530466807864) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221666949) (lf 138549404860462) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 1134992876326354972) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885001) (lf 1062954525352886292) (lf 16711885001) (lf 16711885001)) (node (lf 2105583) (lf 8560262104693537964044) (lf 2105583) (lf 2105583))) (node (node (lf 1140973577) (lf 981897979403911246) (lf 1140973577) (lf 1140973577)) (node (lf 1515673) (lf 1135024762163740718) (lf 1515673) (lf 1515673)) (node (lf 1990891) (lf 1044942878508122180) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 828755793682972708) (lf 3162407) (lf 3162407))) (node (node (lf 828750302635278484) (lf 136347495432208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 918844288368394372) (lf 113263120072768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429788193594314408036) (lf 115454224138248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 7969885243834116915238) (lf 3359063) (lf 3359063))) (node (node (lf 1564833) (lf 927825091357048856) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 6789068428839538032652) (lf 2039929) (lf 2039929)) (node (lf 10939269136) (lf 8560280143281303289912) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 13745036271621) (lf 109963646361658) (lf 13745036271621) (lf 13745036271621)) (node (lf 16308953267) (lf 9150512887853136592924) (lf 16308953267) (lf 16308953267)) (node (lf 990912328639266970) (lf 129755190755364) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249050873) (lf 6936723450620822208532) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013756563) (lf 1135043458626453624) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 963870381587300406) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 909828284765110308) (lf 3227955) (lf 3227955))) (node (node (lf 12550643867) (lf 1117010363385823248) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 1135020364117164096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 828760191729549320) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 8707746001783609655338) (lf 3211625) (lf 3211625))) (node (node (lf 1319069) (lf 112160387498008) (lf 1319069) (lf 1319069)) (node (lf 120410953375891) (lf 105014501302310) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302006923448) (lf 945832893064970252) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 138551552344080) (lf 7969903270327254335548) (lf 138551552344080) (lf 138551552344080))))) (node (node (node (node (lf 1106053) (lf 107212853215260) (lf 8560235113882099269700) (lf 1106053)) (node (lf 15503646887) (lf 109961632137244) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 8707664920497642422284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11476885643) (lf 13087146048) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 112162668757038) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 972882534281707562) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 7305757411287486660628) (lf 3244301) (lf 3244301))) (node (node (lf 10268893319) (lf 1116978477548142608) (lf 10268893319) (lf 10268893319)) (node (lf 2072765) (lf 1116992771199991862) (lf 2072765) (lf 2072765)) (node (lf 1621357445551800420) (lf 828739301008310280) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440961) (lf 990900775847247908) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663780156267462668) (lf 837753097467314200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113813212455051) (lf 1117005970708299854) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 990895278289027080) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 8707836078174203740210) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 107214866432046) (lf 8560280153176907939914) (lf 872488965)) (node (lf 15772115115) (lf 918836589034422300) (lf 15772115115) (lf 15772115115)) (node (lf 1108003719927611542) (lf 860278798225293332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056891) (lf 7305793435686459179020) (lf 1056891) (lf 1056891))) (node (node (lf 13758472325) (lf 138551888470140) (lf 13758472325) (lf 13758472325)) (node (lf 66524279136281) (lf 119860189937710) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 945860937725395004) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 8560262109091584475156) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 1116992771199516688) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 112162669199418) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 972858889278226440) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 6936777503711955402790) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 8043600154838469885976) (lf 270351) (lf 270351)) (node (lf 130305886871693) (lf 981902380201885782) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896951) (lf 1044946171204288520) (lf 7986896951) (lf 7986896951)) (node (lf 13423370275) (lf 7969885253729721565240) (lf 13423370275) (lf 13423370275)))) (node (node (node (lf 1543577607) (lf 109963377926198) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 981894680399265820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117012018962432152) (lf 105015306240036) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056383) (lf 8707908114877520871436) (lf 2056383) (lf 2056383))) (node (node (lf 1543675923) (lf 1135020366734786638) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 136347495825454) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 1062957271447494724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 972870983906312228) (lf 3162411) (lf 3162411))) (node (node (lf 972878685320454294) (lf 119860189937680) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1630279) (lf 136352864600128) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 129749620129800) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3539287) (lf 6936777505910978658346) (lf 3539287) (lf 3539287))) (node (node (lf 1237135) (lf 1116976278525181976) (lf 1237135) (lf 1237135)) (node (lf 130855776895174) (lf 9298140911126400680014) (lf 130855776895174) (lf 130855776895174)) (node (lf 13872528070710259286072) (lf 7969660049559096819724) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 13691543568) (lf 7453367414664683094076) (lf 13691543568) (lf 13691543568)))) (node (node (node (lf 1188963496839159812) (lf 927843788759089210) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 133602945163411) (lf 9298122869240100470812) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 860288695038050342) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 6789167512429386874900) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 837753097467133968) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1135007169977516086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 1044950569250971730) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 1044936275599491108) (lf 3424567) (lf 3424567))) (node (node (lf 12550627467) (lf 1135026961187029008) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906183) (lf 1135024762163740736) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 972875381952888840) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178861) (lf 8707773023381373927466) (lf 3178861) (lf 3178861))) (node (node (lf 319523) (lf 8043708241229526974488) (lf 319523) (lf 319523)) (node (lf 1089988771729391762) (lf 105013292728328) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332411) (lf 1062926485121433612) (lf 8255332411) (lf 8255332411)) (node (lf 837759151089598488) (lf 8117513251714218213436) (lf 837759151089598488) (lf 837759151089598488))))) (node (node (node (node (lf 1597573) (lf 112160655564828) (lf 8707836088069808390212) (lf 1597573)) (node (lf 1515687) (lf 85769423536156) (lf 1515687) (lf 1515687)) (node (lf 103366625961301253300994070) (lf 882810539720867852) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050138345532) (lf 7969822179145682452492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1155085) (lf 138551552344128) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1116994970222805038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248788641) (lf 846774592856358962) (lf 17248788641) (lf 17248788641)) (node (lf 3277077) (lf 8560136008302017871892) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 4295344144) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 927843783054721082) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 945832893064773640) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 990902974870536228) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 927825091356901400) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206509461643) (lf 1117010368754810966) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980582643) (lf 945863679390810120) (lf 16980582643) (lf 16980582643)) (node (lf 3506557) (lf 7453331383668640809016) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 13423370286) (lf 8560280160873489334360) (lf 1409392645)) (node (lf 1400973) (lf 9297996768450533867548) (lf 1400973) (lf 1400973)) (node (lf 66526426882073) (lf 846758100181942292) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007727) (lf 8560172032700990390284) (lf 1007727) (lf 1007727))) (node (node (lf 3154255887) (lf 119860458971226) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058262908952) (lf 117661435084846) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 1062954528037240892) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 8707908119275567382548) (lf 3490079) (lf 3490079))) (node (node (lf 48932092846089) (lf 981886979388424208) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 9150512904345811009594) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 91262015537160) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 8707691956389057855526) (lf 3211601) (lf 3211601))) (node (node (lf 516123) (lf 837753097870065688) (lf 516123) (lf 516123)) (node (lf 130306960629901) (lf 119860458553434) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712130775) (lf 1062964968028782600) (lf 16712130775) (lf 16712130775)) (node (lf 89620666875920) (lf 8117477220718175928376) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 4765048839) (lf 927848737836482614) (lf 4765048839) (lf 4765048839)) (node (lf 63225878470707) (lf 927853683893977116) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961290) (lf 108864469516324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058960071049406) (lf 846758097832935444) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3422773267) (lf 1135024764781297750) (lf 3422773267) (lf 3422773267)) (node (lf 67624059232299) (lf 900822192269770806) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258149) (lf 1044943978019749958) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 828760191729549348) (lf 3359023) (lf 3359023))) (node (node (lf 3959660571) (lf 113263388508176) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 119860458373184) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127590605) (lf 972868784883023880) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473755) (lf 8117396148228301717546) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 963880281621315608) (lf 1318945) (lf 1318945)) (node (lf 1071970524325265550) (lf 9298140915524447191126) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130793) (lf 747674506507878412) (lf 16712130793) (lf 16712130793)) (node (lf 117660831105040) (lf 8560172059089269456956) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 2885787659) (lf 1116994973108994106) (lf 2885787659) (lf 2885787659)) (node (lf 1515699) (lf 9298275991627431346204) (lf 1515699) (lf 1515699)) (node (lf 8389369885) (lf 909832139229970470) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 6936777493816350752788) (lf 3285391) (lf 3285391))) (node (node (lf 10268876947) (lf 927825091356721168) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 981894682144096310) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 1044953873624399960) (lf 6912794663) (lf 6912794663)) (node (lf 3178809) (lf 909830483788398628) (lf 3178809) (lf 3178809))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258756) (lf 136347495825472) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8657969261) (lf 846777889042399240) (lf 8657969261) (lf 8657969261)) (node (lf 3285391) (lf 6936804531906789441586) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 963853890657894424) (lf 1400995) (lf 1400995)) (node (lf 5973368901) (lf 105015977410568) (lf 5973368901) (lf 5973368901)) (node (lf 16980599003) (lf 7969741114352389636108) (lf 16980599003) (lf 16980599003)) (node (lf 112161126023192) (lf 8707836083671761879100) (lf 112161126023192) (lf 112161126023192)))))) (node (node (node (node (node (lf 155653) (lf 1116999920173121560) (lf 8117459212916736180292) (lf 155653)) (node (lf 1315106069256880132) (lf 9298140881439586730008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241853509) (lf 118760074313736) (lf 6241853509) (lf 6241853509)) (node (lf 16846250171) (lf 6936741460621285212172) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033517067) (lf 113260637044800) (lf 5033517067) (lf 5033517067)) (node (lf 1548473) (lf 963870381587218478) (lf 1548473) (lf 1548473)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 7453313349478921994260) (lf 3178761) (lf 3178761))) (node (node (lf 702645114753925252) (lf 1134990677302771728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1423205656265465884) (lf 1117004869988712502) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040911047) (lf 1062970465587028060) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1062952873400696868) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 7600761203478323494936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519692063694914) (lf 119860459274330) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 972878680487821320) (lf 8255332403) (lf 8255332403)) (node (lf 3408249) (lf 8560136024794692288562) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204363) (lf 89620667564060) (lf 8707773038774536716358) (lf 1204363)) (node (lf 32438747488267) (lf 900819991501651996) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441748119) (lf 990896930777956364) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050861) (lf 7305757406889440149516) (lf 17249050861) (lf 17249050861))) (node (node (lf 1206980094371930122) (lf 117661167542358) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653869361651925158) (lf 117653516058670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17181671584) (lf 1044940128856637490) (lf 17181671584) (lf 17181671584)) (node (lf 3490073) (lf 8707745989688981749780) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 7516569616) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 112163609329722) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 81366276538376) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 1062964968028782628) (lf 3162439) (lf 3162439))) (node (node (lf 6936696433977169445004) (lf 1134990677302951960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058123378647646346) (lf 136352864600176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040037) (lf 909835981346619400) (lf 2040037) (lf 2040037)) (node (lf 3441023) (lf 8707709980683172020280) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 119857706909742) (lf 4630814725) (lf 4630814725)) (node (lf 1941693) (lf 981870486714056732) (lf 1941693) (lf 1941693)) (node (lf 136903762043081) (lf 990896931314827284) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457138689183988937637950) (lf 8560199054298754662412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 113259295359110) (lf 138552156643452) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 981902372551442478) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 972885284470063172) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 972868784883023908) (lf 3260709) (lf 3260709))) (node (node (lf 119307280507029) (lf 117653516058640) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840344261) (lf 1135009369001164858) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930667) (lf 107756703219720) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391829) (lf 8560136018197622521894) (lf 3391829) (lf 3391829))) (node (node (lf 1319067) (lf 9297996766251510611992) (lf 1319067) (lf 1319067)) (node (lf 1062970472097415308) (lf 1135043459230433400) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781943) (lf 1062970465587003400) (lf 16577781943) (lf 16577781943)) (node (lf 100066497314832) (lf 8707809059874974351416) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319406406267060242) (lf 7896134290838605381660) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439131) (lf 120959097602084) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 1044916484390027284) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161191059) (lf 136350381572208) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 109963377115190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908965) (lf 1044946177043005514) (lf 1908965) (lf 1908965)) (node (lf 3522863) (lf 846777889042399268) (lf 3522863) (lf 3522863))) (node (node (lf 85232590957988797898440714) (lf 138552156323856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466157489772093634) (lf 981897974504865856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 972870983906312200) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 8560136020396645777450) (lf 3162467) (lf 3162467))) (node (node (lf 4362346521) (lf 927853683625541656) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 9298276025712291807322) (lf 1728595) (lf 1728595)) (node (lf 16712016089) (lf 882782497342259212) (lf 16712016089) (lf 16712016089)) (node (lf 136350381572112) (lf 8117459208518689669180) (lf 136350381572112) (lf 136350381572112))))) (node (node (node (node (lf 548871) (lf 837759151358033948) (lf 7969903274725300846660) (lf 548871)) (node (lf 10847144907794593103878) (lf 819740897712652316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1531274456747098180) (lf 860268902083624972) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 68727732019261) (lf 6936777489418304241676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13624254603) (lf 119857706909760) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1135007169977434158) (lf 1499191) (lf 1499191)) (node (lf 139103053652125) (lf 891817740988891178) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326217) (lf 8560117993903508357140) (lf 3326217) (lf 3326217))) (node (node (lf 3691175943) (lf 109961631989776) (lf 3691175943) (lf 3691175943)) (node (lf 12685107357) (lf 8043744286519220420662) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 76968229961736) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 9150287705672744402968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 963883583377424462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990867) (lf 882808885621522440) (lf 1990867) (lf 1990867)) (node (lf 3539321) (lf 8560172053591711318066) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 100066497314862) (lf 8707908146763358076998) (lf 1597587)) (node (lf 10994736874783047434250) (lf 9297978754052024352796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 972895731106496662) (lf 1062954524816015372) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980484285) (lf 8117414146134136815628) (lf 16980484285) (lf 16980484285))) (node (node (lf 13758472331) (lf 136352864952440) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 138546787123246) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 1062950674377728056) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 8560199058696801173524) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846103) (lf 109963377033232) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806492703664705601568) (lf 1135017069743407162) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 882786895388639240) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 1044956066809085988) (lf 3342663) (lf 3342663))) (node (node (lf 8117414155484147122316) (lf 918834389742698520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713566560397) (lf 981897982155374670) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 945866977925742600) (lf 8121147479) (lf 8121147479)) (node (lf 10939293712) (lf 8117450199120411656248) (lf 10939293712) (lf 10939293712)))) (node (node (node (lf 107762072780933) (lf 837769597188259894) (lf 107762072780933) (lf 107762072780933)) (node (lf 61026049810471) (lf 112163609083932) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564270233) (lf 1062930883168428052) (lf 14564270233) (lf 14564270233)) (node (lf 2105535) (lf 8707836057283482812428) (lf 2105535) (lf 2105535))) (node (node (lf 1140957193) (lf 981897981551394894) (lf 1140957193) (lf 1140957193)) (node (lf 2039993) (lf 119854284357678) (lf 2039993) (lf 2039993)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 846770192460890148) (lf 3211559) (lf 3211559))) (node (node (lf 972865490711134356) (lf 138546787123216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8412634141899923931268) (lf 117661166649408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639371844329750628) (lf 118753161674760) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408215) (lf 8707755006783841157158) (lf 3408215) (lf 3408215))) (node (node (lf 1269911) (lf 963853888912883736) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500640313) (lf 6936642381429482881036) (lf 66527500640313) (lf 66527500640313)) (node (lf 13086752784) (lf 8707854095871248138296) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 1188959098322862084) (lf 109964250529850) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550824083) (lf 8043744272225569259548) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241050) (lf 129749620613156) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105597) (lf 7231871355800711905300) (lf 2105597) (lf 2105597))) (node (node (lf 14161240211) (lf 702645106632753168) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 981884780365217846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876165) (lf 972892981051457618) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 945857082320945188) (lf 3277107) (lf 3277107))) (node (node (lf 14698127515) (lf 1135024762163740688) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 981902372551442496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 846774590507466760) (lf 16040943823) (lf 16040943823)) (node (lf 3228009) (lf 8117459198623085019178) (lf 3228009) (lf 3228009))) (node (node (lf 1319065) (lf 1117004867975446552) (lf 1319065) (lf 1319065)) (node (lf 133605092909203) (lf 107764958093380) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056315) (lf 972854491231846412) (lf 2056315) (lf 2056315)) (node (lf 734172511369134104) (lf 8117477222917199183932) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1138821) (lf 109964250284060) (lf 8707809066472044118084) (lf 1138821)) (node (lf 15503515783) (lf 927827290380156956) (lf 15503515783) (lf 15503515783)) (node (lf 48934106587207) (lf 860285394758287372) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227553852) (lf 6936804511016068513804) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13624369291) (lf 136350381572160) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 963872580610506798) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 1044940128319766570) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 7453331363877431509012) (lf 3293453) (lf 3293453))) (node (node (lf 12282175639) (lf 1134992876326060048) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 9298276005921082507318) (lf 16980091037) (lf 16980091037)) (node (lf 1621361843598311524) (lf 846753699786227720) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506497) (lf 1062958370958917668) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736230924) (lf 83567179055128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410282221707) (lf 1135020369217814606) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 1044938474622779400) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 8560280139982768406578) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 10939269166) (lf 8707908148962381332554) (lf 1409359877)) (node (lf 15771984011) (lf 7600896313666168111132) (lf 15771984011) (lf 15771984011)) (node (lf 1777753) (lf 860280997248581652) (lf 1777753) (lf 1777753)) (node (lf 1056887) (lf 7453367388276404027404) (lf 1056887) (lf 1056887))) (node (node (lf 13758603405) (lf 113263389204558) (lf 13758603405) (lf 13758603405)) (node (lf 66524816023577) (lf 13422690350) (lf 66524816023577) (lf 66524816023577)) (node (lf 942147) (lf 972882535489667132) (lf 942147) (lf 942147)) (node (lf 3408159) (lf 8707836061681529323540) (lf 3408159) (lf 3408159))) (node (node (lf 48929945329673) (lf 102258876825616) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 1117004870257147962) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 990873288056143880) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 6936804525309719674918) (lf 3293515) (lf 3293515))) (node (node (lf 778273) (lf 819738702581776408) (lf 778273) (lf 778273)) (node (lf 130306960629957) (lf 117661435297878) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986667575) (lf 1062960569982205960) (lf 7986667575) (lf 7986667575)) (node (lf 10939662403) (lf 8117459206319666413624) (lf 10939662403) (lf 10939662403)))) (node (node (node (lf 2617319431) (lf 109964250497078) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 109961632677916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 105015708942372) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 747678904554389524) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 981902377450422358) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487963) (lf 138546787516462) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876069) (lf 909835989198389318) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 990885382684229668) (lf 3244331) (lf 3244331))) (node (node (lf 972878685320454292) (lf 13422690320) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12027736546106338197510) (lf 138551887888448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639757) (lf 828753594659684360) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 6936804527508742930474) (lf 3359067) (lf 3359067))) (node (node (lf 1564823) (lf 1134990677303099416) (lf 1564823) (lf 1564823)) (node (lf 113813011087502) (lf 9298276019115222040654) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872496543862660726840) (lf 8117234002149041668108) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 13691805712) (lf 7748515319844572790844) (lf 13691805712) (lf 13691805712)))) (node (node (node (lf 1138699) (lf 963872585778118714) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 860290894061338662) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 83567178874896) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548349) (lf 112163609296950) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 1062964973599031378) (lf 7047274567) (lf 7047274567)) (node (lf 3473719) (lf 1062950674377408548) (lf 3473719) (lf 3473719))) (node (node (lf 14698111115) (lf 136347495825424) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906181) (lf 119854284357696) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211053) (lf 990889780730806280) (lf 7584211053) (lf 7584211053)) (node (lf 3195245) (lf 8707836073776157229098) (lf 3195245) (lf 3195245))) (node (node (lf 352291) (lf 9150512885654113337368) (lf 352291) (lf 352291)) (node (lf 1089990970752647314) (lf 12818087944) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 6936723446222775697420) (lf 8255135803) (lf 8255135803)) (node (lf 89620398735384) (lf 8560235109484052758588) (lf 89620398735384) (lf 89620398735384))))) (node (node (node (node (lf 1138823) (lf 112163273539612) (lf 8560280149878373056580) (lf 1138823)) (node (lf 1908903) (lf 1116978477548290076) (lf 1908903) (lf 1908903)) (node (lf 103367511432038939215151126) (lf 891817738975625228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498287898684) (lf 8117396131735627300876) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 15944059559947) (lf 13691846819) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 1135009369000722478) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248755873) (lf 882810542271004722) (lf 17248755873) (lf 17248755873)) (node (lf 3293461) (lf 8707709960891962720276) (lf 3293461) (lf 3293461))) (node (node (lf 12282159239) (lf 13422149648) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 963872580610555962) (lf 516155) (lf 516155)) (node (lf 15638257865) (lf 972854491231649800) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 1044946171204288548) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 963853888912736280) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768011) (lf 1135024767264325718) (lf 129207314768011) (lf 129207314768011)) (node (lf 2040051) (lf 972885277557686280) (lf 2040051) (lf 2040051)) (node (lf 3539325) (lf 7748479288848530505784) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 13691543598) (lf 8707908156658962727000) (lf 2483134469)) (node (lf 1941675) (lf 109961632284700) (lf 1941675) (lf 1941675)) (node (lf 8120901657) (lf 882810540257738772) (lf 8120901657) (lf 8120901657)) (node (lf 1007711) (lf 8707745985290935238668) (lf 1007711) (lf 1007711))) (node (node (lf 5301739535) (lf 119860459233370) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058732695576) (lf 13691125806) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 801731996492808228) (lf 3522847) (lf 3522847))) (node (node (lf 84626873552489231146975240) (lf 1116994970222805008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 9298086856935755857978) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 93461307228168) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 7231970444888118886438) (lf 3244369) (lf 3244369))) (node (node (lf 778267) (lf 900822190256504856) (lf 778267) (lf 778267)) (node (lf 1062970472097464516) (lf 1117012568046501978) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712130743) (lf 990910671452045320) (lf 16712130743) (lf 16712130743)) (node (lf 85766403489808) (lf 8560199078488010473528) (lf 85766403489808) (lf 85766403489808)))) (node (node (node (lf 11208351879) (lf 963870386754863158) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 963882480913006620) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 111063492804644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 882786895388770324) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 119857707090010) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232283) (lf 918836590779252790) (lf 67624059232283) (lf 67624059232283)) (node (lf 7315693637) (lf 1062958376529264710) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 846774590507466788) (lf 3408175) (lf 3408175))) (node (node (lf 6107144219) (lf 117661435084816) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 13691125824) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484325) (lf 1062940778772611080) (lf 16980484325) (lf 16980484325)) (node (lf 3490139) (lf 8707691958588081111082) (lf 3490139) (lf 3490139))) (node (node (lf 2214830105) (lf 981894680130830360) (lf 2214830105) (lf 2214830105)) (node (lf 7583948817) (lf 1117010363386036310) (lf 7583948817) (lf 7583948817)) (node (lf 16712130777) (lf 765688905285795852) (lf 16712130777) (lf 16712130777)) (node (lf 119857706909712) (lf 8707746011679214305340) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 12685041813) (lf 837769590141796398) (lf 12685041813) (lf 12685041813)) (node (lf 14832853197) (lf 945860936248999974) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 8560090972305744085012) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 963853888912556048) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 109963377508406) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 1044953867785855064) (lf 16040927463) (lf 16040927463)) (node (lf 3211577) (lf 945859281344233508) (lf 3211577) (lf 3211577))) (node (node (lf 33537051025429) (lf 6862891440528599253016) (lf 33537051025429) (lf 33537051025429)) (node (lf 127557845983430) (lf 138546787516480) (lf 127557845983430) (lf 127557845983430)) (node (lf 8657969257) (lf 882806686598234120) (lf 8657969257) (lf 8657969257)) (node (lf 3482023) (lf 7231952437086679138354) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 9150548914451132366872) (lf 1466531) (lf 1466531)) (node (lf 5973368853) (lf 107764957872136) (lf 5973368853) (lf 5973368853)) (node (lf 16980598971) (lf 8117315066942334484492) (lf 16980598971) (lf 16980598971)) (node (lf 112163273506840) (lf 8560280145480326545468) (lf 112163273506840) (lf 112163273506840)))))) (node (node (node (node (node (lf 548869) (lf 1134996726496591896) (lf 8560181070686570725444) (lf 548869)) (node (lf 1315106069256880132) (lf 1116976278525575192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241853461) (lf 120959097602056) (lf 6241853461) (lf 6241853461)) (node (lf 16846119099) (lf 7231889365801174908940) (lf 16846119099) (lf 16846119099))) (node (node (lf 9597722763) (lf 113262784528448) (lf 9597722763) (lf 9597722763)) (node (lf 1515669) (lf 981884780365135918) (lf 1515669) (lf 1515669)) (node (lf 16980353229) (lf 860285396771553322) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7748461254658811691028) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 85764994203664) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 1135019268498227254) (lf 1548475) (lf 1548475)) (node (lf 16040911015) (lf 1062977068226936936) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 945863679390810148) (lf 3506491) (lf 3506491))) (node (node (lf 51131384569877) (lf 7895909108658213191704) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175256455500754599946) (lf 13691846768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 990893079265738760) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 8707709977384637136946) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 1116982328255512604) (lf 8707809067571555745862) (lf 1335435)) (node (lf 58827831894059) (lf 918834390011133980) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804250415303) (lf 1044912086343737356) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050845) (lf 7453331359479384997900) (lf 17249050845) (lf 17249050845))) (node (node (lf 1206980094170578948) (lf 119860190535770) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651925142) (lf 119852807749678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181638816) (lf 882810542673657912) (lf 17181638816) (lf 17181638816)) (node (lf 3522841) (lf 7748524305053594992660) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 136347495284752) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238779568160) (lf 981894682412531770) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 765693303332175880) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 990910671452045348) (lf 3211591) (lf 3211591))) (node (node (lf 8117288054694580748428) (lf 6863008534118911098904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 138551887888496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072805) (lf 972886377069330440) (lf 2072805) (lf 2072805)) (node (lf 3473791) (lf 7305793459875714990136) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000375941) (lf 10939662382) (lf 10000375941) (lf 10000375941)) (node (lf 1941645) (lf 85769423683612) (lf 1941645) (lf 1941645)) (node (lf 119311441666201) (lf 1044940126843371540) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105595) (lf 8560235083095773691916) (lf 2105595) (lf 2105595))) (node (node (lf 9346855575561) (lf 963883580894396494) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 117655261069358) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 972885278027612228) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1044926379994693668) (lf 3309861) (lf 3309861))) (node (node (lf 119307817394325) (lf 119852807749648) (lf 119307817394325) (lf 119307817394325)) (node (lf 112713432342661) (lf 9298276008120105762874) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930661) (lf 108856349065224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424597) (lf 8707709970787567370278) (lf 3424597) (lf 3424597))) (node (node (lf 1319063) (lf 109961363849240) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1062977062656868360) (lf 16577650871) (lf 16577650871)) (node (lf 107214597963792) (lf 8560262128882793775160) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 891803995751956615) (lf 102265520652346) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12550856883) (lf 8043708243428550230044) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 127556167467044) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 1062930883167944724) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013723795) (lf 136352529055856) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 112162400370742) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 882806686598234148) (lf 3162419) (lf 3162419))) (node (node (lf 10537361555) (lf 981902372551442448) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 113257214492736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 1044928579017981960) (lf 7584211023) (lf 7584211023)) (node (lf 3195235) (lf 7969876238833885413418) (lf 3195235) (lf 3195235))) (node (node (lf 4362346513) (lf 963882480644571160) (lf 4362346513) (lf 4362346513)) (node (lf 6107619411) (lf 1135043453861691504) (lf 6107619411) (lf 6107619411)) (node (lf 16711884985) (lf 891789696731217932) (lf 16711884985) (lf 16711884985)) (node (lf 136352529055760) (lf 8560181066288524214332) (lf 136352529055760) (lf 136352529055760))))) (node (node (node (node (lf 155659) (lf 89620667170844) (lf 8560199085085080240196) (lf 155659)) (node (lf 10847144912192639614982) (lf 837755296490569756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1531274456747098132) (lf 105012755988492) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 70926889492541) (lf 7231925394598193938444) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11476787339) (lf 119859854393408) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 102258876825646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135028616763637916) (lf 909832139498405930) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178765) (lf 8707691946493453205524) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 112160655245328) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 963870383332311094) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 747674506507681800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 1062957271447273508) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416455883) (lf 981897981886939214) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990835) (lf 945859281344233480) (lf 1990835) (lf 1990835)) (node (lf 3187075) (lf 8707746006181656166450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 107214597963822) (lf 8560262138778398425162) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 837755296893321244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108004270019068054) (lf 1062926485121916940) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980353213) (lf 8560136003903971360780) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537246853) (lf 136352865214584) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 13691846702) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 882810542942093372) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 8707773011286746021908) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 963870381587218448) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705568800) (lf 963882482926272570) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 909808493555515400) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 1062970465587003428) (lf 3162443) (lf 3162443))) (node (node (lf 8117414157133615890572) (lf 7600878297068635340824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 130306960629963) (lf 1117005970976735310) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121147447) (lf 972888576092618760) (lf 8121147447) (lf 8121147447)) (node (lf 89620667195420) (lf 8560172056890246201400) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 1105927) (lf 100066497396790) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 927851484870721564) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711884953) (lf 105014500835364) (lf 16711884953) (lf 16711884953)) (node (lf 2056439) (lf 8560280119092047478796) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 113260637323342) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622809) (lf 1117012562409111598) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 1062957271447273535) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 882798990016725028) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161576596) (lf 13691846672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026930679425286276) (lf 119860189937728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1639378441600868458) (lf 120952453365768) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424599) (lf 8560280133385698639910) (lf 3424599) (lf 3424599))) (node (node (lf 1269903) (lf 981868287690801176) (lf 1269903) (lf 1269903)) (node (lf 131405532717199) (lf 981897975981359182) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872528070710259417176) (lf 7231790286609372577804) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 13423108112) (lf 8707908139066776682552) (lf 13423108112) (lf 13423108112)))) (node (node (node (lf 1188963496369373188) (lf 112162669617210) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16308986035) (lf 963856089681149980) (lf 16308986035) (lf 16308986035)) (node (lf 1126020867820175514) (lf 860280998456541222) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105593) (lf 8117315071340380995604) (lf 2105593) (lf 2105593))) (node (node (lf 14161436819) (lf 83565970915344) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029082) (lf 100063074844726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 990907379560972370) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 972878680487821348) (lf 3326259) (lf 3326259))) (node (node (lf 12550627475) (lf 119854284357648) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125765) (lf 117655261069376) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 882803388063301640) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 8707755008982864412714) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 1135019266484961304) (lf 1335331) (lf 1335331)) (node (lf 1089990970954113218) (lf 118760074371160) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 990868890009763852) (lf 8389615707) (lf 8389615707)) (node (lf 89620398587928) (lf 8560199080687033729084) (lf 89620398587928) (lf 89620398587928))))) (node (node (node (node (lf 1204357) (lf 112160655302684) (lf 8117540277710028996676) (lf 1204357)) (node (lf 127005875298439) (lf 963856087935991836) (lf 127005875298439) (lf 127005875298439)) (node (lf 65426780905495) (lf 860288693293219852) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 7231952416195958210572) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13624500363) (lf 136352529055808) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 981886979388424238) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248788697) (lf 828760194346844210) (lf 17248788697) (lf 17248788697)) (node (lf 3326221) (lf 7969840197942238478356) (lf 3326221) (lf 3326221))) (node (node (lf 14429659287) (lf 100059182383120) (lf 14429659287) (lf 14429659287)) (node (lf 16980091037) (lf 109963645550650) (lf 16980091037) (lf 16980091037)) (node (lf 1621361844068098150) (lf 882782497342062600) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522881) (lf 945866977925742628) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 109961363701784) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 981902379933450326) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 1062952873400696840) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 7231970454783723536440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 13086752814) (lf 8707836095766389784658) (lf 2483101701)) (node (lf 1053944578863022218) (lf 837755300114546716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120901719) (lf 860288693830090772) (lf 8120901719) (lf 8120901719)) (node (lf 1056863) (lf 7748515293456293724172) (lf 1056863) (lf 1056863))) (node (node (lf 918820095354028164) (lf 113263389466702) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1405158271937331224) (lf 136352864600110) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 106994141370981130044981282) (lf 990896933999181884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8560280123490093989908) (lf 3440927) (lf 3440927))) (node (node (lf 48932092846101) (lf 109963645501456) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 1135019268766662714) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1044916484389896200) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 7231952430489609371686) (lf 3342667) (lf 3342667))) (node (node (lf 221207) (lf 9150404799263056248856) (lf 221207) (lf 221207)) (node (lf 121509793800333) (lf 1117010369023246422) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130803) (lf 972892974139195400) (lf 16712130803) (lf 16712130803)) (node (lf 138549404860483) (lf 8707755016679445807160) (lf 138549404860483) (lf 138549404860483)))) (node (node (node (lf 4764803079) (lf 112162401181750) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1117002669220626460) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 105015977410596) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 801722100888141844) (lf 2023615) (lf 2023615))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232307) (lf 1135043453861691438) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315726437) (lf 945864786217418822) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 1044928579017981988) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 136352864600080) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 113263388508224) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 882796790993436680) (lf 16980484331) (lf 16980484331)) (node (lf 3391835) (lf 7231952432688632627242) (lf 3391835) (lf 3391835))) (node (node (lf 1564815) (lf 112163609051160) (lf 1564815) (lf 1564815)) (node (lf 130855776895118) (lf 981902374027870294) (lf 130855776895118) (lf 130855776895118)) (node (lf 113643749955258445145505848) (lf 8559955859918876213260) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 113260637044752) (lf 7969876248729490063420) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 1006739467) (lf 981886984287633466) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 1116978477548830748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 882810541465698342) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 7969759133148945661972) (lf 3227907) (lf 3227907))) (node (node (lf 1946361877) (lf 109961363521552) (lf 1946361877) (lf 1946361877)) (node (lf 35738222026781) (lf 927851486615552054) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 882808885621522468) (lf 3506487) (lf 3506487))) (node (node (lf 14698373275) (lf 1135043453861691408) (lf 14698373275) (lf 14698373275)) (node (lf 118760746303684) (lf 1117012562409111616) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926084186217) (lf 1044932977064558600) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244397) (lf 8560280135584721895466) (lf 3244397) (lf 3244397))) (node (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 105014500835336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027)) (node (lf 107212584779800) (lf 8117540273311982485564) (lf 107212584779800) (lf 107212584779800))))) (node (node (node (node (lf 1204359) (lf 927831143905607708) (lf 8707908145663846449220) (lf 1204359)) (node (lf 1908921) (lf 1134992876326207516) (lf 1908921) (lf 1908921)) (node (lf 103367511432038939215052822) (lf 909832137485139980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599021) (lf 8560117989505461846028) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944059559941) (lf 13691846851) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418983) (lf 13422297134) (lf 135801968418983) (lf 135801968418983)) (node (lf 17181671640) (lf 909832140035276850) (lf 17181671640) (lf 17181671640)) (node (lf 3375385) (lf 7969876226739257507860) (lf 3375385) (lf 3375385))) (node (node (lf 14429642887) (lf 13690585104) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 981886979388473402) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 990868890009567240) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 1062960569982205988) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682645) (lf 981868287690653720) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478226456770) (lf 119860190117978) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2072819) (lf 990899676335603720) (lf 2072819) (lf 2072819)) (node (lf 3359103) (lf 7969840217733447778360) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 13691805742) (lf 8707908158857985982556) (lf 4630618117)) (node (lf 12684976269) (lf 112160655540252) (lf 12684976269) (lf 12684976269)) (node (lf 14564384969) (lf 909832138022010900) (lf 14564384969) (lf 14564384969)) (node (lf 974959) (lf 8117459182130410602508) (lf 974959) (lf 974959))) (node (node (lf 5301985295) (lf 13691543664) (lf 5301985295) (lf 5301985295)) (node (lf 1515703) (lf 136353133035566) (lf 1515703) (lf 1515703)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 828753594659684388) (lf 3178789) (lf 3178789))) (node (node (lf 84628054144109948558278664) (lf 1135009369000722448) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 8043744288718243676218) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 97859890610184) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 7748479278952925855782) (lf 3293521) (lf 3293521))) (node (node (lf 188431) (lf 918836588765986840) (lf 188431) (lf 188431)) (node (lf 990904631520952460) (lf 1135026966556016730) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880279) (lf 1044953867785797640) (lf 16577880279) (lf 16577880279)) (node (lf 107212852920336) (lf 8707773031077955321912) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 13355835527) (lf 981884785264377910) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 112160655933468) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357961242) (lf 111057050353700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 945837291111481364) (lf 8658067577) (lf 8658067577))) (node (node (lf 10134659219) (lf 1117012565295038554) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 837769593765707830) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 945866985240674378) (lf 7315693605) (lf 7315693605)) (node (lf 3440943) (lf 882803388063301668) (lf 3440943) (lf 3440943))) (node (node (lf 3959644179) (lf 119860458373136) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 136353133035584) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 828755793682972680) (lf 15906676941) (lf 15906676941)) (node (lf 3539291) (lf 7231970447087142141994) (lf 3539291) (lf 3539291))) (node (node (lf 2214830097) (lf 109961364242456) (lf 2214830097) (lf 2214830097)) (node (lf 22549495886) (lf 1135024762163953750) (lf 22549495886) (lf 22549495886)) (node (lf 136905775325369) (lf 801717702841630732) (lf 136905775325369) (lf 136905775325369)) (node (lf 119859854393360) (lf 7453376421863937851452) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 5033287691) (lf 13423108160) (lf 5033287691) (lf 5033287691)) (node (lf 1548467) (lf 100059853537326) (lf 1548467) (lf 1548467)) (node (lf 16980353243) (lf 972882534013272102) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 8707664924895688933396) (lf 3318163) (lf 3318163))) (node (node (lf 10537345173) (lf 981868287690473488) (lf 10537345173) (lf 10537345173)) (node (lf 1423172670715281436) (lf 1117002670965456950) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577798375) (lf 1062968272133914712) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 972880879511109668) (lf 3277113) (lf 3277113))) (node (node (lf 18143888187405) (lf 702645109048705048) (lf 18143888187405) (lf 18143888187405)) (node (lf 127557845983428) (lf 1135043453861691456) (lf 127557845983428) (lf 127557845983428)) (node (lf 13577380161132323242088) (lf 891813885987192840) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539313) (lf 7231970451485188653106) (lf 3539313) (lf 3539313))) (node (node (lf 160531180961796) (lf 9298122867041077215256) (lf 160531180961796) (lf 160531180961796)) (node (lf 6241804357) (lf 108864469516296) (lf 6241804357) (lf 6241804357)) (node (lf 16846315739) (lf 8560036924712169029644) (lf 16846315739) (lf 16846315739)) (node (lf 927831143637172248) (lf 8707854098070271393852) (lf 927831143637172248) (lf 927831143637172248)))))))
set_option maxRecDepth 524288 in
private def p30559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa39ec7810e791cce3c087328d271e04349473b8f221cea37ec7910df91aee3c786ba8ce31e3c33846458f4e19123cfc7ab0c891da63d186448ecf1ea432247658f4a191235ec79f0c8912de3b384b68d771d9425b46b98ed212da0e1c6bb03851ade35c81c28d671af40e146a98d6e070a340c6b303850596354816480231a04008467d8cfa004233bc677002119c63388010a267012c83942e3863a0b8a172c31d05c9117e248845e8833124c20c441d8926107220dc4930835107e249841e870f0cd41c3438b866a0e2a1c2c33507091bb619c86eca23b0c8c88e508b8672422a737c1fb1cdd43e619190f8a20b0cfc88250d78a5a435a1fbc59907ed42ce19e90b2a263137c10350b1863a42c285cc33d217142be19990aea10b0ce4842434f89ce0d3a83cc32320f1410619e9040869b0ce41a6434986720d221d3c33d074d0e8619e83a0873f0cf41cf42a5864a0a92154c32505510aae19282aa87df0cfc1f742f386460bca176c32305d90bae19182ea843307e410c43f1867e0fc21b5c33b06d50a8e19282a2854f0c94153427783fa09da11bc1fb046d0db619d836c86d30cec1b4436586760d921b3c33b06cd0e8e19e83a2874b0cf41d243f5867e0fd2893c33b224d449616491248e5f0c94397512f80964192350c7890d411ad635a81c28ea31d8c3a846f38f121bca896c05d03b144ae0c18e008ddb13ac376512983da11340a9512780ca14341b65125864a16f408a82a6a0a305cc82843f3867e0fca891c1e105ee44860ad818e8d631c64358511f82c617d41f3845ea23b17f41764f0b9e463c1c72e84011e15446e192811505451e1e3c48786a233365469081831a6d445e5b783e716e9445688a9117030e062468551179a6a060c68f51159a5634540c28d92a2271b9c38d43f38b320fca888c16901560692887c1ed089a053a1f9c0ef07e539be19e853f09a537f67378dfd03063d0a886c44d221707b433684a2a117012484542ef86460bba884c1c5039a052a1a8c3a906a1441e87e81e9039a06a2882c0e507e9440e88183ff07f23c22881cf21080a3c1a880c50b0a0e196a130c1f704c143fe1fe84031b3943f60f4814aa1f70cfc07283f2a1f317f41774f239e46397c1ff8e629e47102c2018f22a1ef2d7c53082f7166943d619f83f2a1e701bc878c76f0d171d8434550ef86760dcc2808368a1db02ec12a468389f2160c14a84b7041e1a0c3b442f186460bc2875c3230bfa0bc2874c16b0355439e26c8514a1cb07d403d822e9ba7374c09d81351b95374e70d81331ba5438e6af8e73026a3d62870c64f0c8e17aa86fc6610c2d437608b842e8e6b0cd4296873521ad436e0e281cd02994366191858b0b1e0bb286bc1f5010a08ba390c7610e4143560e281cd02a51a763b0869ca1a707ac32390d189121292304c4c3098a1822867c569064202ec12950cd8cc60caa3b9c0b501561dcc02e802ea1970cc426e8342a19300dc10150c780f6428a862c4df0a5607d403d8207045a41c435f466b8bee19ac32d50c3827604d474146e78f1e1b9a0aac4d30b36158a0a8c151038e05521fbc0ef07ed0a6618f8298a1831a1c38e50bf80720d0a139c02f20be09cc15350bd8e1e1b6e3d086da8d5b1e5c35650bb822e054a2fbc5f90bee134a85cc08d074542de29d83a3073e009c2ff84d2a16b057423050b3811a0e92858c5f502c60b8a0d7c3230c0e196a0d6c1ad038a06ba102c4db040942be27d805b06ad42b610190ab80da42a636086878f221a1a853c7770d8515268358548a14b011c0d180b68cf31b0c33c8693214700cc06680a2a143091c70d420183e20802103c1f1007a081a84fc5290a994276295854ca1370d0c2a890998e3e1dde3c08776a12b15e4289467f8cfe3bbc2768fab008a425284bc6c7040519fe363867f0e423bbc2768fab008a0cc426a8342a12b1354101472f8b8e048415346738e5e19cc849c6bf04054246397878f0e35423e2bc854ca11b1cbc3c786bea1170edc1a850898b8e0484217469b8d8a1dec34d50878bb6178432d508580920d32841c1850151420635287630f1541f62fd846c8aa70cf483e454f8aa612ac2a7507f8a52154283ec53f012e0e8a83dc3ad075637621a7c33906ea0d3a83cc60505d941de26985710b16196a835c4af0a25411607080df03b10d2e19c834a8ee7065c0ce80ab03b2037c0fc80b7005e065c0ce9044800f001c001906a8da30454160814a8d071a0c36846cf8d9e1cae3b0872a8da71dcc36950758f1e1cba839c33906a11c963398724a0cb0ce48324ed18a5614a476850718f1e1b4a837c7270e6141b600380010ed713d41aa46ed876a0d4233ac6750ed519ee33d86ec8e4f19d4393506b8a520e22834c339069d1b3636687910dd11cd61c487350db11dce3c78772a0cf1e44366506589da0d42831c2431ded1cd633f87348d971e3c36546d58dd61e0436a50618236047c017505f823a0464017505d82260444017505b82da11b282cc7030f421e4a196c31b0659415e0e381cd0355415608a8152a0a707240e781aa840707c410150518c9a191c11882f0a09f22f4826c3e71171412e326864702d60bba824cfa30af23e92823c05d208b01840ec504180924102821d043208a00cc01b8dc8a08b410c692803d1a15410e01a803b00823432820c3ad06a1) (ReplayFast.packedGroup 6 0x43be27281d50cb2075c32b8125249231fc2f285a90b1a31f42018c7706ea0d242299069075210cc00983d721dd494e60884e5245203dc0c18c75050a31cc9288c7f07fa31f42c685a90b960af2928d22909ca17942d484c50b1a31f42018c7706ea1492927c0d701aa31f49228c70a49b0dd4925c4e70691492609a8bf6a48f04cc5fb524586460c94921c0ef0b3209da920c5330ac548fe0249072a45330cc1449228a47b1abc3715229a4520a04638523b80960d3a911c52b244631ba91cc7770a9548de0ff921d014548d61dc834ca463000c002822f0daa098a914cc4f17ee00dc63a92290476091c6378c8505a6137c29582030d7e1b1483886e70e16435c11782ff060231ec007817b0c1618441318c810b0e0ec463e8463091d48a65fb8c1124520c8c6088bf7019a24d2914cc4f006e31d410f81ff18e61b1437f92290b96179415e813b18fd48a6627803703fe1b0c3bb86c50dfe0b4c63782d705aa0c94914923124672dec1598aeea463313c11e89d1190a03fc26f92230a960bec523522997d60c6491482bd056e16bc332922f019a246a917c569245b0944915c6e50f3d48a618c812b027248ac1598aab2452252a915c319064a29fc49592298176433c37086b6a44f4624053522580f6029a911c3230a4e14a411b809718f54886169921f8a56439290ec6930d85486e0668072a433091463a521785a608f4637521589d60ed41a44c798826108463c921389ea015c1ab521189ea439a907c42121f548360ea81cb02a5482e01b8bf6a413163488251e9887647a2903c31d0be21af2378c6f10e1d481685f92038e2e1e7a2cbc3ed0865164e2cb85928c3317c430c5201808207fa8ffc64b094d47f60e68470a3f701bc8fcd0a9040547de0bb860708d947d633791eca3e707b48cbc66d232d47c60ad85f105c543ae18790eaa3df121c3368561061e18c28f6c1eb094547ae2da810f053547a608585ad0839479e82f802f04d20a9a8f2c2b3021216bc14d51e3824210ca076c5ad0ba503a607680e903b14786084810b16052d062f885ef1681477e2f7847521bd477624084a4a3b705ac17851d992ae2e941ee8b92a3af1134834511f8182447a8dfc10f237d4756172832d23a71c1438844618bea11828e8c1e7219e473e33486db0e1e0cba8e6c055041d46d68da818ea397193c2e085c721f611b28e4c0b5061a43a28e3c11708611be637c879ea38b02f405d8ac2a3870cfc19e846aa38305ac0d451bf8b6a0a628dec39502ea11ba8dcc38f237146ee08785b50f4146e6323864b08de073c1eb51b7a29a06428dac6af0e0d46ce35086a8a363453430b51af863a1c0c34082e3020e095c15351ad82ba117a8d5c1cf08dd12de33a84b6a353028c8d3c6970e45469633a871ca34702d48745181864646028d0c6a1233f1c4c197513b8bf644ea8cec6ad0321466e0b684810355466621f83eea32f121c2525195897642ca8c9c32d032246463578714a2db056c8b6518f82ce05a4017516d85f645b28c6c58d21f5462e324864f0c61462634b8778a30f08dc12451858cda17f431851838b7e196a8c0c60105de164e2c9865aa2ff15ac129517d8a2a45ee33a86c0a2f314f411b51778c0a0bc28bac5fb08fe18c28b9c6712125451e17e9146a2e319b48b7c4870c6145b62f882e4a2d713b483451698cc60cb430c91678ef61c428b2c443217545163369144a2c719d43ba51618d921c8a8afc32b2136050a8aed05f0551456e3038470a2b3082414d515781ee05028aac5b5021e107a8a9c115054d454602380b6a29f1d54355514d8d621e72230c16308c1452e08a82a8a29313ac1a451478cc60cb28a2c1eb09161292868c1eb21a1450e286836aa283057423c913f8bde118289ec70d0f3544ee1c7846ea273137c89bd131226b429c2a8511f87260262876c0f7031d43360f090bf8cd20cb285bc24504860f123bfc7170efd42d60f6844d094d426e3528714a10705742f783e708bd1eae2b582548f5317bc22f47a783a6054a3d2c10b02811e8e23984a48f43070c3b3479786b210c21a1c4d706851dce023877284e70c94139415589d205523cac33121351a0e0f986828f2300dc856478f8076420a3c4c491223d1cd6042873486a30cf41a84781864243b23bec31b21991dae19890be8ec7124485a476186661daa102c1f104091d7619e90b684bb07dc12e41ff83e207fa197c31b065d094e1908252845707d4115422f83ea08ba116c1f504590e3619a838c86af0ccc1ab429b863e0a6a107c1f3041d08360f9820c84ab0c8412a424f8642093a1c4c335071109461908250845307d4114426583ee0992131c1f704c5097e0fb825e86570c6c195432986360ca2193c31b064d1c66198834286ab0ccc1aa445d89221172230c49108c1116e248845a8d671c6435947178e321c5a37cc7190df11b9638c86e48d4f1c6435341c38ec6070a357c7630d5d1c363b1875c8d331d8c34c46a58ec61a92008c70d00211b2638686c88d2f1c3434b468d8e1a1a32377c70d0ddd19f63b0867c8e7f1d8439f46958ec21a52370c77d0dc11d1e3c487468e9f1e243a7477b8f2e1e523abc7970ead1d163cb87448e0b1e5c38246bd8f421af2340c7a10d011d563d087548e971e843a547038f421c0a378c7a10de105963bd81648e171dec38546ff8ef6)) (q (ReplayFast.packedGroup 6 0x1b41ee8354a4eb042c0769271a1020502937cc5924e21c9438d926ea4e33164633927124e6313c62d84f524de1c8c3468bf500ae482a939c03917e949c63b7872124df1dac5fa526d8b52132c2b1526b89d218ac2d4526780ae01ba932c041026647ea92ec057026601ba92dd25b1811022e0458236a4b7080c92bc6c70e421daa928c07b0145493e2618218a49300e4911c6c70e42432a90cc2030d7e1b1c36087250d1619d4905c76100da0f74289517d806e1afc1024cfb8646336629f8097046d0d5e276835699af00dc1024c858d861ddc2a644b7896e1452601d17b0a250d5e12d8357190a195c62781d5086a10c419290730026005c025821917e6131487a83fd1805323e10e825a990b0d5c12d8325180a321428183750432004c1a64c8586ae096c6048c4f17fe075c32c83d906460c948398bf5002600540188049043208145f884c30d7e0e8c11b907518022fe41e4807d190714b41c4435786ae256a63dc9ed18ef320c5824c37806e00d4618495b8c9a072c253435784b6313c32c81d7064a0f641ab90730026005410c84c307450d5e12d8c4f03ae19641a483d906ea0d5c20986530646074419290730026005400b80310096012410c84c3098a08dc13b90f518ee11c463d895b19ae03341f3895e86af0d5c12d8c4f03aa194c191865903ae0744192865720e60d240098015002e00c4025804906ea08641ec84c3098a0e8c11b827718ee30dc219844507ea11bc10d828b0c5e16a2641c2af05662d7a4adc0cd0792256a61bc0cd12b90d5e12d832506ae140c10c801320e50d5e12d8c4f186e33ec66c84f500ae0d5c39686c920e6318c0188204986f30dc0ea81cb2266053261bc65704b6313c0ea843113ce04d409d8c37087a0b345db4c37a25e30da640c4db22fa081263fc495017e070a478c8f1056223d263dcc3f19aa323c6008c5d193e0ccc0fa807b00ae035463a920098ef30a46068c1d182a307c5f88c0f18260ccc0fb80d500ae02141028c758cfa1b1a627c325186714340328218982314cc859425b84b630cc63f8c77225e313c9058c7f18ee320c6408c75190a0ee41d58c1118f601f491186c70d2a029c0c49218a44707fc6274c7598fe31dc627922318220eb463d8c75214f137c10190a720fd31d66418c8104b631d46195223a446313c26f8c831902096c61991310d861ddc2a88c758c2231d2923c01d016d485e36482029907313c6418c7d18ed31d61448c749907096c619804b0dda321490b8beb190615e4911913309aa313c916c54d0ef2486e3648200a42f096c6198c4f18fe31dc02586ed07520edc6428c7b1822137c911803d226201f4877c6bf0d8e1b0c83a86950eee0e2405183dd0a9931fe6278c7d89c231e6022820318e71b1c638c7210e3131be8c8818e97ef04ec0374beb89ce44ca279c07d09e31b1c34a80a6860b118c85942d7819a01b212dc64d03961294182924f189e010412d82d70d7e1b1c373869d01f213cc5f584f1050a09ec2f38c7518e20bdc17e8263095a160492e85a897d713b42748c77190a0b5c3638721189e010486544f181e613c463b840318fa4914145862f24ae0882408c0850a5a0e2a278c2d70d8e1a2c1828c4f008213c2279c305189e010416b86c70d1631fc2048c7709e3497c608921b17ed0c16182924918fd0c16182828518ea09ec63880f7189e194c32685e724021b1438584f11902102c2008c7718fa13b42c685a90c1618c490b830289e30c14278821f190513c618285e7189e0a1463a92010d7e1c94363872117ee13c436187770dce09ec638924f04b613cc63e858704c60be4408840305a6321463b926b18dd204662784db24b513ce2c68c790b5211fc1f744f1989e010427684e918ee432c6424305a48e31ca16bd201189d096e62790ef1906136c928804104061b0c3bb825b190a488c847425ba432494407983230396074417a926518e2499c60881a5030628bc1698c6f047a4994638925101e6072c0e882f524ce06941918c11030628bc16982d7064a288c12d8c4f21de320c26d804104061b1438583051022284435f81f117d60c6464292230c1e1aec27884f3245949ae19185350dda005411b5267a4ca31c493582d324cd49ae92880f305ea49941458c4f21de320c26d804104061b14385832305fe03dc934c2cb1375499e11d8c6ea4cb43bc13d8220a4bf13b4845525198660a1c92852538dee1a940a04a7f94fe0acc4ca5251a1de0882914c3b920e543be627925309be321491490ef24a218ac3168c81030e31d2928c64d0396494425350ef989e494c2708c7709aa48a4079925f21de0c440e581d1034a422c0d450ef989e137c64284e118ee135491480f303aa072c93190ef076a25fc1a483750299498e32692618396129292fcc4f24a6137c64284e118ee1354914862b1902101c63f856124b30dd41a45253989e48a402082030d8a1c2c92c925324ba0c141898c74a4bb313c02082030d861ddc92f8c75030e3204315925ca4bf18b492ecc8524b7488c2a852598c16494e2728c4f2452010410186c50dfe1b1c34e924f24ae31dc92c8c7f080e492464080f92116494a92cd22924ae31dc2728c4f0082080c36286ff0d8e1a5419185e506ea16a483484cb002a012411b8c1124a64894637525789ca10242018c7f18fa179492ac58d0b51) (ReplayFast.packedGroup 6 0xa3c1568323064a315c145823b18a20b4c5718cef03463194123861118d52b7e6488c5304b60a3c1568323064a090c62b828b15be168c6308ae115e20ffc17b8c65034628aa56fcc5718a60c8c192828b0b462b8456f82d30ec23142648c5cb1922091c629825b051e31ac56f8c610b0e03741ff826118ca1bac0d1877719920a2462b8cef05a633d6628808b19e312ec26585a899df0c8c1928ad915c60bf45104cc989ba182c6648c5119ab14ac2a84cc989ba022c293855095bf31ac329864d03a203942c683f515be31942378cfb18a23324144863099930c8c192828918ae18441698ae295bf163407283f518d60c8c19281a30512315c66284830b5212ec272808b18ce31442bc82d315bd3316191832515bb289c57382f715b932f60458c5099230ab4121828a986b12c41304727a48a1c9c62c8c610502100c6184727a48a1c9c26a925b09c2137c6618cd10502163c61e840107fa33248378cc48e4f49143938281197a30d46108403181930d661a8c91248a100c6784c919922491420484030bca33b2648c045248a100c2058cef09ca163c2d4860b0c56080c67a86c30eee1544293852b01163242620c4c5097a149261acc47248a31042c780450406091c625823b186a14ac27286c30eee15441fd860b19aa310a8bec2fb15b141be3158cd58bca16a265ec281183630f41238cd1197a090c6574cbd808249146618323064a080c35f86c70d8641c434e87770b1e09ec13b8ca7002e009465e817b030e02dc66483b1197e335466ec23b19153356295855105f6435a65ec0d701f204cc5fe4c7385620ad44c8408b8646022a608cc1104b5313e02a806e9823082411047278e4e011463982049673005c01280b687670ecc60847278402306c393824719a11d86191853501151c9e12d84f70d8219d484a46738d7e1b1c36087250d1619d4905435780ae49da12dc7270ce6136c59c825b04061b0433a8c8d197a0d5c3b083ad077241bc605425b997a0d5c3b083ad07722ce4393867309b6096c6278cdd19aa15e429491618a9a307e90b87788ec31d8459c87270ce6136c10186c10cea307c646c4f52129307e3938b390ce6136c12d82030d8e1a543458c4f17fe3074609d0a3019a301e004806c8ec31d8459c87270ce6136c12d8c4f185a33748b08c0a8ec332f41ab825b047a304c1d583b516721c9c33984db189e091410186bf0d8e1c9434a8c07183a4a4c3b08c1e980f494491280cd180e06245fd4c1396721c9c33984db04b6313c6098c8d17f2458602b90ad819a42b2864c06d21e2144a837c6730e4e096c6278cdd22fa33a427a805707921c941aa506d8d661d4c8f44ccb8b9a145265ecb3919962ff4339825b189e32f427a872709b6015c90c4ccb96721c9c33984db04061c9c33984db18e5323e8b0820496731c9c022803d006e2fc45fe835707721c9c01b803d008a19cc1ab825b189e2ff45f88bff18160eb40038c008cf30df48344673991e1c9c1ab8c09006e19e483786731a0e0ee49464673991e302433c906f0ce6332c83687230d9243243934673991e2ce433c906f04b6313c66d8c090e4e00dc1ab83ad19ca0f249398c95010a19cc1c45273847619e2339c6730e4d41be3938c8f06ae496c26f83b91a0d19e66478c09185219e4683906f095649ca837cc8f0cf2341c3938c09006e0d5c837823d192a14b467283ab251b332c101916120d949ce647825b189e336c02b83570952496c1d58ce5079201f49478354a0df323c33c8d0718521c9c60480370406323c12d8c4f19b60d5c35f86c720ea1c848368ccb075633941e4807d071141b639380370e3119e66478c29181241b4672807d0cf21c9c26f90c8a0db323c3938c2909be302401b8cfb192a080c03d867896cf1a548514b398a5614a464a8cfb19c91c9e393928c94d30b4c91840078792001c837906c8e4f4a5c3938001191e0d5c12d8c4f064619640eb8c6718b649cc62c9291075a31441ec8c5d047e15e41e480b518ae2ce45b382f714d14a5e3938357251a49cc94e528d8e4e303c0198bf48e4f0d5c9468727252e4a7662c83b918d54a5e393928d191e0d5c12d8c4f18ce316c62c83ad252d4a6e6098cfb183d4a6627a85128e4f1c9c6358c8f18ce096c6278c5b2532314494ac52b25294a666478c6704b6313c62d8cfb252f3174294929589ae13d42bc851322c61532393c727047a31423b0c3c90ec14a4e5f8805718391c9e9468c8f06ae096c6278c6718b6316460783ab00f631741e4852d07121cc4393876100ae2fd2948c3ad077231746358529079202143b0928fa0de0e22946cc8f18ce136412d8c4f0e321c7433a87230d1a1c6c3928c5b17ea482e02b84f524154a2e8549200a513010461b8bf2a50f163487a52858c22429a1abc25b043a0d5a939c04524e54a0e57282b316a54a062658236a4ff1794292526f81aa035c629924518c131e603d807d191633ec65f435786ae31e492dd25b09b6136462c525b999613846334c7986ae096c9378c7924b6332a354c6f30d51496e022925aa4fb130c2b1527787920d5263cc25b06ae49bc63c921ba4361dc263cc25b06ae49bc6278c79197a13d42898bfd006e096c1ab926f04021b1c34586bf0e4a313c65e84f524ed49ee06e8670a4db13a49365279806e2ff263cc25b06ae31e4937527780ae))) (q (q (ReplayFast.packedGroup 6 0xf46915311a4721b0a987c1c708614c360e384a6a12f1d5c388508d807a425c92840a5807a425c0524195a11a0e2a0c9c19303620652985c1b7031d4c264eb8b49056a2e22983cb5115fa0abc4ef515f8cce07948af530582ee0bca981c10b02122c3a980cb7508ea2df297fc68500d94bf62d781090f414bee22191c6a5f300d46a240a9a1e201b2052c0a90006029297bc03900da4306860876aa5eb05ac1775291a5221c623b9c1f90ee52fa619b8be8a45b137c9164adf8b0e2b7a93ac43b24e909ce26782728f2b13743ca52e98b7e4ba2578c72715e14bce01e91e2a5e301ec8d250ad806642b296ec4fd25b9323626b8c8c99bb135c66e4c7f864231fa841c47721054b6e08e92daa52704549494cb1808a32c22cbc5bf0b2d47c617d91f0a3df17f48f751dd83d647728a3c1e1228d466e0f5919aa277120c89d516583da4592977d2ef25e221f417b882aa5e30be417e880ca5df219c44c82fb101d4bb626c876a845b01ec295822ca5d7118c1d25193866a01f48c98670a5d313442679061005e0d8421852e7872603041ea52e589fa13fc32d52e38b5e0a62970c1eb09414b7e0318366a5bb14bc27184d280bf017c0ec52db84220aa2578caf118354b660f28140a5af07840f381e511d94b562b684d2a37311f41c791b9094a07140e4846f0ca20f5a969c58f0b514b4604a846707494b3e2fe826706160bbc0e682a2a59b13b491f52cb8e961e0a964c01720d132ee1e4872b99ae32ec39586c6a4bb00d492e4c039806080a963c041040519e602384ed0cf14b1606a8260a5871a3439652c1806e01548fd523589d6012491a52bf809241a25f4c0dd0b0e2fa28d2c189014d439e8d290e6a57b01543c852bb87924aba8d3d1a7014d097e373825ea12b135c84a52b989ee144a1f4c67107d21aea16bc05500661c64391868d05ad4ade1a9837ca56b136c10352b385a6435a958c7870ec94abe02d84fb06a948a602484eb245119de33b92ad8e6632f2955c3b509d644ca954c0970a7e0e9a953d1670c294a9615382a904d64a8e10984d2a2ff02fc8bf52a18d261a2294fc669065147e68b38616a3db47e403943f181ca0fc21fbc33f07ed122e336848b23d94a76303817705e14a6e17e82fb1375450e0329142a52f0c2c87c5293858a0aa2948d1a50a254a3607490f4a4ef080c877c07d0a5243ba939c50106d1425e34a9096a4d317ec23452318a660e8a90cc53f0749478e26b8c8d22f6080a8c9c069014142b606680a8a11f01f40514c07980e428a67ad0ad0012428a66ec529211d083627b8055041932f603e8529071132ee27a805706a90d5e27a8356997313dc8e64cb789ea1452659c5c723c532c601e80371a2d31c6118817305d52b7e06e826315be080a60ccc19095a080435f90710dce31c260cc25f246219ec36281fe8daf010416980d5045e1b5c838867b0d7e098c256820295e3305457882891831326683386c095e30a1c02284e104061afc83886e715e24a6c83a86cb04b6305c1478cb104c212cc25885810b0e083c6108009193132c612d800f001603741078c21095e163464cd10508aa0e2a578c25b05a62bc46384c898b1a118c8824c7184be0974259800f045d2bc6143828f182d29f6333876186561b642e9416582ca1d8453e4adf8dce1afa53ec24318351d860b2808b0e4e096c02284e10486305460680d5050a1d8460b4a2fa28e1a043874761851e080c35f86cb0dce0984258820f00aa2fc2307c1e123250d0e2708181808a080a0b2c08b0e4e05946578c19030208ec64441819872100c659858d081232d40c08cbb008a138410186c30eee1b1c39083310a561544305828b0bce16a42728343197108ae63f8766830330e402284e11932035410186bf17f61d84644833104b607cc02a8671010a32c42998403081632cc1828cb682cb022c0b28c7d18350596045872718fa30f40208c9d17da0a2c1238cd109be080c35f86c70d8a1b0c83886e70d3a1ddc66e870b055a035412d831905a614ac0c0826304ba08ac117860f0c1a160c149824d049602043b38a2f038607740b24301826a01ba0c0c0d504b60c64169852b045608bc1318301060609742a5824d049602042c185850cd2060414987a082cb0b4c38582ff03ca198c19787150e1e070c35e80db010217bc0b24a2f864603e417e92689443138402287188db31c5c3c6408b8e4e31646078adf15e2315404582871861022e62b8c5518a6072c0e880f3011605ec0d486d90812318a36cc5e71442182c67a8a7d18d6137402180d50662096c0f982d30a5628bc2d484bb09ca319c27b8be90b0e31841828c5d21ae31c436c430587620c125f4c2630dde1ae253ec4e90b5228be2c6840318c1288606a8a2118d61d84274862b18a216a416985810606098c373870894432884293852b1979288626e80430f29022e0218c5718aa100c2048c6118c616342f38a2118a21d840458c6b0a4e12ec26e85a90c161e52510cc5504b60c8c19282d314fa28845178a39052a199c2e9878d05961c5c4be81e5065d29f6169825b06460c9407b818102fa2fa453e8a8f15360a54837c6671993174c3c68717065d2fa662a8be904b60c8c192824b19920b2c4d34cc984b60c8c18c829303861c5416589bb13863246333832e95e3090c6074adf981e090c56f8c5304b6) (ReplayFast.packedGroup 6 0x1e1c2e980ed0b5e259c09089308de325c44b787dd0fbe095c13d8281035a02bc055910725b623fc49888f103ca4b8c37893f0836717ec0d946dd86261b7249dc2c522a51b762f685fb0bfa24ec17b815b12de4334387870305ca088c17182570e2a1abc0f082490136062c07980f711fe1236165828a836712344af41b18cd215a40d88253036606e48ea41b18dba1b6c382870f05ca06c485f543583da113ca19c66f094d50c60f8805518eb31d40ff542f839a074c04c542d89fa49faa14c33b28512c6e5208b1b05f62daa53cc2f914f150961189424a83b14e4a0e541789c2505aa09c1a328254f4e0f193d2a64f17ec993426b8b8209aa971c2b325c509be300826ea6a717049a952f58c024bd298bc5c7262d165e08d8596a32700cc8c943e9866e0fa2917c321245d50ae316828aa85314142695237807a48daa13cb5d16660bdc52f439f8a6e0e7a7ebcfd718fa3bfa2b8c4fd0ae150960b993cea847199493a5421a79e44741409108a83f099c88e541d8a0e15c2985c0f72615320e0428c82a8370b4c56f50a9a15207faa0cc4f72129505e26e84d91e61505626d84df09c2407aa09c04727614fee17b93faa8230ac44d7540f89be1e42a06ce6102663bbaa05ce9f02663eaa7a6d05d02a537e602b80551bf1166602b80551e9903be2cc80eea46f01ec91b5409808234b2a03c4df0405501680492af1e91500e317828a991f365c8008f051fba00e464792eca803275c21e8b88a7ff169c2cf92d4a177111c85d53fd974a0ac457e53fb82b6183a9fcc2b315d12c9e0ae815b164d4fde5af8a3f13922d74573866501ee0774515c2b326fd25ee4bd8a2aa7eb079415a93f0a7b7087c14553a98cce4f6c197497b856a25ea5cdd3a9087a10e45cd53f389b642329f8c669065d4fbe15882b513594fb60f2813ea7d7038c082477f826a3a022bfc6690afe1dfc85f52a5803200ac0fe93caa5470afc9b792a482430afc9b78121262e09ac95153e98b5a10629f3c33b06720dea9f2c33b06720dda515ca2b055e2632570c9c3055e2b825a3cb4705f20bf451c4b4794f60bdc5a34b1594160abc58a531f8a0a4c7a9f1c90912994f860e681d3013241729efc6590a7208dc9da808f03b14f760db82e2a7b71b642ea53d980b6083a0a1c10b028603b2876c47b21d92426484890b05f624d230cc61922d94f5e0ab82eea7134e245b0490985f20bf448453d58886053a8b7c56122dd4f4e0f281dd12154f462978562a79f0c1c17853cd8bde2c7a9e5c10505154f262ae84d2a75b1dec309512d8cb24eb4896821881df03bc1fa53c78ca21954183939784ce4e5c177530fa61e129a8b7c6510c960c4c8b748f1a78e23c415a82b312554f1e4a58903055e24ca9e2c97905fa26929e1c1c509494f060f584a6a77f16b449753bd8032009c05b53bb86ba019a923c013248d25ee4bf82b112f5269e4dd82b1134d4ee6183826718e14ede334832aa76b024c9d353b38cce0caa519c2f914652cf617b8b3ca763039408253af85f228c2999c50506d926d64da82b113a148ce9999232a15700dc85581fea75b01849cd4f4b80ae01547a553ab96a22e9415a89de961f16b42d78b0ea5b74b6c8f3537989264de29d4c9db086e27829d3c539046d4e96282836496432df452382fb16412be6085810915f14e8e96d82728bb34d642ec53a18cce19a45d2539f969a10dc5a94b4382ba056c5a1539d89ba4bda9cdc6590ca2192c9cd40898112021c0ec539ba20208629ccc89b110e222c40988690cbe12542d6936aa20f03fc1659106a52f099c94b9397839a0a9a9cac025020909be1379304a70f0acc9c3539383f607f4446930510cd4e469b7884ea70b0ad49c85059a70a1a7a30cd0590c314e4621e9380a71f0f9c9b6538d820e0aaa9c5c1c7054d49c62d6810b24e2175a9c4c47916b54e1e32f81dd087a03dc9bf52f5861209bc97a535d859605429a9c2c126a51df60f082fd0efa1b649ae538582ba1a029c1c4c5099615c2985c1dd26160caa9c0c0f703ca0bf423d877d26171c4c38a86a10d5e4c2a9bfc1090b5e4d0a9bec1c7085d4d2623d9348a6f7099c15353798b5a481a5f4c1f717d14dde1ac842aa6eb03dc9a1537382d60c249b8c26705dd4dbe0fc81fd05494c2e9858140a6db10f48f48745881e1d143a6536ba40e17c417d93698f26185a9b3c493210617bc9b2c7570ed14d8e27e8524a6c300dc8558cd6a5ab15bc96a535f84de0bba9aec65f0ba53ac675883fb1d49420684092d8a6b7011c0825359867e0cec21553578a4617aa9aac05100d909ae13582a6a6a709ac8a953518bea058c22f45d9a0c210c22eac5d90c6a17529a7c2f90be2185a998c431266210aa9a6d0f508e14d2e2f7815d2693185c8a6818ea68f03dc0c95345857e4cf29a1d2710ba54d063a3840ea67f009400f80c4a67b099c397533b82420aaa99cc10f08391be618f85b50df247aa99bc3e708394cd621e8ba4a6670ad41578b12a663046c1fa532f84ce4a5a996c267252e4cae0e682aaa5c70424971441f8b5a107a994d10521b94c9e23f846ea64b449c1bc532389ea3202054c05701524a62990d045024547b601b91eca63f0d642b851b3a36605020a1d08102854c760bb816f07e94c6e1fa842ea63300dc66b805721554c5e09082a8a62b11042f55313806e)) (q (ReplayFast.packedGroup 6 0x2ee49c289e699e712442498a6d23722972675c58b0b1a416a673c1770c0e0bba666c79d079f1c5c19641af870a18f424881bd036a18dc24983cf216a333424f93c119ce06bca4d85a317b506be85a8385092646e423f94a513ce0e1431e81bd036a18dc2498a5d18be0bd417e82fb1116222458e85a50b3a4a7496a82330b6e06ba673cbd913fa2dc4538847f18d22f82666c4910926112ca538bd8879f0e1466683ce99a717ec23f92610cb533368dc948e98d30bf462f43cf870a0e1e2488493172d0e16248838503920f3c1c384a7087e11045d047978b7611143cb4387870a07242538435088610fc2e58387079f0e140e4863d037a06d431b83cf2372129c8ee843f08861104252847f199a0f4c21381af18d133361e68463196631265c58af513ae29349c38b888db30cbc1f5c6d90ba10f462769040879f0e140e9865507a210c42208655070a074c1e8843307d6163419f83cf2356030c06081cf24d6312489d8cc70b5200bc27680b30781312632a838503a60f4421883cf039e477421f8443264e275c5c48a4d18922e2a663c4c109a216a2660c4e90ac531b617d8b1898bf11ec62f4c69971629344eb8b2508f60bec62fd1b121d931269c28b48870b317c62491b9070a10fc220844323ba10d432081b5038218dc9848a4d26ea275a62fc385189246e421f8441171131362768348870f12441c34c49870a10fc1c28435092211042218ba1070f27744538386985f13942d448a7856a2d3a1c3c491174219040da81c10c6e0e1a44ec56f06c60f6226ac19902090e361598aec870f4d0c07b8a5321a22e121c2c387071a19541c2858d261a10ba1c2c65526b215b4998835907960e142769069003250a21c2c491114e4b5427484e50e620e1426a8b9e871b0e1c24883d707b20e341ac8363185e22744538c4d09ca127c9e084a703da2e14243849113ba2d3c5298b9f174603dc2bc938518922e84882937c989b0cf424884d307222e12453c491114d30be19e84ed20d20d2400c9494913b0cf424f873109d214cc1d794488e63334c680840907f631348828cf6880b0cf42749482871b516c2c68404870f0e1c1eb838f07b20d641c683d906c60d641eb8397071e0cf4398889d09a652ac202c58903aa10ba1c6c4ed09d213941c68405198e33342bc849f094e07b423189df26fa4cd2202c4ed09d20e342728b870af2127c67e846307f633ca1c6ccd31a020fec2028cf708c634121c3d49f071a0e1c398c463093d13562bc8ccc871b527c2c6865526b215b42b794ad09a50e1e27684e5070e0e146608ccd0af2485a1c2c38d070a339c62f857928b90e3683a871b0e621ceca3a8a2118d10e1e27284e909da13546758cd31a1231b451083870e361c8c61790750d9208ec1c68cd71ad1527e32a94a3293d52b698686550f2e46e444e54ab8bfe196c1eb85bf072e134aa54c37106915146325864928a1529e8dc8bb6a94b124c5dc417182e200baa51c651079647f68fe842ea943073c1e68470a93f10b421581d30caa0f629bed4330b764df2195d19106555126a2484d2a93b121c5d9549b892612445b693c114da0bf4a4d86ad0e22451aa4dc491092642d44fc81bd036a43b2a4cc4871759525e1ad856f07b152561c884d2a9270f4c1ea86552923074c21951ab87a60f5432891aaa2b705dc8ad46038cda11fc9e193268bff17fc30184d2a91f124c5c1548d809641a29cac0152729522e27f85bf09a552260668790a90f19bc24f548585fa45a2a41c53309a552061be8348a123051c0a28089016d0e1e01f838721221c621c6c49509220214296838ca8ff19b424f547d809202da90bc495070a0f7c39d87308e5b485c396547b803e0412a3ac49528e90e1e24a8491070d51e60668c18810f021c04683d6870b12542488529070951de3468740870f01f41c354758af20f7aa2ec49528b951ce8388081045e057c33854718b0e0982a37c5cd0a3151b6294838a983300cc036425f851e07fc60c86bf0966097aa35ccd907ad51a619285bd0cb5486604b9218a8c30194a30546783da1282a32c64b07b1518e8238218a8c314341b451b58b8610c28b6c15b236a45b292cc3b524b116462ca85910cb55176510945d07bd517e0ee81df11f1517639e871ea8b7162c2c4865aa8b3079ca2746138bde11d430947ab817e1eaa654cca903b1515e0f6866d0e5e110c84484a308fe03baa2ac4e30a4916de2dc85b709a54f262b48780a24b155c9e442c9822a07b489282c90502053aa29c5ad0876175aa28c3590f2e074c1ec544f8b5a41baa26c7870ba5107e085843b083d512e21f835906f9426e84d93f0a893009c1d24073805643d2038c2fd0c1d0006039800100e1476e18491daa88f19bc225849ea88b0124a21c4e720d102c608180b10359510629983a6a74b0d949d2943f8a12196aa1ed2e50a4950ee2759068a87311342505437897241a2915c0b5091248aa9eec1e7065948ae18880ff0359475624a83210ad648ac12a5107822a052a34dc04104061a6c07c496f8b1a0fba4b3c4c50a4924c628085248de3122497046dd8b1e09da1a5c04b06950a66389870f0de61c0c9ee8298836717ec4a385fb0bf2193c2d189710dba244418b81b30b4e1bc44b382ad05620ad4498915311fd259e4b78967220e23fa4b3c6690fbe079421e93f10e26) (ReplayFast.packedGroup 6 0x2cfc58184ed00e618f424a81bd036a18dc2498a6716c629945868bd703da1e12533cb0309da1b64839801500e6299c25387850c92191c265858d074647f2533c6d917b22cfc039863d092a06f40da863703da2e5a36ccb0309da01cc31e8495092206f40da863709262f1c36c8bad16ca121c2448bd314ce2ecc63484a7286627cc32485a90b1a4372581c0730c7a125424881bd036a18dc2498b03178e2d945c786d908e62f3c5e98bb328662f445ed848914ce0bf4634934919fa27cc07982ad022e443a5edc073092a12445d64bcf80e612542489498976707b44f981eb18d2299a36cc49500e612445b2863d036a18dca3392e1093e27cc533866f0cda2f445e786d917a52c0e0398495167e2c0c2728bb317b607b4583849f0cde0dfc5ca8b4b17272e4c9c289d8960f01cc31e8495037a06d431b847d160d2f6e58184e500e61254250847d06fe2e025d9cb0309ca01cc24a8bd906fe293a586cb3f00e618f424a81bd036a18dc2498b0c96072f6459f80730c7a12540de81b50c6e124c5818bb316c62f5c5324bd989024b825ebcbcd08f631a417e89f1286a2f2c9a98cfd05622c225d9c5890b1a162c59f80730c7a12540de81b50c6e10bc86e81cd08da120423e8b97960e296a581cb03167f19b423f849e960718dc0da81bd092a18f4039878503da16a4337849f08fa2c1c5814b0d96c62f3463489f0960f2d5c5d88c6913c92c0e0f58073092a296a536cb63179a27c46348a64936711b4323849e914f11fc83e4785894e1284a1986270b5105d624191bc82e305d40b8476181ee10f49a14731999a1852202c5ff080a11ba1c3d1b70c2d0e1627685a880e70e140398647070e19bc3368497093a1cc4221843f086a46e432081b50c6e2e245a4930919911cc68dc8493176e1cc4679816d20b6463418881a88e63124c67b844d17050e161c391b900e619b4337838509261cc42d484ed09ca0dfc5c146d9856a0bf436c92a727651cc61c391b900e619bca288b8900e619b41c391b928a218f40de81b50c6e1cc43c292e10ec11e1631e81bd036a18dc2408761949a2d245c58c6913ad1cc639880730cda0e1ca2891b90c7a06d431b946708e612045268b4917160bf467e473180e619bc1c3945123720ab48b29308870f01cc3368731055a1e142e583850c9212442d488a7070e26cc21f8760870f35a42268386914f139427680730e621e141c28491114e0dfc1c348a7855a19244d994510ec3229c4ee47318922124c3988b970f0a124c03984910e622f5c5b686d90cda172c1c28a6d086a1d842d4827b09d232b2536ca6d09da13941bf473180e612443988b9f087e5142398c7850c82124431b8731086a10fc2e9878d0e2e2d3c0da8637065d1cc60398785070a1244a288b4f14da13b427487310db319040da86370af21b62536c0730cda1e142e583850b5126ce221811703da4ca40a7478580e61e1424884930cde2f623c2c073092219bc3c2945117411e16039866f092210fc5d0438580e6192c32484910b1e1634581866f0cda1e1421a8761070a0d645d0878500e6163c581866f0cda10d43b08443092229b4156872f071b0e3415a82b113650e361c689ce94db01cc336866f0f0a163c58184350ec21924325858d070a0d642488b07169d1d863248641092206d431b849317b62db45ec8a6d0ec2124c2488b6d055a2c346b4478580e619b43378b030b1e192431e8491036a18dc249878517b62db45ec8bb328ce11cc5368cfd055a2c361589153161929b6248849305ea0bf417c8a6d20962cfa67ec61722ce4eca5d9c49309222f645b689f91ad210f4583c641036a18dc664478580e619b43378b030b1a12f4262864b0c920e141ac842f2112437429281c7094211cc320863d092218dc5d08b9f17462bec4ee82b3087a174c67e87850af24eb2581c0730c8e192c2c68bb5071e2ecc82d846d038a073c1ec86490cde19b4250843516060d642218a4d097a10d458184cf0996048421a81b50c6e4fdc68089ef178a2c1c07b82b526fd340631e81bd036a18dc17e8d051a02317c4f64d01886a19046804d05960a4e144d64c4986de3132581c64109262ee45db8a5d16b233dc680935316052ed61e994a107ad2ece5d980730c4e11cc24991b909022ee45da863d036a18dc2498a5d16b20bf4196916721bd2ece03986270b1a192c3238649070a0d64a5083d7071e125c84490dd0cde12046244385a9220f620d7c23b253901ce1c28bb3228a33cc1c281af1766341403986511a1212940e281ed2276470c236858d21ea00ac2d392d4a277190424881b5038218dc2498d6926ea27e2684c07317660e14248849308fe235c46a93fe80e72ecc1c28491092601cc23f949c80e734241c281af1766172c24f84a5038a07240e581ed07ae0f64a2d8453067a0d6c2d38d690bf60e5c236807309a535a6248849316da0ad44fc4d099a12169c5d94d0997660e1424884931a122db4445888908fe180c6698397094a162426981c90a120f62684c641035e18dc1c28bb31a0a174c3c68717036a0cba682c491092610d421e84a7093e07b423f89f89a030ac43be4bb3870a12442498d0121a247745d94d01870a33cc1c284931a0246e468290b51705341668091b9035e0e142498cf69a0306bc1c2849109262f6c5b6938513f242d45cb4cf796b2)))) (q (q (q (ReplayFast.packedGroup 6 0x19b4243849e992702ac9ca4c899dfe0a24730439b87360f5a631cdf1030a3992621c3af2481112608b85bb089210ba611c5c72675301687392ec97ef04ec9334bef80aa2fda376c50d04361cbc10c46d799b208e417746d3a586499a354c58d0ce3118c1fa455185820a2a228c45102a112ae0f68115058a054a1c5c1090d524b8a18cc2f72199097e2a886d321ad08b60ad82fb032106060d4925f034900360c08ca1001a0a04621400d830232849228ced001a100467c400d83023284006813106460c9492f84ed0b1e308c13b8c63002e1bb41a88cff0d7233820c0cc63030232d40068131045a324c18c838b1886010492f8c2300f6097c25586d68717003409892ab24be092218cc1cb0c9a128a116c22d007a08ec611422d86463364670823d045a33fa120c07d234908b60c08cb509be4a141018cf90d8e1a5426f800d0262497c611807d17660e2c6214181848a33fc11c8c9318c6090c61191310d8e1a548638c04801b003467f824518c60604650804509c2003467f8cb504820c64116825f84061afc373907100f60b4c1178adf21ae12cc6768ce104c6163423180d107e909066318181194232d40068cff008a0d0412d81d503ae072c0e88c2302ca090464982d304be0a1c654431999f2318c02284e10ca6074410183ff08161b1c6768c430d2a4824978846f19f6324a116c23d192500360068ca1030349141408ced0806310a006cc63001a41c435f84dd0301003663186711926137402282030d861ddc006809b0682059466a8289196a0b4c3088adf21ae33e46768c8919c100363388c931846318c5e58cb500f600fc29584dd17de096c0ea81d70632072c0e8909320e2487c11682df05c2093489891370d8e1a54053828519520a3c0064bcb97964882338c671008a318a338c239196a0c8c66c8ce109ba19c411d8c2318c60e2e03e8529226244dc35f86c720ea1a541c580a708aa0bec9048adf19d919c611c8cb506463364670834118860354338809b02c919c6198825b03e6308c03e8183014e1a3c33880551809164e2c98276995b12f42b14ca7a466281a64ec1cd05dd322e331815d08f2183a642c60126bd31e62de85ea98d33a3c2018fb08d73137c35c4c5981de32ca61ec883110200ba3fec7fd0ff600ba60dc72f08a52ff61f391e897db07948d04bdb81ba51c25ebc4db04012f4e29983a48a3f146c28f84d2979f193c1774af195e2303a5e4d32103b12f1e0fd824897270efca2083c4814300f4101921d01411c9e7d58fc108063a2235cc03d24ed160e2c18bb7087227b22c1c437087a279a2a5cfe307923faa15cc4cd0982158a130c4c309761492114c5bd054d083e13482a28417199c085908128a505fe8c781a481b311340a8400d807a07fc35f9071045a092c29584df0d861ddc37386cb0d9207cc846909d03be198406c820f001a01645e386b881b312c427c82610ece03640e14131841632bc11c8c8b048a33442958243183631e462c91310d7e41c411786c30eee1b1437f86e704b64314125824d09be00f418981f317da0c64192827f05120a1464e8c3d194e0b7c17080d5051e098425a85830ce20164114817f02621a6a114c1c30e2a1d9c1148af3217e152a114c6630cbe0ae2105cc5904b60c8c1058c8b19b208f411d8cbf19a2306c29484df226231e401e91370d8e182c34a8bb3014e30f40bd82fb050e0a046778b93194d082e62c825b06460c9410582d3193a490c3938cc318f200f419b8281187a035c5e4420b864a0c8c5e78c9d2486330c19b8c590e4e00f463c825b03e607fc35f86c720e208a411784af17a6082c33e80d10db92f4e62c8727007a096c0ff86bf0d9647345fe4bcf979e316493c81ff18b12f3e62c825b0d7e1b9c5e98bcf194d2f4e147825f000a09725e7c6bf179e41c4872828702c92f3e35f86e70966098c06a828718792f2e83886bf22612f26a188bfc978f160c3d04bb38076060c0534b9789be32148984b93851e32725c7cb8f1d6a406c2019036971f3ac420483fd20292e368c4922496c707d403d8670961b03348464b07a3521daa581c4eb24811e161d6947c8db3136c66b917b196d19060b681eb090206a231ec4750f1118de23b91ac8c6b1d543a1445f8b7610aa211c6350c660f9c20e845f03831d5c3a641b5a0b20502039c6d9092612440398495036a2f1c21f8b8e836b1b6421a80730c8212540da81c10c6e124c31e847d084610fc225844d16c62f2c4f882b50ec24d0c2e98a6501e61e340f5816d03521c5c5e482f5276d108e24a807316961b643c284410c7a11f4211914519d616a427684e914cf02d41e244238db21e14220844300e612542118a6694db09fc3974a67972a2e4c52744238db21e14336863d232e0714453842322de334a3c2c073092a124c5c6463d8f0a2c0c039863d03d645148ee816d19d6191c23785a9097642e48cd8289034d18f63c28b0300e6190424a81b5038218dc31e866d094a07b452d89e516ae29b45d7463d8db201cc31e8495037a06d431b8a6708862e5a581c6d900e61254249844117551e162498637036a06f424a863d00e61b64240847f0f0a293423f86d914ce110c5834a6d856a1d82533c493092a01cc5d54785887e113453646d996061b644d9847d0f0926ce59f84ed0942127c0e2866f24aa26ca3c2c6d917b2) (ReplayFast.packedGroup 6 0x18dc42044bf8fd606d405c82ad06760cf43e187e3105212fc31bd3c707b512fe331801b03720cfc19e915b017e233442d8d0104ce0734443820908ea0f9c3d4875b0ebe1b8438b8251065a088c17a82ea836b20bc05d87c680e316f4154402d8d021aac0c54029892200a2011c0390f99006e19d833f003612fc3368023087e225a014c0f70369008e25f8769113d006e25f8769228a21c403888b700363aac44f401b903a00b4011802900361ff408280f70fcd01c625f87690c6e451440e815d10e222e481b88d700e200b4011802900360cec19e83d5107e1f5405c832103be227c75587fd021641b2438d04d0c6f18dc19e833f10e2456c45e4fc1900a0e0a267c3e7083a06dc3d444bf899e12fa7a5c5af0562174a25fc4bf0b513c4646181c10c793aae22693e49d4f11a4475c1c511cf191c252422b892a08aa31bc4cf097e16a481b863691c316b49b28788918307949f8463791c219b48a287690c6e129420b81ed118121a63338868918301c43338805005a008c014801b103a1ff423b82f710d30ad498546378ed218dc46043cf8cce1e241e7875e8c6f1da48a2881d082e01c4332876911c2058c2fa82f703c211cc01680230052006c3ea93dd18de1c5407b870d0ffa21a431b48e1917a1da619c833d090e1da2461c3e7267120a62b487c28fcf0cec19e833f1d560f24753407191863c44414847d11c2121c47585ef08e60ce419e87e703be01c41e08543290a105a038cf11105211f4470815d090e23ac4738473013601c420b4f1186720cf446183bd048e0efa419c31d064220ca784d1f9228d3ac61838d6984ce0a2a473c6610cbe239a64ec3092381235e249849111ad232617d912090b70cec19f885b196623223edc33b067e1f6a115c56b0455322e05a8a78915f0bf464546d58b0e1b52228c1cd029d0b3e1678450900b10d49f28804913707b464e48059136201421b9435115d201640284390ff1201621b8805086a416a44dc89b086a4f944524829905212244614c9d8cda129a402c439100931be63793dc913710d49ac864906760cfc44bd30d0859224e0f0815d031d223e2f786630c2d222e8e991f0910f16f415246e9851e2f6c37490670e091b5606e82d304c61b5486b488382d60baa434d0372042121c8274837863e0c6c15b481383e200f403e91728f6700dc3b5c4df22c10e0e4098c7d10260e0c14683e9057e4f9419c833b067e3c447778417113e1ecc3b584dd22063cac4348f268f67015c01c871b0e461c74365868d0cea01bc15a92111e5208743828ec4898f099c15282a30c9e32721c1c81307060fa663e8d4c87074f944098855106e1ecc267802d06760cf419f8039098e08747a5889f18fa3c647908f111d8a3bbc27d828f1dc209dc168904b08ae3c9c4348f2b09ba14a43b5871b0e4a0e0c1f44869877637b406687d0898f4f9442a88370046131c428c219044120de15682cd059622bc20b87f90b5e079483748138672367419d900327ca204c7d582cd0596087c78488af082e1fe480c803703ca081435f8725289e484a409c41706723c2415683391b3a0cec80193e5006e07fc363868b24ba499c74f82af056a215445786d90b7a406410e828105490e0e1c192ae8fef07949d447cda18201ba382c4fb27b1105e20b889b06720cf438288830ed315841de4705882e226c2438882882f105c4098339067a220c24480b5077d105e20b81df0f99105e4348417112e197c75888831ad220dc1908fe3110e1da438291f104ae1e7c0ad8893067a0cfc3598fc11116042c08787f710a23fac447847d08d2193c49d4feb906e0c8420b88971fc6197c75888831ad2221c3cf886902b6224c3598feb1f820b440bd860b08f24e627f5cfc1111621a417d8417112e220c8dc888f19f711e467d48878922125444791b9110d21a67f581dd0fee21a44459021822e4162434c417112e197c6b4883706423f8c19f833d10d2456c9b3888e9fd73ac419f833d10d2456c447815d082e225c32f8fe3106e0c846b484910f3e224c3598fc126ce222a7e0c10706760cfc659905910a204243fb4eb1867a0cfc2f88eb09ad320dc19d833d0aca15ac1e98886912720dc05d87cc882f220c4498fc1111635a444784170f9935a6337847d1ad1105e23c85ef02ba12440ef8837017615a4330832106760cf419f908307ce4d9c3ad87571fd61ad437082fb082e433c1ee8735204140de23f9036a0b7148c9f3505986760cfc221842ca0970cf419f886d22b622a23edc7c719661f6a076c66501d940de19e833f24d13fae3aa879321bd3f8e19d833f0b5e16b44288cb3111534162408d049f87112c6504fc18b7611049ac4eb190d217bc8ad888e9cc307b42524d69a786470a684c2b5289d34160b691c29a03099c1144cffa3a642c267dc5ef2106197c3aa936882cf059c07e81a899f3042c350874f25b2100420d4b459d1a3ebc2018fc28a5f14bc298865a9643157c2ac84d294f30c440d64a37964229e451b82fd168929e617b8a7899ef068c9704cf3890641f2677c7770a9d33b633793c099c33c2479084031cc1334e2c683f499a3023c04885409993195432585ea873703041cd4cc3a82a505c78784d71e1932fe28485bb06d932d601f8718995f07b42534ca9a5a60a2a1f6c0430e31046e19d835f023610bc1f684d29943)) (q (ReplayFast.packedGroup 6 0x122c12a83210cc606f435e84f903f6055c175825910c221e42d7829505f23b746b68f85006e320212cc70f0db606e4245825303fa07ec0ab82eb07ba08ac435944b10e508ae17c82df1ada3e1406685791c1a091c7c3419383fa07ec0c9815705d6219c0ad8163101e223434c919a8327033c12c88910cc2122c2b487cb0176064c19081fd03f208ac4278c230fd60b1444488950fea124c2d6810b0f4108ae06782591122198424585690f9602ec0c9821f06420b2c16687f5112a04242d792fd0456124c4428889289621fa12cc7cb03c60b2c3fa41938bda17bc2f89392819f122c19081fd005607ec00c828b019e064c44c87cb1122219c05d85690cc204fc17682eb0fbe0c3444692090bda055c427880f092202e48dd8889020a11246634193819e122c0c982590ac615a433481fd03f64bbc175815705da17b4145813f24121f7c2458321005600640828cc70fc61124172861503c20bf43f488db017646ea30ac48b06421eec41080bb03ce46ea2b1c82505fa23a2266c70f09160c842b486690d7a13042da87d889831c3c36d8715064202ec0f38781052f0a5c0e142e58926124446a425983f20c3466382210a4621aa0c9c1fd051607ec17280cf03fa0a2c079819311d21fa443e882b0cd24f7409f871511c61abc23b88928327089438a87110d5e1dec12c847b03f6186c3ed819284b32034412813f23be208a112c66327ba451c3dd40cf83fa0a2c079848b03f207ec067889911d21fa42b4866903ce13049ee87150d5e0894415815b0316026c12485430afe144411042258916033c3f488e9113219a40fe828b09824f7438786db219e08942b480bb04aa1c4c35081e70f6e03cc0fc80ff100e331c443886502120abc7bd8ee5027a09643f744c19132079c24580bb05a20c840fe81f925de03fc4038cc7110e219408482af23a24fc416982d90e2a325c0e140cf85a2130426681fb019e18549778cc70d3209242b1879d83d612243fe4699816a220230ac0cf112219842f881fd051603cc30a880f0172056c9a4461583fa0a2c0fd82e5998e07ac3fe81a309120ae412440cf83fa0a2c079866305f21fe4067879d0e2e4f7419687bb03ca03fc3dc40cf83fa0a2c07987f905f2198c2f881fb0c2e18542a18249100a1eec412854703ce026c24582f90cc61eec03988250ad202ec3d785f1065a1c5438786990db61c0c3e880cf1046095402a920702c60b8e17187d505c92016239819d198e1ff633784a48fa31f443dd882523720f7440f47f985f2198c2f881fb03c2451c0ad87150e221abc3bd818b0fb618523f7c03728611f8e0fe8865051603fc3f147eb83fa07e416388868e671ccc64147e78b0e29a456f47e3909e0bf440547df83fa07e40fd82ed05d6193c99547db8a86026c12447d5844e1a0a3e8c4c1099a07ec2b193bd04911f3616f87c785c20a4c14a87a08f8716ac15547c18f961f2417b87ba8f7f079c9f847a38fc21f2c3dd87e90f92433423d9167269d1e5687a88a68dfb11f41d346ab85f24f7234fc1c10f1118ce2da8f10891720d4245884b0c660bf417c8809061a20c2319c8470916212c41a86690d3e20241868311106218cc2f886150f3a1c5c94f883503fa07e4156828b01fe1fbc66382af110e20b234fc48b109620d435588450d3e1232355c835108e122c4258669027e20c42f8847b1e111a7e3ce8717228d123623c888e861b07f40fd830d1105122e189848d108e1f04404883d106a122c33493dd0e2a1abc0fe81fb223a20c40ad81e10ac22f1c04d818b01ee47cc3f7448d862e20f42b080b5178d122e41a81fd03f60bd488e883105ee20242d1884909161fbc07f848c891720d415a843d0f825164421848b087e20e231bc313049118ce0fd8543049202d441e413f82ee04fa30ec1fd03f60c2c88e461b8c3a18cc30d44e18b5e513220bc4e125790e0e2ee85e30cb50cfe0d1808d22a10cee27b84db0a290bce33191f9065106d601c8794827f07f40fd860705e502e60f081df0f95006e40283830036113c16685e50442082420b81b5027e02e43fc883b0fa207942b491cf0f010ce60f2909b25b104fe19d801b067204fc45542c9889e0b2219ec5b5118502e605c81b50ff2006c2278fc08613056c62f40b9817206d619d8339003604fe29183788173201405c833b067e20cc0da8cb3061221b43e8883b114a0cf40f180bb0926042c34086b30d3e1d7c09f801b01ee168c40a88b31a0a18f445444bf8dfa1b02184c83b06120824095813906760cfc0da8cb3017220cc43687d1114a124c45580bb0ad2095437181c3067b058c0ad88a91a0a2052184c01b100a0e0c15685e5044106d620b82af10a902e600d8805036a105c15780b910a906d62258382817318dc19f833d22b61f7c156801b1a0219bc0e387a30c6e0ab400d85bd252e340420b80b906760cfc6598769097e0abc15687db0f861efc1f38309036912fe19f833d22b6235c35588b303ca041c25f46ab85a2412a31bc6ab0c6d1da6337844b26ad1aae00d88050706112c1ee88aa8c6f0ab400d833b067a34040e9863700360cec4028339070617941bc88a2897f0c6c0ae8a2e836b006c1338887041234040e6880505d6088c12786df1d621d1c079840e8173105c0f282af055a006c0da85bd01724a5c25f40b981720cec19e80bb017a) (ReplayFast.packedGroup 6 0x2e604080b901da1eec407821f019e4a9440591650b46208441382b1037b10dca2c40ed81721eec24580bb037a03b40fe81fb0102447405c880d0642033c40788251016079c2b48669217e1c3c03986db219e1f343c041bd81da02e43d781fd03f6020488e880d09160c840f781f919363d4c76e8f331f0a089c26d824d09ee080435f80cf0d76203c41287bb101617cc2d981e70cd24812076c1fd03f6020488e80b9101a1eec4078825019e202c334848b0ad2079c0fc8221055a474416d82d9037902e624580ed0fc215a411581fd03f6020488e87c902b61f043e580b90cd20c6438a870f0d5e0964079818b013609242b087d284b307f40fd8081223a1f240ad87ad05160b2c12c80f70f710966381848b064207f40fc81fb1cea30ec73d8e6b1cb63a6c69582e109b6015417186bc845708ac24580ed0fc215a4288808103fa009c0fd87cb017215fc10f8543254a0a2c12491f322a108ae07681fd03f6020488e87c081db122c076826503be02ec04081fd03f6447419081f90456308c14c82c510f223640ad849304b21a04387829a84b307f40fc8c2304b22362162c1fd03f2308c24581df017602040fd911d0642134401585690cd242fc38780730db6433c3c082c50d02055c0ad879510ed0b16245856903fa07e4611828d0642041c15182ab0b561af416281fd05c23b7410f8f851ada32e464c8cd6858b07f40fd8081223a21dc43a847f02161fcc886886a853307f40fc822b1846122c076826503be02ec040866d03f64474190849102ba0a642b48669217e1c5438781c3020e0aac2d586bd0bea21d408587f3216a21aa14cc48b017607f40fc829905374f741938667055a221c472429983fa07e461188d90922122c190871503860966083810b05460b14400422b891603b413281df017607f40fd8081223a0c840fc822b053612440ae82df10f2218447285f50cce0ac42d793dd0e2a0a640e181090526096216fc15d0922115424581df017607f40fd8081223a0c84268802b0ad219a485f87150e1e070c36d8703219e1e0416f82e5109a130414986bd1f0611641fa8f8085cb122c2b490bf0e1e1b6c3c090cf0e0619a424880bb010219b419085f521621af43e388630b5a217424f843f10a50b7e0ae849103be122c05d81fd03f6020488e8321090e21bc42b87c721610a6e11580ed04ca020416f80730536122c0ef8265217e1c3c3348569010219b419082e511be217c2d786bd0bda18c42b088ba85cb077c13290bf0e2619a4040866d09a207f4015801902be2cfc2528435038a07b483e93b121ea50ac21f82ad10a6138445642df8102218447288dd0cce0ac42d793dd0e261e1c2e98435167d0a6e243847f117508ae2d1808082bf19b48ba40ed84ca077c24580bb010219b40fe81fb223a064c448822b0136091c9de84870c62462c2f685fb111a1244076884f02be168c44a415f911a124424585690642134401586650b5e4bf48dd87a10fea22240838443263503b60fe81f91846057c3f582a5252622243c58895055a1fd421d80ec845702040fd822b0491099613282f701020a6c8f988808537099417b80cf109e22440ef87f502124a9415682cd112a19942d78760819f07f401581f90032033a132c1fd03f6020488e802b03f20064132884d019f0afc067426583fa07ec040911d10ce09943f98109055e21e424581df017607f40fd8081223a0c849f8870f00e60f74340886f10e605748dc887684cb07f40fd8081223a07b48cb886e84b33cd4165880084571584440415f8102122c19081fd03f21abc0e18191020e057a0c9c86702b6203a0afc2ab08e6462a067c28b22360412040c1fd03f6033c156821f0102226447487e90cd2079c197807307ba22c4469944b02be21f417682eb0fbe17b40ab84cd10c9057e04080cf043e23a43f48899091615a433481e707ba234c458944b11b623148dc88e300e602ec19081630bea46ec12c82c510c9020606781930102079c0f282cb0f7102060fe81fb010217b42f785f105da21dc43c87c907ba21bc8dc88728103033c16581930cc6033c156832f0e1e087c245808102be08ac132856904b3122c05d82ad065e1c54190825900e60f7416381c30fe2214c42c810702161e5c42e4265857e218212cc48b01761c3c38a832103fa07e403983dd0d7a070c2d581070556218c42988590b5a512c42e422b891607f40fc87e10f8a15a461187df0fd61f643e493790fc9057e0c98663019e0ab419780810e261c5410f848b02be06f43dc810918fe1f5c16687e509c21f3c21d944b0fb106f6197870f09160c8403984c10d79058603981c282bf122c19086430ad21f8440080bb0212070a040c7130de6064c06782ad091607f40fd81b702ae0bac040863f0ad221e43da82f902be058415f88610536093476687ef1ac102060fe81fb02ae0bac0de81b90e1e1b6c0c98663019e087c245832104aa094c35e84f9010208ac2da85ad0b620b94132830d05be35b48e68c9904b10c3642687eb10f509960fe8d431dba4734366826485cb0be415f884c84cb0b7c06d826484b300dc0ff422b8e1e1b6c0dc848b04a607f40fd815705d61f6443a822b11b1020638786db0372122c129808104aa07f40fd815705d609643d687c905f2057c16f8edd0fde35b212cc1fd03f2308c38786db0372))) (q (q (ReplayFast.packedGroup 6 0x3a5a3bfcd7b0efe3e7a403cd65026639da170c2e120012016104825b03b2134ca31419b8342066c0ec480184da00ba375c73d0dd509d613a84928fff3bec1e48ef88ff3136494847f380aa13dc86447e9953e265c15a8ab681c7038c01747e78fce37cc26b8df08fcf136c26f8e528fcb24b44ab82b112811f8e04c802e88d317fc23444f189e207fa3f0d233136a329a3efcb69055e2c2a038c071055213fc29247dd895610b23edc03d211d065629481948fb32d2c1ee8b508faf49445b1868e874f14ec1d347d58c22153a12fc52b04bd1f4e2ff846e82e705cc3e8c16f005d1f3e04a83a48f9b0abc15a8b048f9707b482a47c9a53a03ba3e3c6ab0bb114d6737853507811f16336847f09451f0e23d86168f8307b408b93d4845b00e411642e19d3a365c7f4925d0d0e1b041708f048f774c5c1f947b9887a455a3dbc09303b117ce15f85f28f6b0e8c1d0853b08d91ec62dd84450bd51ebe3d787b1027604d472c47b19a8204dc69247afa81a35323cdc9670b511e6626f82008c2f197c30b438782b617c41c3476781ee0cae21e8a2a801f078417b832b22450016007800501451c1e01e803b1cb11aee25783888143060c05044fb89f61aea381d2bb07924ab439446ef8d8219d494c46198b0e098a2b5c51d0925133e01b8c4e89171b9c5ed44158a020db2155c2d30fcd0a5e20a90ae845b0334583419383262962112c48923e907be05a81ac838715bc2b6805883274ebc51e413fa53625f417c897e821b0a1453640d38f361c343cc874f099d027e2da933880b316942ce849280570204015805906261fa202cc02b027e020418883070626016443e882b11d2056c0f3848b0176020417a832103fa07e42b48669219a1c5438788c50db61c0c3c090cf2372238c24890b10bea070c3e386bd020e1f0c432405981020c4c44c402b81020bd401587e10f960c4418387bb044a1f2438885f10ef61f4c86f813f08f246e43ee402b805604fc04082f506220c1c02c8891104a21e40f3809f2372237204fc663065a1c443bd85f1013d0166040813f00560c1c18883c705ea122c02c880d10ce433438a870f0e1a1b6c8dc90cf10ee1cd48a040598cc2122c2b48081027e0c1c18880bb078e0bd419081fd03f217c42b5805903ce42fc38a870f0e2e1b6c3c080d3104612440b181c30d7a0a5c08385ab0556202a069c47b03ce020417a90bf0e221dec2f890de813f11e430b40598cc2122c05d808105ea0c840fe81ef03f21ec44078193111a077c24884790e0e1abc38681c3045a23248a087a901a6027404f86190e6e1bbc364801103fe01640868bdb1d7918666418cbd0c311c1e2f88661091615a419086e30e0e1d9c3c091f10b560a5442782bf272115ae09f91b90057122c05d808105ea00ac0108027003222fc18883070ad2198440c8c3d10de077c866815b0e2a1c3c38b86db0f0201cc2f8848b064207f40fc9207038615ac14bc2970f3d1eb634792248f4737840668d408f2f17bc23c82f2892b19bc1eb83d30392129c225844106d504fe09f8081119e22441888313060e209447488790be2056c24a456b8b564e3442b413f8ad61f4c3e7813f0fd247cc65091971f861ee421a843f03b61f943e58d090fb104fe04082f50f9604fc3f2866f089650d4676849f0f721eec112847308fa03dc38a87dd0d5e224a09fc7cb027e1eec91584890f724b840f282b5087a10fca2787d8827f1f2c330860b01020bd40bd91470f461c4409f877b23be1f722b5c3dd116a22842b588d30cc222142b588d301020bd40f393dd0e261c5438887870d5e1dec3d787ff0f2e10d421e88d10cde1eb23d7d22b091a207c23e830d11951e5e04082f50f2e2344337844b0f5b434424f881f08e611f407b889311951e5e15a81fd03f2513c4638f4b184621622b5d1f31942465c7e187ff086a10fc0ed88d1110a342446344c1890e0f0a24ac7e1104a077c245856b092a020417a832103fa07e433182250e2a1c3c63f86bd020e16ac26082ab10c11e56266814c80bf018c02f478582ee181c183937087670ecc1d2853b0c6107a60f4910903491dce7d08f9d07fe3e5a3b0c0c3005d1be611986ed8b4e124a34fd31d21f10d362738049075a0dc41a6451980ce00ba28bc6e50f1912a60f88c74862f0c5c0d643018a3212a428b4035806a0c02282c505287d116e34f833c83834fa40e0845a8037006c59046cd8036449228fc01b0a3d101600d84048bff006c2ff46ab8036522a0b8c01b02e105fe00d817e8d33006c8c745b7803616da335c01b22b9190e00d8f4c8c2b006c9f045f780364a8a090c01b024117ce00d92da8ba7006c96a45b380364b722d8c01b23cd15fe00d87728ac7006c335415580360552283c01b0bed13e600d907689a7006c82f44cd80364172255c01b20c100be00d802e8927006c269448d83da50e222cc0f302ae063a22ac1fd03f20b0488d444983a2196a1cdc6630d550c3617e848c8617019437642e589ca50b212cc4d104b103b626880ec85c7113425542e189b64b1a16fc08d0f09083e27394a88233046410742db88824df216cc3ab16050b16275925885370c2ca0f42998ada0e6a139c479269509960ee90ec84b317049d1422b89261be2113c663269d07ee15a915e81db170413940cf8a0e44b205cc0c32775020605c91450101) (ReplayFast.packedGroup 6 0x381c0668d6283d303fc0f44f67815e02ac26690fc8f6f023c3db4d6d8262022e63e808a906b46046b645bb8b764c522c8c0170b210ace1598ad882f30dac41a801d02f13d7e1eb8cf901860daa7a9cb5513c60abc58047318cc61cc23b5c52b0ed5216e0e681cf10b53d364ab82b511ed25ee4bd8a2312fe0acc5244f4ba1321c6243ac1d310e93cce04881d89e4f3fcc5ed8f828f071e0c2e74f259e4a100c7334c6998d23f12788c039008a350275fcee91d963afc42e8eea9e133eb463e8ef09003509440082ec8a2743cc289466b815e02ac3354edd9eaa3e6c79a885d1f313af611993ce9cef39dc05b4eab8466124a73dc0fd0afd39de04682350a8130ee17b83ce915708e445545198132185428c49c59f2e31f4772422d89ba08b242bc0c5208904fe09f885713aa0bdc4e24b47968e30ea25fc2bd097e080a70cc9eb1c1f23e41ee89e49c1b13b492a4e0b9de631f47d74dd39dde31f47d54d91a5ca124a6b6d17709250e9e04683a69acb196c28285c89a3b004ca3d4d09904e0a92682c6270cb5340629c853d210d1eee3dd924281cf039c13b4cfd8096510a412c825220933e62e983d2998f37cc0c18e66987730ec59182fb16fd1a8e37086a2997b2e2c5a482fd149932b659b8b6105ee298a653c60b22711826304836a8b2f165c1e04c9b9ff615e47fc4c9996662d7417c8bc2992f3c2c63e8fd91d2210047ea4c0389b613dc6014bc7892e2f1c2474b5792860f745ab443b88762d625b8cb71086e10e44e94b7196e210f44e6443b939210ec5af4c7f8e4a4aba63dcc7b18fa3f447e98f3d10ba3d7a63dcef91d9a3b0442e8efa98f339d47358e9310ba3a5259ec2fd167928562b48567142931de2bc8f0c987b31f461e4c759f16404480686d51ecd31be71b8bdb1c1d317e72d84091ded313e7bf8bdb1fa930f67af92371c45308e6118e39030e373a61dcb471491308e0c481831d411826304850497930d6c1c8849291ab073446a417182e211c2458c5ff08d920fe32a883e81cf039c4584bc78bfe196a5b2ce6f07792cfe3378c788ce34bac2658670964314ec1d24b0ba706516a29dc5370a7516861e5945a8ac716842b14b0787aa0f4c0e481d327bd2c0e19285bd0a5d2bfe25c927c8fc71a643f14485890a06b2173c2e715e34a0413b4a6d8b7a16c229ac4c30976132c29a4a6982d6228a4dac9b519b128be90c8ce719b126d667392a8936333641e046fd8dfa0f12052c4db014925f617e8b1692cf072c0d248e9a02e31f479348e58ba60f62471c5ad26cd237e23e84970c1221f246ec2a50b8216a246dcbc516be0bf453048d994be2f0c17e8b5c91af132c65648d5838e06923b3c1dd0ecd034e23a80d28f4f07243d3432b8cbe0caa0bfc08102fd234e0f288be91a3137c66a48cf8cce3d2a105c2b5041504862e38120867f0ec419f446388c60ea425d83a5004a12f41fa48cd805600ba43ec20910f9232e0ef8c6e8053077401448c783ba317a462c039160d204e19a8812918710e467c438b863e0e2a0fac1f528e522fe21b944e90d310f4434420b8876082a45ec2fb22d916c69b785b0917700bc13ac16f04e922e645c8e8307fa3ea237ec6fd078122e61fd84091d0d134e153936f09a5213e42781f9054522de32f8cfc8cd74dbc33548b59752278c15a8b5491670e345f242f1856a0ac44dc4275810209d417848b181d607620a7c0fb029d0bbe13682ea84eb08cc13a82ee914322846c948ad899614f442c865a915733646428e6e915312ac21748a585ee2cb2451c093046d22867fe8f010db23f9244fca2505fa2b92419c8330cb5025604a83a09133078419748978ca218c23dcc1dd0f71225607e8103005d224636d87aa911b350c444cc7d1b19221e3338328910b040407d802e9103366c5ed8d6e90ff4c44101487d84b64402031c37d00c6053243dcd8d1f2e04cc748482586be0d84412487982e211aa43bce971fee10047f84875839a0264269487397b6391a438c69917911bde27485a882cb2bc40b240bf817e475237ad1eb0dee1bd43a886e1067a1eac5b2486fa08a0412436c267127521aea2d85a890cf38645ed8e0a90cb170c28748318b8620c2031c063022e0db2431c4b9098a16a2430d11317b5217e79d8fb71f7e2176296808507924a3c95d485b80ce05c242cc4ff0b91215e09f898e90ab21544f089ab0562271a42ad283055e0ad457f485393c6271c4c088af13b91f3663d87cd27de27223e6c7cd18ed04de09b813b1a4d213e41382a6909b209c8a9482b8212494c8f24829905620a2425c04b2875165e1e2847d2551046e974811b0b2d212627286232879211e1588a80908b057458f48438b8e17ca420c501236920fe3278541104d20f63039304907716e410c45918b2243d241cc39307ad20d602f836a9067460c2e18492901f203c5bf483186be143a417c9c7147a2b945a9938716a920b63028492901b203469c81371b8120ae6e98d0b026e3472414cdd31a251f363e682b315cd209e2e285c1092520962ff817108dd202e2d789b08a7714ec32d45e98b92196a2efc5df0bd2196a404c80b02762022411ca8b055e268a410d2390ed90b861708fa4903f05140a381d8903b0de4214837e903320347e4481586660cd47ef480f95e60acc4ea480d827604cc75a480b9a5604dc6c848098266)) (q (ReplayFast.packedGroup 6 0x37744f8c0cd111924be05a935a89e33eec7788f5b1c3a0214278492b93e2423a415c92b1056079448d86f5128924ae49788d312552ba60f1882b1612234c574509b83c64c0c9a149f191e21f841c683dd2132269c4d789f10c6627da84cc2b527f1424e5bd8a070636079c98191b2a11f23c43f083dd0fbe27d2411c823155542361ae8f849fd707340e98fea89e300f427850818d3206aa83bc489035905fe0f5817e9e6702cc026487590ea0a9a5e9c7cf1e662f4a836c21d2649419e01f91a7196917de43a85f68aff082412d857e8caf192432b50618422047405c505f904e124c2e9851d04260d6c287505d843a0dfa82dc0cd1211416608a9055904e17da71acfbf18fa38d271fce3f1c9e37bc36c8d1ea09f087498b504d8cda42d2825c51d042608827f9c3791866088249fc44b19d924269f18909127e0bdc48a4e29819a42aa6c7ca0913160bf44e84b3d85fa2502539c48f28cd28d66c780cd1c51138651b813f168e19949e98a3507ba13849f14a35963629cc17c8b3d14693fb61e983d50c9631d26c9ce2d019a364a5d8cbc307ba2ec25abcb5716b93f96454942f085d3a669c48a3e9c1f383c9e98b5711a613841ee8baa89c319949f888d30e2613844974bdd97c60f9c5ee40d79d323fcc7808d931e860cdc06b87ee9ec73f947f68f6310ba3d0a822c35b0ade0f4a81bc3d707aa15bc1b55021975e258c80bc3dd17814046060900d8ba60f5a805c90d14aa0f74527500387a60f5402e939a9fe311dc5df476187e205b43b047dd81ca1f727d2d3df07b5319663281851861050e09f8a37168e4f4c33281429f0b03041ec4839805e030441c4f8181263e127bdc1eb034939ee2cf86cc9caf072425343cb87960efa42dc47d10b611b25eacbe707ba2f52539ca73233d38de16581049c570004a3b83e09ac719b43e285fb03964b9263ac1c909491aae35591c68417250c4b1820b12b92c1e66c8b069177020466c80971175317e30f8625287930f67c0802e984706140c48e9a90e3040c4384b93949a11dc5c24b1383d612248e4427984f2339a451c1eb091206ac87488a2962312246454ae396724d6a516c039008634924dccae315e60bdc516497d815602bc01748a58c3e18942cf8ff6903b082412d8e7a8fa7450c8448c328ec343ec1f884c50fa51b560e781c9034913e64fb890507ba28220c9c193114a25f416882fb0325126e5a88ba705fa29520b2c3bf0102436494e8c7117922e4a060c0c10ec10266166823d048a091c04c84f924da156427485a921b20a1c936925504f6126c7e1808102ca310c2d08caf094e2e6c0e38ff08b433f5c36a8c7d18e9126e378804d1f860204156816508e6310c24d85a1057e26e46ee8fd7111a207462f45a18c2a053227cc625013218ac24f40998132091411e84e9162616a486c821f050e49b492a827b048e0ab42d082bf0596434427485a921b249540b28473188630f427c89b9832628dc5a3813f0cca1d9c07b8ae5001e2b6a39bc1831cc9168624b8165835a325c7858c7d1846064a04cc245047a13a458985a921b2087c143926d0ab2495421a827b048e0ab41bc8353057e0b2c6b1809921a216846218c3d02ca13e672d8efd08063bda0b2c5a921b216244318b47146e19940b283c70e6e24244dc93e282cb28dc332808109f22c440b28bf5019a242261ecc7d02622c2c1e38e2a903b033461e45a1877e12940e585a1161502661bc8247009a0914040823d103a3e941b081d103ae04c40788c7d005e3c8c62180989ac7410c21f8497035a325c7858c7d03fe48748218c231496242471b80cd244a358a71bce391b9e100471b47379a9234f40428c830e6a1cdc16986971cae2ecc6ef4e2b98fa410c0ff86bf0d8e41d439f83e11c56136c7bd4e2b9c56033471d4b13962618943158561086a0ab415f84a503b62d245c48af51ffb16bc8374b13843e091404083790c4a187c315859f0d9a49842824865961e2c4c2da8bdc86c70d8c4324ff790fa1b327faca57086e29427f8c657085d3e6e03d87ee9c573e6c6a84de9966a2edc5de845b160937767158e2907f6388a69ecddd019a34f26a4cd49019a37a27f5c09909553f8e6f280cd1a893f5617c82f29fa7274c50582fd13193f1606692bc9f1303345fa4f7b9ef6320c7e98f892836402a7e1c21f06fd3f0609f843d168d23ae17688eb05d52e564ac8ba707ba2e525b5c9c7147a2d4c9c38ae4962326e44a6c94d07ba2daa4dcd2d727e21c4c3a78a73137245544ff4a7391a613845884a4b949629ec4c788d314e52eee5d68bbb07ba257a7dfc0cd1bc53ede7ed83ff1fe922964528b549e433c0463e8fd8822f045c21788338c9220ca770cd4f019a37ba2cad29d01de0bb41758595263926ee4d489bb139e116c4e64ed382da11aa71ac0cd1c4520ce327865510651b567908ed31e321b5477047059df6320c76646cf8d9e1c12703ce351bee38cc42e8e068caf193c32a865710651f3e29987ce8f931f249214fa586be0914040855900364c7ca2d4f9b98fa36827c5c28918fa39927a5cf4b0a993d9e2ff84708a27015427b85129ec328941588a569d5714ac2948f60906b4604755883483d33d9c0f44f8783da441a7c2c05f03b2023c0174f8395ea2d241588b8883d30c440f44f81899a019a7b3c0ff1ecd3dfe413914a9ef7) (q (ReplayFast.packedGroup 6 0x2b7c6dc4a4b80da43c465b476f93020bf44e343e386021dbc39f83e286d30da421f836c9453354409a8e649357295c5a98ba1115e2ea23f9c5790fe522e609a8e66884b1094946410f95f2276c08789aa829f08d412441118222053a393c8b90e4d27ce0e793b528d5272e79485791e5526e6282836a925712e4a46436586ce0d9400994369223316439748b389ae15e44108c8c914b01941b9822090af2ea45aa82b11601214623b8be2909b0dd4a22482b83f20194017481589da5232405c5791fb91f8e104825b220e4424a3144338cae10ca382d0790e091f7e878800088cf119c04a47d183063ab23a1c4c5097a14944284739a2860882155c52b05551c1686c84928df316bc9df40f183a603c406046eb8a120db2327c5ad101518ce0668e2a8c4b4b5c4bf45a1a822272a0b8c4d30c9e05c2184c1dd0611019e12280668a33189430f855709d221347bf858f1fed138e43e821889c330cc1bb43ff804a09d411b43bf87f6397a18bc47512210b9e2f885ef1661085e10b85b083b70bac63887d082ab10541bb40d78cde112c2f540d186b62392033c247047a00ac03382ad0436087c04c84eb01a215841da83ab068e0b3415f82cb050e218c2d492550b12436423481551fca06b424f84a10c9607241eb81db10ee050c2038e2d0e0a035a0a1c1431d35076e7e084e082ab00ac1b787df086a06b47f684e118f23d8c0aa81851bea3894713885d1c090556525840108ea28d448841439cb639d46958dcd09b62c32068c06701a20b34936862b0c4a127a068c24700ce026489784eb04360ab411e802b086a0dbc2f3926d20e609ec31585570c4a0c5c00a8017223a0afc165859f01da0e8c21f8603250e050c63c8f631776100423b80d0828743dc707942681db31d447240d1946a243a033c247047a00ac076814309d605542b08559076a0eac1a385f705ce218c2d492d324aa11a486c828b068e00ac41c8371043a019c06887a721aa03ec28c40d181e6076c75f810501a20efc6bd88151e6a3d547cd8e14877f3f044848e1b019a3612033d05720a6019c1df41db91e21f841ee86f1093e12847f684d513e627dc4bd865d03b604fc13942e78a4620e20aac143005644bc145858f02aa155c17384e282ab050c076926d09d6148c2d1822120e62bfc0098b3f0431050e0768247047a0ffc31985610ab2050c274802b0b524b4c92a90d9051603cc2d0848d02aa1bac6e941558df21f847eb86f10942076c0aa45a1a0ba34220a1c02b09d218cc2b083ff25a61564076905d1a120ebc11e92550b420a2c2d490d9048e050c37c86eb8dd627120a1c247047a04040a146f991e23774375c6f11f8118ce01586330aae0b9c2cf84e389c60882319c3ff24d9185617d8b2e8a2b3bdc1fd8efc883f136c90d851487ff148c076837e82870ebc30a912881db091c11e802b086a03b4274814306de0dd4110820904b60b9c16c81d50ab20d1c2fb900308964b4c92a85a910c60a2c23490d916160864079865d003a007c02e844d087e127408286f902f6055c1ff892b083e18cc37584750e720f74980945917bd1ce657489f68dd71bac1ee8b0f21362802375cae913e518ce415890508ea23fa20fc073083e2f548e28475212613c61ee8bd0883f25c44bb896b127a18cc49943ff925613c21e5d39510ae04121dfc1ad20a603f43f141d5a4da33042f185dd0a5d059623b847b116505565a3813f0cca28ac15a841f15e5050e01580ed02aa2294123823d02ca088428e8e7b09d24b4c92a85a90516162486c80f3054a07542268143138a223471a88f0828710d45a38a37121204fc33293d3145626e41ff843f083e11ec0358143145107560ea8909111a3c047ec84171e85059601580ed02aa22942748247047a087417383791fe64b4c92a85a924da218c032830b06da0a340b28589077e0f1c1c985b100620f2c1ff8fb7111a38d41f087390e761b9c38e92ed189d0ffe48486eb0e860ffc7f147439a9603346f546eb98fa07fc35f86e71102033463743cb83aa24241f086eb1e4d07560ea8c7d1dc107566cf80cd1c71055627482470a4611142f1874304420de47f9906d03aa0d6c581905f02aa0f2ca2d48a5848e03b40d6905320ae13a40158743228a16a4081826b1fe608741b9806703d642023a1c523088a178c2ee822106f23fcc836835b054e2c0c0aa858f00351c1603d807d1ee103b62258473048e08f431584e924d64b4c9368c4324aa43641da8489089a03b220fc97b056a45f2076c28b01e610d4076821d06e631ec484813f146e2d1c0f183dd0cca28ac4528c7d196207fc70386bf019a1b9c44040ed851634749ca80f3099610d4015822106f23fcc1048353061603b482a91270062074c1e383d70aca107c4468e3507c21ce43a090750d9207fc382441f921204fc51b8b47114a31f420887430e921b6c3a587170f02107c9fa8aa4914b352469e873505a6377c0668d3e8fbf3fac21944d5a1321f7a173c1f91149038607084d48127024c17348d3858629b2456c2b511a50d8e2b783628b7719bc2dd46058c0a3af2071c1fd01c5046e25e811a909314e445648058c52212237cc1f910090ece04683b28c3b187437c440589d21012138ccf907aa09c40604839844230cc1be44e389c615aa413d08d10711d863b084bd21f517de41385f69bbb) (ReplayFast.packedGroup 6 0x4e743f2806718d5022e347852312b62fd410f8c550116315c19185e50b46003409d89bd138e0be44f1468f843e1794906434981aa03e2045c13118fa022a0fbc41704b5022e57181310116303c7c48239007e096c5fa8c5100aa01ec928821f05021a3c3488c5518a61a1c0fb83491a9231840068c5b1c6316349074ae392b6087c098825b18622fd462a8055026609145718c6a90fb1884313887c9c5b4b942f5442188424a1a44cc6691131388e75481851c85062606083d480d301a474e8dd903123ae25f7d12b1e8d049e09781270f41225e066890c8a931ddc33a8548813b0b4c042889680d301a40c381831ca101a671881851ffd004604e80690021292e07b813e945f078464849f180ae292a12fc2d304bd13ee19984fa92e70ea45174915922a11dc4b948b38ad209523f5c0571c5914a629488b28ce3124c283852f0c6115c603d822c88c7118c8398015002e19c2155c4df0555024604880c1074514e63209198816f4e5405b44d1860e134208dc4cb02350cde3f589f083ef0cdc0fb419589be065222ac5390ae10d2601c8bee85df115482c40218042388a0b7c561069103ae0b782ee812703ac049487181fe21c243ac5d31ebd09c60fe8270906b4dbc43a4801810220d2268c0811001046e268811a9c47004c8464b0f8102420246fc48711bd1b3e36792ae8c0f05dc30393ce95bb378463e8e1693e316f42f9483b8cde17ac59f883a8f9f084444246f9857e3ac22b5d2b10ba11486290856a8bd319943308ba88abb07740ef81e111e9142637c906e889319b421f85e88693019c123855d069245144a78313089227c411e83130102157456e90d921d64a740e787cf201a2bca224c313010215746b6823d15e619b48a28e2315ba17f486c90eb253a1b342e981c5089214245874e239c4631f46f14f278b4a41a2770d23501313af62bc87b29cbf0abc19c4e579cae19a43318bc29caf2d743308b609c73438466485409c6b015c7144c7f806e080c95e86bf07ba31fa5ecc3ad17b24654839419580fa44c40ca852909e611e489c4e2d80fa00cc066835525fd389e66b8e158d8219d463148c5a5ee00244624e0f82762c0a631c4db0af241ac5cb419b8412096c923805d00c2066a35dcc631e590eee1dd81498292429402381a32122324a1aad0750e4a015c1e486bb06a912ae255843283ef07dc93d485f90be3d7208ec11d05452b8e26e802292b731f40984149811619340e58e0f12b6052425281a3076e2b8a707c25b0412088432681cb2476129a670d12f06fd332e32681cb0116497c252408b8262026c04544b1a49e08da256c4b1095a332a62fc4e918bd0efe1df8ce09a0b427c03e9226998b00ac3214cad8af237c2519c03d24a123862bc8ef28aaf3b2c77a92951dd1124618e8490805328cc65688e10aae0bdc01489c918db19b485a8b4895bb23842ab82f71c1d155e5928029137e28cc8268cac8053155c47082f700522c922abc557057e3854a13402980ce24e42ab82bf15ba042418f82cd21ee0ab44708a33195a0bd40af8b31087a00a405d8a929223026403391488aaf244470788e101ee31b487b843d056a2444a138339146632b42ab855d05ea0204083810920aa2b72488cc6d21ee389c47081dd087a03dc3b38add12220bdc15a9275165e1cbc14094271d1e15e49d4491191c231b487b8a33195a389c3b38add198a167c2d382f50102509c68282130422141c2498aa10ad238b439785c70cda057c32d80ef122215b41b490889c5b2c6447090f71c4e28cc65682f516b238b471a4d05a84e2c644708c6d21ee28cc6568e270ece2b7466282f5262e04649438d0508e638e2682c6a92316341271cd0f716b2238407b8a33195a0bd49b683e71c6b057c5ad4d05a62e2d6415481cd154215a47168b5b0bf6341483e4e2d863a11dc2484e278cca509a470ce27121d12462fa849111c138ae334831b056216bc90187be9c4f28cc6568a3f284e168c33690f707ba296c52690b50e9a260c712c8ad14b9387633690b50e9a160a70acadd18da43dc51f86650ecd383e0338b4898db28cc2d18cac946731b45198a3e98db0bf463645918b2241ca419c83308551a6e00580690d35381e27692be9c0b0c2c8a14df58a023776272927e9b731b0433a9094882f033420b4d918fb61a5436392009aeb42a42674d4980ae3062377c0cd00010b0e26d86ef19ad08a616182289a7b033486392a11831330606687f298f713747a54c79875a421263ac4e50bca2f4c6174c718a561ea2335c66b20ae0aa2637ce591dce100c776427780ce3162017c02f042209da62cc5612291259e0e8896697a7189c310945b1b212f4605a80af20e521fe26f887e9777168c2294425884a0762279c03d09e6081a2b3c5670ad22b0a3ecc10300990efe3ec8409077d1f6678383fd1cb91ea62bc8f4a8e9b2eec3a6476581ae16942db45638412096c0fc85628eaf1f644a041c187ce07023a6c43f06b2514472b83d8837716b42f783e723d21d343a787570eca06ec3d44bbb86b2192c32a843f261d05560aa837e97034dbc152858f0925225e295822e9117222c8a3479b89ca1e6a354c64b112d03a607486a8961f0f4c1ec81d317a52c0e01b91fa84f30a0c13c4af3970e253c1ee8b8081e3073c0784ae9863e0c6c5724429905610a47c04a6d9aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21be0068e2c8ce3003433840e7801a039a435c00d10dd21260068c5e906700348484591801a16423dbc00d0f6d20b60068bd2903f003463a4813801a20ca402c00d137103a600680e88853003421441d5801a07521e5c00d07951fce0068870822f003408b4179801a05e2304c00d0c111fae0068d648faf00345e347bd801a34023d9c00d164114ee006853a8f5b00345854771801a2122396c00d10d51c8e00688048e13003440f45df801a177a376c00d208d017e006805e8a0b00342824383801a0e0a297c00d0a5d164e00685928d270034a1e4089801a0222347c00d28b51a2600693a48cef0034a31465b801a4b9232cc00d210d194e006865a83b300340ec4425821e2e1c5a48af51cbe275a0cec00d0849065e0068197112a067402f464d86fa4afa312cf971f3e0fec7ce402380ae008a285c00d0f6e08da10bc50b042d18060ef81e1128516862cf86ec88df00a40a1446383da1b421a6cb630f590c9637c93b911090c262f8830886470b341838130845f2a0c9a28aba83af33647d2419597924032001c2d309be184429583030e121c2c83886c5045e000c101414383ae3a6c10e81d71d360654748832302863a7472d84df1cd634ac192834d1d2608ec73a852b075731fc3d943259cd6075c74d81951d2234ac72d803702863a7426f8e95064a0dc4749872d25750c960eb8e9b032a3a44a2283239b9a34ac72d81431d3a44c4363869502863a7472d90a30012137ca4441d79cb634ac66b81431d3a34ac72d8e271b9a15e426f81951d221b0433a8c8d25723a4c73581d706de381a12dc081092608dc30083fe83af3a5c0a18e9d04363a042bc946e83a3137492b83428397139c8394143839608f412381428397072c0ca8e908397019c695821d1cd6015491a8dcd1cb600dc066806d0d121a4c519823d1ce9069e62c82d8832b31f472d4131810216f42639397042616942ce882c81f311f4246407b810208ec05981da80230a3c367400d84b608240eb8221001a00440988815039607446658c0f00f631ac90a8c65034e3e24486407b9996303c0088131102a2fd461b81d718ce135c5fa825b1f121fca006c00d002204c440a84ed03ae0c8c95f8c0925122fc426d82030d8e1a5403d8bf919b208e4192407b802204c440a8bf300f62ecc1428bfa801b09ec00884ed02624afc62680f919ae1b0433a86c70d1641a400a825b00aa205419181cb032a0ed41d58035001a179c1428249046e132c8cb85a8875711bc6064195802213b409892bf189a03e466b86c70d2a00dc40a8463181a31141d58c3f032a0904625824518710eae66b86c10cea00441d5846f98c6312a231c01109da04c495f8c4d01f2335c363869509b600dc1918463194630540c2922509e6321c66c8c9e88c7335c360867504b613dc0988011189a13b495f846308de0eac84a8c2c88df00442768131257e309483480170ca607442378cd308023082231c0d509b6004409884ed20d2005c62692bf04b6015432981d11026118c671846f19a6100466f446399ae1b0433a80110756318c23140f9806e096c0088131102a075c0f98323188e329461480d503fe1afc363869d0d2a16846818185244a03e48c98c9519b233922d0c1d700220ed41d48d070d7233920cac19518191356a4684bd241d0b165f692d8840b13dc6dc820483af135400881d724c60b142d08bf1181618941d486b91801189600881312495168632684d50b4230340eb862509be096c02a9265043e305a326c1d70c4a137c7e2825a8c4b0b1426a862518590b1693180110c9a072c16284a68c4b075c93185a10022033431283b50752312c6c88ce88c4b04c44a74195988a065461f45a1826233f400841d783ae135409880110646072c0e88c0f18d63e241228c5718b224244b392ab0355075e26a801109ce04c412d81f30cb2075c32681cb094e48ec83485a11862410c6078bf500260f5c62e926f00aa49cc31283c918b5189619a807d0ced16861918cd909aa0044273813104b6072c0e8948d2496303c7c48bf518a230c482183a900aa49bc0d38c650f7a1f5a26ac01109ce04c495f428389aa16844fa41f789be4b02098c067002219340e584a524be04c432680110396129c1ba836f0646092466c81f708c60a0c66d8c290fd63392231c25b00aa30b47148c6a8507096c27b84d7212a1dc43b686c90eee080466e8c5c83ef2fd46048c0b17fe4bcc5f841318c9a00440e584a706ea096c10482210c9a072c253828300220dbc1ba82390486410c09881ff0d8219d40fb84631812318c605446384b6015471441f7985a30a48f18c1c8263096c5fa8c0f18a2015469e40f58aba4f4c312408b8752118a008c08b0022302434782450262136434782391ada00fc5718c6b18e23142008cd6d0262022c92d868f12b6304412d805500720cc40f98239048a07dc6358c51273a01ec976802320ce1c8c00880f5050630c24adc95b04b51a3e098808b0d1e314c04c824718aa32ac60b8ae3808a0814363872115c5314e1568c1181163042571c4d919691a3e045868f181204c412d8d6d12b7105c633468f8116096c1048221026235b404d83230492336414384d9064a4bb463e872318ae30c462e869700fa2eca192cbf517f62fcc600818309e5022e045825b12b62fd402a821f18aa35b409883251f12) (ReplayFast.packedGroup 6 0x35140198de480831dac38380411bc10b6e07782da8e8b079c531441b82160f9c3a2841a94fb042c19c4a73889a07a45394a698bca30ba531c663199a223a530c6f120e5297e2d3867094bb0724a324835907e20d246bccf907aa16342c780f090fb0e4467c48618f6e09223edc5cd26451cf62f283752496377406888628e5321f4431467f8c8a1b84129459b835a445404f44179e063b3477c8efb0e66350a1d5c73d0e51069e0d38d8485730ae4620859b11ad069e0d3867f1f8e0eaca228dd28757374c20b8fc9034e08ec7ac852b0cfe3f1c77784df06e208747d983ab1e71105e12381a790c2019c430867f1f8e3bbc70d821d1e721f6c20b81a71f5521867778e1b0f623f223edce1b1dde033402a87db1f7119fe52e8fc90a22297c1bf867f1dde389c66b8e1b0d861ddc66e886094bf29747e4867f1dde00dc7138cd71c361b1c36187210eee432c66e8fab18f23ee252ed0a1019a08f477793f31eb1296e01984d7198128b627b909522c63372430d0411f711d762918313185d122e2458ee71dda3b6c43087188917080c63e86bf1efa122c7d443a1888208921cfc523167d07660228a2c8087010c02092f8812b1d7404a83a1073e33440ec4797939227bc3cb89e8949b199c3318be6947f0104945806e8aaf155c779446b9d4e11aa254cb85149a11e45c5407f80a201fc2544a2f80824a1248ac2ad04411cde70a9130862f245423d831685670acc39b4a2797622592511c83f054927f636586e7186a47324dbc31f06360c7456c49a78c9e26dc2da89fc93070f0404f490f971a4272426c4df09e51dae4878e830ed6139c4c18dcb134e3a2c91f884d257e3a242918ca124aa0fe474349a7921e3a0c3b584e71306422c6e5476b9306372c4878e83245239647468e8f0af2260c6e58d29047600dc3b58e72930734a44c18e8f0f6239624c1c90f1d06260c74680cd1cb2019c10e8c591cd20b6402a8e850fb7306495087da9307396426d89831d1e2c3411e8e729307389c72c490f98fa396239ec73d07bd208e06689608e670d5c1e487330e5114b62968ebc903710e419e403f807e00e40228d0c902f0dcc6ee47b1819a137c10387910d8e00245b342b3934e0ad4159473795c22c8a32cc10b266d175e31086270ca50476108811c8b0f208c6398a7e8a8f2ebc4568baa89eb11ec5e244b782ba056c5ad8b1904ce20f224ad19d0cb1027e51f809f09ea260c24a8a5d149a0b8c5138437092a297425b809f0cce13d44c1890f03ce0cbc3898787149a11343a785ad0bae455428892b689eb027c24a8e24896f28fc04f82b51306288c5264495896e2932061c3d70186125225bc74d0e6d027e53082cd14c2297c5268523089650d44c18a3f0cde205c40d87b1167e297451382af11821c4c3a786f3237e168c531806708723f1c04f91551f9213d42c385470a8a12da511c2b105c6289a228c1c508a1285650a90ff1b3610246db4a159a5a34cc1fd8d30935f019c124496783ce29f22efd4690bbe2196271822088630f640e9843090a300dca0447eb815e01323e7ce6108a5048609082ef08a50b962f282e504c2310440f47a1884e1faa039d065002e4a1a016c0730059049e03981268ad701cc2b541bb80e606ea3cfc0731c551bd603987a08d7b01cc8d9438b80e60e2a35bc07326d51ad603992068d6701cc917468180e646ba32cc0730d69191603986b68c3f01cc34045d980e61aca2d9c0730c891666039879e8b2701cc35e45678c52188c32944d38b3e169c2e940e381c6134a1a6c185069914c61b7916a894700ac023853128264ec425181970c921762298c1ed03d64ec215cc2b90c5a14c404085b285730ae457f84d48a63212430f865889ab16cc272945509aa124a22fc81308be33c226ac5310cb111961b784d4833b11940ce45298be24f32119c06704660922287cd7d0a1331f46a0407d80fa0d520f4c02b059607a2278c239047629a40d244c1802600743ca43eb862244421c6c59900dd0d3e07f935c84570c1c26393b90f9e1be210bc53d070506ce33383eb145d03460d9821f01a106ce336848701a2256c40a84ed005606cc65085e51f0e114c39793170b8e09fc2c785030ce106ce650866d090e03444ad881523de17941a7801705ca1c8c2c9828a81a31584243866d062618c48c5802b0b3e13b4338815f22de168c8f7914501a2130402492bf015a127c730843f06de411421a896f0a1e086c10484ef0bda085c0d988f112f61f841158669071a0ad463982b10c9e02fc4d7438d8ace471441182550db61c3c18c83dd167508ae11583dd16d108ae1c6847713760f7484c41b381ea1584305852903662194428906f15de2dbc37a8aa8836703d42f6860b0366259c52d841f0cca08ac5718508845711dc5118a43142a08aa0d9c1b316122b8c2784b09954e2db437a8aec95c741bca2c85af07ba2c22294cfbb1f6a3f2c2948fcc94b736247e78fbd006e429a428c85114ed130626080d1890e19b42b08313231600ac2cf84ed0ce2057c8a282df093e3984252824903924aa4068889d177513062b084c093eb388c81549b989be44d410145f98bf2188c8c3450fa316143c338487190e234324b3ceeb1dda115c778495b86ea127a438c1851a9d00b6095813300591cde4878a5b07ba297a224cdf10e6e3c0a006c00d0891)) (q (ReplayFast.packedGroup 6 0x23ac166925505962054156849f126310d40c98143126225044ac890d270223da498ca350802364a430d48d0359139e273837112611e4e22094868eab023c04b83da89ab019c05683c28573019c15c875509aa146c43144d5a8aa167426a4755848a020215cc56105711b4e36982968d7b4c5c2a8914b0552114c0e387fc8aa319242de87ce8a3f042435e441da12e0e6a207c15d0b210b060ad859081130224430422b96a60bf452b40bf8eaa50d401580bf16aa2e745968ba914b216b421b8ba70582226415682b104562c02160c3e70e261c3c3a786db067a107458081bf020e0b04151820911662ae205fc755286a11d405f939f1fea0bf4207874512a1103e28f9082817f17bc2078a3d14ae294451886630b5a034c30b82f5017e289419e92cb119d02fe01581150582099c15193c70aa2082408080fb142602fc7c28a4e881f26b4841840f0ebe2d4c4ab87170cc60bf49ee475588864bec3248cae881f420c3ac874f067a1d543c9874707ce33ec186840f05ea064c57280f304ce15424d6cb4d03c20bf4531499997322e7c67d8ba4927f2d048b48b7b16ea33ec5b741a583d2069248acbd706864804751428391e21f841ee828291f311f424f45638ac6291a404c985148229ac4568a648eff20243bf48e98be23f52470c2cb01b106560ca88e490df110c44d486b843e413a428c287193920ce1438640905b451c84b9140902f4b341bc4173860e099c37c93b9023a011c0b98bcf0b611f7601287dc898300ac26047618ec23b4a3fdc39307811ea606680a88cb310e432c45bf89be42720a5c113029513ee2dc886e83e707cc27d411b8b7e046a3cfc66914991e5e2808816808b01144284021803e00823bec7ad09250036225800c879734741e5442980922f620ddc475037507f626c87a8805f07f401741f983f210a2382c4e51059195601c8c7a8c3b020438241db8102076a2e2c04710650a8e13382a28b83238477a429b853617142e0861c8c1f027c23d8ff08b23451c17e919104c90bce70c81a5013e16444f789c905fa23e430782f3055a275c3fd86550896148c3b48cc90b72030c3a28059072e27a232ac9d70e9a279c2c889ef034a027c4e491470e1e1b6c47c82f3055a27ac33089ed0f9a16b44cc85690f021ad410489bf060e131a307c59113de069423d809e85e716444f781a5013e272417e87970b2227bc0d2809f08f627248a3870f0db60bf447c860f137e17c4179460f93d60c1c32a929c8363069404f859113de27b423d89d71392451c17e870f05e61e5c36d86390be21df44df85830c0e1d34111899922fe27920d2c9c911f227ac4cc8569063607ac4eb859113de19843fd8311034a26fc2f882f9073606c438782230b2626bc2d580af015617cc70c89ad0e9a183a0d2c311133227ac3fd816b25ea1814290879f135e06941118231112a474437689148f3f1fec0b5860525ea148418889eb133215a411d91db01d6220c2f6897d04ce1bb44d682210f3e0b344f6460f8b6a279a2c8c5a30b22451404f8601139227b44eb860f005216dc4d687cd0b5e41bc70e8e188c1f0c4c0b79145013e057c4f4847702ba23e44f589c90cd24334307870f01361b6c12486558446433c4cc45b78b3e4a5c14d85c50c3916462d189c9055a27b447c8e1913ae1d3470e945913cd147e84b914689eb04d43b544b7809621aa212cc4d0a463134225944701ae19bc2dd9433127e438466485a50b465204247802b0b6e16440e2906508e2004c1cb8cbe846f069c204876a837307ac24490e8836b012c02387d9084a006400a8013110a1f3414081b50026006400a88850372109402380f3043a0ab415181d3054a171432a85ab262e03d4288809f0052160c11b82390626395c25b85df0e261c3c3c385cf17822afc5e28b350ad21ad211bc511046e33641eb8e1916ae0ad410590170a8d06e618381b8846f09244d79454837306d410e8425055a006400a8013110a131c3e641b582022b8c28f82ad0442082421280f300320054009889501ea13d43c28029036a06e4678823689eb004c00c8015084a2254571851f055a012c4748029036a123c27a8f20836b0884109804b008e00c400c80150c1639ec8c38c8f0a4e26e46a181b51ded23a60098019002a225415682210a3e084c474848f0b3e187414d48e9884a147c156933d0b06004c00c8015112a027c571804b11d2114c03391851cae13d479088db11b22c245508b6116b22d6c471c3210ad2238a584c2fd161113d604f847b09ea3a64584c2b513dd23a60098019002a225402588e906fe2e4a577d1f700512b8e28f82ad0442082421280f30032005400982f504720c4c4428895060e03d40dc45df865a42fc526456394ee0ad44c541b99cae027c25b81b909ea0ad423d89ee896f272458c8b61096e17c446341b9865a1c5438786af0db6063c89181b9166622cc549451f8026109400c8015110a1f32212c0f30a3e10d42b1844b089e110421245638a3e179428f80130cde158c2ef8047002a0c8c2d18289274e2b860ea82488ac70ab428f85bd0442084c328856303aa011c00a8323051245e41244ad980523f5a28fc2ad0a3d29fe291837e8a3f004c53f859d0512011c00c85230572147c3de824894ff20ec11048bd962e26f41578ada8e0f11ec45e41898056062201fc03f1962) (ReplayFast.packedGroup 6 0xfec72681f71bd90fee09280cd0c6624242a543b39ae636dc3748da684eb3d046ad905b1bf508fe272850704ea08fa172c011043e1e9c01584e50d561f7411a8c3c847f4634679823e84eb1b5c1ea423f88aa4aa41e186270ee21c120d8c11706e20104897821f002208743d3804b005606c405680fb187906c615c81198512092208bc119022d06460c881b118fa36340fb8fdc83633d0479e83fb1e7d064628a8efe8233004444d41178082148c07d8101022e192c85a411799e2004401584e524aa045c10f87a703da44a4321811302aa0f5c413839914e5010610f801102a100b62d681b28043495422f4011843e06c4015879705ca0464973819100220514442821d017100460c8828901e613940d8802b0f2e0b9408c823f25ce0f1c28e84c90e7a17942888021002201044e2802d0062011c56e80cd07c21d043468697180d00b62cf858f0b16132c0158435095609649e58275027e2d1c51b80f50cca4ea49388a2b15d5008697388950042192c868401183220a2407984e5036200ac3cb82e5023208fc2c4858f0b160f1c28e873d0572179468e802d04462c1c11d8c85272e0f140ab821908e6004407a88f112f61f842c380cd031a48f4867402d83621e5c264873d05ca0464272802b047e132c2c7859f03220a2497383c70bca10d44d790d9008e08742558259056625ec8dc829702ca00b214bc2fb05ee203a0c8c4e5036200ac3cb82e5023208fc2c784c90e7a0ae42f292e709960ecc2cf804d04b2113410e83c5091212ac1e0838f070211cc65482f5078e10d428880f5060e00b40208add019a0a5c4b5893d12e2116c499402d936e03d447882b312f6161c00880cd0176056c0c8802d0d5a26ec38885de876706c417284e50bca1e5c08c802b076608fa008c49d18fa34ec6a380111a7d12766ab8d99002235ba1d9c59f048632a211fc87d0a410466172844d043e0b9428e873d057200ac0d885e509ca04641d982431952141c8b84119843a087c11f82e50a3a0ae401581b10bca13941448249016a02cc49783cb0232127421f84990f5a216433885a887670f1424384fc847f08fc2f284e5076613f62d484dd892e1eb21d9c23f05ca147439e802b03621394313877d047614d211fc2e50e7a0ae40d884e507660f141de858f047e26d2230c1cf0392239c23642e58bca1e6c10f82b90bca1c8c0af802b05ca377428182610f2e139423044c985721794272858d24aa0c4c264815f2209132627285e524aa06c406884e50bca495418982b9005606c426484dd23160f1405680b30be608ec3e493da89bb13942f292550b1a0c4c15c802b03620b941d8851d1cde0922264c4e50bca495415c81b1090e0ef2021c0431cb90ece28e8b64836306c42f283b31bba13f427f856710c50ece0d88ddd0bca218c0d88ddd0bca212427e84c904c2131440f85031bea13941d9821f09ba154c85c824889bb180c230d1850cda12943e781c708661eec904828a876706c46ee85e5109213f42648261098a207c6fa84e5230a057c336869308c20ecc7f644618bf21d54124437389ca087c65442978baa4ea43c58947126a1c34230426b853e500a105d2d311b906c62f28511041609ac21a843f089a45140d8809f01ea03dc14b93a916ba508c5ac429797822edc53e8b5e84d7082c2f2843509ca144472b843f089a06c42d4826b17822edc5e2896316be0f7446093810e261c3c04f86db25ea2afc59a80bb0ad223a412a86b5118616d4367426b8baa1e2c3a886a50fee2d6408585ad0cb21ee45ad809f090233aa105c51d06e6179427285110416113472b9255055a10d417987cd196616a4678858904d62e040e98209052e0ad45ac894316ba2a842d680bb0b9e145c459429785e62f045e2896316be2afc1ee80bb0a8e22cc1ec86db0e1e0e6c9e38b34841700ac28e83730bca1394288844d05e645143e6809f0b3e168407b843f04160a5c5e08b5f07ba19a42a388e519f20e5c0e78bbd265e057423b802911950a5e01582b516b22d5c5ae88e519f20e5c3328aa1039e2d6c2b4932f08ee124458c41f380820d340338d8b052e0dd41b98d7d1afe1374381871b0e3e1c943bb821d1aaa4aec9578d81078e154c6af852b19aa07cc305858114d10a5e0d382970a1d104e2c181a6852f0d341b88d7f008244bc3b580671b1608746aa8d4109be4b1c35f8725215e0a5c20980731b051c0e5108d40869b0104626850e8083010428788150ed60d346c3873d080e069a1a6c50f0082497c430404180820dc4287404180ce14246be8375068e069c3818d8700820d34203876a869b361c6c58d4109be0d341d688eb1b010d366c38081034e13941e182490a7e025c3e3918d07f2360a020c04100b70a243b5404184fe35ac3818d871afe0ccc06a821d1aaa016c07982430472344c020834d1abd1c0e2848d7d1afe019c6c583a924be36046898703043a3552475c243047635ec6af8a2f0c22097c3b58877850235aa430cd1324960ed41d48d8b1b020c3e35c8d4083170c3c8c240c7818e062a217d23509d64854430409980ce3b8404c8815242a29e4488809900ce485440a85611dc213a415682cb059a09ec1429255047a23ac4d68649126212840e3842f03262e6c43b49b9938e222c4de4931902a24c24d6c91109d2019c77080990ac2485413d8285047a))) (q (q (ReplayFast.packedGroup 6 0x3b9c11e8f5700e21b1c34a806c80e34ad40108fae80db28cc0668d7c80b717f41898021044208241288223284101061c883da805b26e44f1402780561682010c0210022328401580710082087c0088027034e07cc01682f30b0610f408f9020804f008401380710c5e0874020821f0022451402d912f0f9a0bcc967811880b701040109145004e01c4317821d043e004402d87cd259e160c56c405b805601c410e8041043e4c5c08f8282805b004410f81a7008244bc3b5813505e5009e008947f00431394038821d043e0104036827f025a0084015820b0f9a059400882b9051249543f08307136e03d42c3897b0566056c47880bb004e139c141834701e20f541ec83510c96256a013cb8f077e285426f8c7d004e014c02a81610dc622ca013ce0f24ca3a7a010c511008201c4096821f09ca087401693170022069c0f9806d05121dac09a805b02ca009c12185a90042046c273804c80b71fb43fa880301861fc2016c21f03e600440d3806d005a04d402d402d80da08e4096807104fe0104008802d140e263450589d311321c443bd830d140620f44e188e908e60bcc4d990b6805b01b4008821f034e04b4038827f05ea08740208511005a19940ba85d10f1a1c5c4438b7082eb16ac152864e805b262c4fd802d13a10596038879a825b0c44036411f80e20044272811f06ee09849b186570861047e28083590a4901b608f806d0102009c0388041043e0044272879b25a649542d48cf119520ae410e858b1a1208ec1bb82ed032e04b40d38fc10c4904b6159897b052e22347eb813b0321047e036808100e2010410f84e509ce495492f886325a608ec8209229043a288c30e846917a2047c159897b052e05947b1411f80e213940368bd110c6087c11d92d30c3a0874914904109ce010400881a703e6217c75f8fc11d5648b426f8f3518fe3e62036c06d023e44bc0388372823f01b4040802700e2010410f801109ca0bcc0968175034e07cc09a876b138a06c408f88410a4a0d841bb41b1912a10f446d417580da01c4020821f0022104c096c04100da01c410f84e50f9a0874105411980521dfa036c07109ca4b4c0138071002213943cd92550b5233c415c858900da04649bb86fc823301c403684e5043e020410e8cf11a120a2c038804102ea1f8415c83c508e60f0400880f309ca16a46788863004e04648c38223115623c42c392f502ae0c842b480bb04a625ec07a86df0dc61b6c3a386af02c21c3c0c7818d019a04b41f48410825b2dc409691471fa610dc4ff417580e20ae46788027043e00440d38add03e6033437e83c70c6610e421e896a80db139403885a90b16087c3cd82b919e2218c0138041068e09248c383ff25ea4f2a013c07102ea0104272821f004e06cc969821d19e234240368015002206c41bb81cb25ce0a0a0d9c1b10572009c0d986290c46196c2d084cb0eb906ce0d9801500da00440d88377039602b426a8097049106ce0368015002206c41bb81cb25ce009c27283b524be1884313862f0cb6092411a877c836301c415c84e526c609840ba8041004e0054a21879b0e0a4c241de808d078905d603680710082087c00884e5034e05d42928c4117361e6c27f8d63266105d6008821f008207cc0d3806d004e009400a807109ca14441bb8a6103964e54650876b00424b4c92a85a919e204d410e8b711a124f2c2c5879f134e0bd442d83290e261c443c3877b0ba2281c50191df1415045e2fd817480db087c03884e70a020ae408b84e500da14941ac80410022104c05687fa822f01c4272850100da010410f802705320874249858f1a120ae427381170ff61f3208bc071008202b43e640c38b5e06ca036c071003a1054435821d057213942738041043e004414181f3034e01b43b581351c32328492a872680db01d4061803f15ba033405186910d0e01b402a8f37045a3cea061c02519ee4d6a038c51b00560164038828905021ef483c85e10bb614ec10f821d054a168c29181b1008200440618ced1a3a064c9398edd260e08fc3308f5280e306c428d85230572010410f80110f5e045c40684df0056016410087bd0d8604dc3bb80710b7e15ec13a4071843a148c10f801109ca01c40e3943284eb17842ed851b0056016429d85a30a46004411fc0c319da50cc0e28b95201618140c98309117904de09b880683ef0c441244117843e004408b41b183620bd429180410022521c317948708e633b407a82f308fa07da061c02b018507de4f189dd14c6271a0d8c0810a36148c2ed85e1008200440d889de8187070c06141b1a866072447b83dd13b201640e1853b07ad045e1a684f5034d01f66928d0b1a5e1ae469c4041a86a0104272802b002209849b1879b0e0a442a020c02b043e0044272804101fe148c08b8371225e012c86a87a7050206c411d82b90a3a087488d82e5231a08fc2d4828901f6321461e809704ea01f40fb8d5d1a76356435c8d0e83ef04940fb803703fe1b1c345806f071a1ec46fc41f79d82416c6ed407d824a087c14781f7076601f40198de11bd61ba46ef407d80aa01bc36986851bd601f478b43b3806e35d20fbc055024a0ecc0fb90ab019a390a1d9cde720b63be2147c21f03e60ecc1478dab1a8e369435c8d18851f0a3c37486cf079236b21d9cd3f1af2344435c8d7084eb04940d382750766) (ReplayFast.packedGroup 6 0xc4c1838ba705822ca2194c00f06262e94156800f05ea2d4444387110ef62e9c188830714aa0a94594400f96a20b2c4ef82cd06522e9c8a28a550132057c5cf847701ee0ab49d0800f165247bc5c34329970e0b2c4ef8329173e11d4196832516a10cb615681eb0912214459488e916a10ca616589df16a20b345d2938510662952192c1e50cc6182c24d832d0e2a1abc52a832508f64d1a192ca55064a103c5cf432583ca198c305849b065a1c4c3508a55170e11f44aa80cd064a2e94a438793086a2e6407b810b27d90c969c28a54863f0084110430d863e147a180c5790602135c4104309884e1baa172c43f06fd039671085791c3d00b6016898081bb31a42bc8b44815303745f4867b0d8a080c767852b1e1d02162768ca8810302a404088150286039477e808507fa3bfa072c08101ca20540a140e58102021477f8d43026a13b462692bf22d6005c66980e51e02120c7df9255286a23da072c085080e3bfa040c0810042000426b80851dfe350c7df857901ca3b9409d87df28dd039601080010102378c6a18a5b05c90206010808506fa012477f808124be3c042769041080e0fe40a18efd0b1a0392172c21b1d8102166a180851bc64b341dc83ad1e0a0c241b7837505ca0002184c0851c0e378a172c5791df63be43ff83ab06ad021604280a984ee3c12042c0111a86026c7df80851df20dbc0544085813600440008d430af2135c7df8084815300042bc8954810b00cc05440018002400413b830880033654186830907a23c0c26f80011b2a00dc10186c30eee3fbc84f86bf20ea3d1495e83dd190608ec7b240019b2a0c3411d8f0309be365401b82030d861ddc363868b0d7e0c341848f6520ea365410d8fa307a23fbc0428c83213e0d541ee82e51fce00041b7813b1ff10c3678187b11c5d0c267ed8c7d1e050b961e383c928c23f9a16dc1350a250b6663d82a9895e1fe2152c5f10f850a8e366918b0cda297a148c3210cfd05e6151817882530a042d3812c822b099c08e82a881930c6c148811501920ad433389e311ee04a44de85f107361c3c4cb86db00b60ab405d89df0ad222cc2c982090b5a4c5c4ed4129822a032415a89df022a0ab402d829101920ad447b933d0fd2276c2d689e30cce0c6c1ee8569261227648dc89dd0bde164c387914716262602064c95705222ea408a930901920bd411582f9091207ac8d18b2a819304544f0930905222ea433181e500b60ab4196870f23b246e45d085ef01924344869864926e62cac0b1868101761fa2064cba11752198c0f2832d0e1e0c6c52b89ab02ba11e406488cb0252187a08ac291022a0a944ab4115855a016c14881e905b6045416c42db85ea064c263822784220aa208ac2db03ce199c0f4832d0e2a1c3408a8a59044e2e8c0ae8477119603cc37c87c1165a1e245ce4227a3722e5208ac1e9022a11ec23a8a532372402a08ac66703ce0cb4388877b0e1e1b6c389878703d2089c30b8a630c3618e431d81150c92171c7308caf08fa10d42e785791332294a154c02b0649045608a82a904121e044368a9085b707a44ac890d05fa451c23d81e10e22298c3bd8953044e11f449b8e610c9221b216cc94f03d20ab404f82d903d2045423984a91cc2519c35e86490c962bcc2219143054e0f641f9846085b307a465e81e70cce0cb438a87110d5e1dec16d8b8b01e60b6216dc89322462e143c28b2485b30ab4758822716490a960f381e9175208ac52b8663065a1c443bd8b89054a0c345d042a5a3724762148c05b05223d348a2866d055a515c7308957121a2544239847f03c2254c2db8c3b126d0a468a2866d00b60ab40f38291054a515c73091f308e611fc5c18b89170a16dc5928029079d0a96984802b00b6121c0689197038e0a942aa855b20a90a96015805b077a0e442d3905485232bcc8ec91f3056a277c11fc3dd13b1016e42a805b23e63e0a02dc05b10ae0a447b0847b10ae016c9fe805b05223d843f282a505b208fc8a3870f0db60f7486782230e6a181c4168afb05622e8216cd1470e221dec11342a5908e2ada148c1e910a9016e54f8b5110aa07a42b48b530cca2b942d788550fca2ba414b8a3d054a2c5c183805b10ae3e0c14882d9169d0a462f7815d05210b668dc8756854b2ba43f28ae516a616bc3328569052e28f40ad82910be22d54189816f0fca15a45a9866515ca16bc5748297147a056c14885f502be2d3a148c0bb0b321bd437282910f01016e5a88ae5055a2a7c2b4816f00b61b7c3a7916502be2d349cf833d169d0a5e0ef81e714790a3e1a181ff17ae00f471d427784ee019c90a84eb20d2005c009884b051e0a9491a82d925a609fc14b85cb290e0b6c3378011094a072481b8365172a402c88a847b1c7e22840668b3c854b019c122842e85330c2c893428f848a0a3a14bc46b136649542209286851f02641454275902a0a2a130c15b02c108fe58b8b2b05622b6a116c2f301ee027a105c1331b4106760ce83f483971f4c2159089085a170c0e686768367215443584528363008459f419789ae41ac43f40e581ca209487a40dd81ba18620c8c28d186505d6032837c82cb45e4329412d854e213c114918b19e1047e44387130f0e233a08dc2cb05e5046624f8a5d094103c624f84a10c924e2a061c5a90c4e18844024071a27a223a036c2471c2e)) (q (ReplayFast.packedGroup 6 0x3dc58140a3a25e09dc966924d1892010c05090430032028c68c91e31a19028e30580a31bce15e46468cef0ed9028e2bc860b19ae45ec0cb40a18fce410c0c08df28087011413b912f0186010c1a68d39001e060c04f4043821a030c0228c4904ee44bc06680430146136c3c8931900120284754410d8186312492682771b8e3cc471a902c8187011492692cd225e030c007809f08921ec488c40c38af2208c2bc80450032182c897834d001e153c04f877903061b2495a8d24808b0064926912f0c5e04341518045001e027c39b87b11b86061469b40458546043400c862f225e4b34624924d04ee07640228ebb018640fa0ecc0190c5e09dc8978dc51a7207642008dba808b033498c89f500890a8e086912f259a410c624924d04ee1f9c15181819c86394c691867303010a8e13b92cd249a1f9c08680190c5e182c624912f06120b9472782a31a3d0c268218dd123c6375a172c277259a49343f3810d0032182c20081d91c8e346c151c34319ad07668328017189a10fc943410d803218bc8328017189a49349668277225e07646f78dc91be637c42bc8365080237ac9438285021a111c3f08de083b3010c00c862f259a44bc0ec80cd1a4a21c402241d9803218bc92692cd225e25842bc86bb0089010e0ec92cd0085076613b912f1cce00643178f2f01870614022c315013d010e13b912f0102331c04f800fa28a0062006c0430b46003c1658453057e45142cf82430132057c1f7821f04f6169c1438357102e01141ad837106c20032022d247259a0c2499985d70052325a021d145248e19b496685a30b3e169c007821f094e0dfc24f81c901860ef4579400fa28a4b3410f82e5001d00c60ec80450085003e2cf85a7043e0a1c9668b39048602640af83f50546188410d83630682149c15f866d0936330c2d1860b15e60f1c2b685d71cee00c400782030d7e1b1c3928721093a10c443f449d81322e3c3d087192809003e04c800f08623c9478744318af200a400043638cda130c2828363086210fc57942a38b3e090c04c821f0d520a8c10d836310622bca24dc27b04860d5e2fe823b05d900ae0158356854700ac1514493805617da248c02b0ec105ce0158172890700ac41a446b8056235a0e1c02b038511a6015897c81db00ac07644618056134a0cac02b0329117e0158894812300ac048445b805619c222ac02b110910ce0158432886300ac409442f80561d920b8c02b02e110b60158518885700ac42144278056209a211c02b20a9104e0158878881b00ac42d440580563e121ffc02b2021030601580c087f700ac3f943f980563d9a1f4c02b10e90f6e0158cf8879f00ac3eb43bd805623921dcc02b11510ed6015883e80b300ac02c43ab80561e5200dc02b00350e9e0158404872300ac2ff438d80561a621b9c02b0be50dc601585d286c300ac283435f805613321a0c02b09250c7660f88d085cf42f48a3426f915a2f7c9c28a6e84c300042bc8c8e835f0bd40d7819283f705748a0914f031907764c289f7111627020c0d3130405046e893946106be0da205ec31d04c101a607b8133121607ec4894019989a046c276836500d207748978019062232a200cc4ed06ca16a403481dd25ea33c492a847320ca006400a92cd189210d48978341055a0a1436a88d50866466c0f58497074a060439683d502ae159413780bd17722cbc4748b58817b078c08580bd16622cd459b8423037502f618e8361175a2ef405e85ad177e0b9c32f86f486c30f9c3c48635081909be4b2896312ba24e44af865f09210776276836525a611cc6268435225e0d0404f848f089a10fc17980f703ba10443a486b10e2e1a9c13782ad050a0ca467381430c2a2ee2137c1dd01ee13b42d4912f19520bd411c818f0bbe09bc0ad8b1880d3419400c81d5259a00442768c4d225e0d9492a8cf125a6218c1b0809f00d2046c09280f70ed61f3442781cd1162183c75c83711a69046e22682f280d30d941b0809f09da49540ea92cd002244bc142859b00d20dcc07b811a86e7050c1b88aef0c1d0dc675b8dd51c4e398a1b2c5e708490d86966912f14f10d6649683dd15ed0d5e0e18f84869b350c0108001069a222413b8d9704761cdc68a434d91120d3413b8d96869b00046b0852b0af248b2051c73704ee00f404d8d97019a0d349b086c700121a540514355806e33d21a6c4db19ae081c68a43438af21b0c2a486c0867b173465b41a9862207ac0b68481067a472c0d4433d862206ac0d481670afe19aa196c3bd074e0f120decb89129e06f45c14327910e0c9c0f38956852f078c14b81e9138d0ca621c87a4864b00842dd411f823e19bc5c390d116a20cb45d38329064a277a196c5a3023d0ca6a1a811f865a2e945a88667023e295419489df27564cd407b88ad058a1dac5cc810915fa0a04397432d96a2032408f8a5516a22e1c0f08ba50cce0cb4079833d090e11f45d3849b04e62e7a19ec32d023e2954194833d174e126c23d82891f410cf68f98b86865b047c52a8b5103c22e9419487c1117e2e6208fc1e927562e9419489df266a45145d381a708a62d440f2906f023e16bc17c8afd267a2ca208fc9df0652221c0f2906f023e1c3c388863915fa1b6c3bd8617262e11d41048b87173e46e45c887ab15690ca65a883290cde0cb44ef844f195d0cb6007831114aa) (ReplayFast.packedGroup 6 0xc3e15f93168603256408f87bf0e261a840f182cd034e11045ce8329171603cc07b8b1114b1031e4ac811f058e4c5c10493c9157102f6357815b018e02f217dc2fb061e0c0427c430f929a2df2180c8ad12da2f7c1ee8bcc85532f141af8965176207a4179874d115a2ee20f7c48903dd00e601c82a90ca9073e008808d0c42189c317862b0b46182c239830f208a167c24391450b4e118401383db07ae0c5429381cf265e0bcc04f835f005200044348301191d0c3e08f9145090e11fc04686210c4e168c2398b89170a027c332830f05e603dc3b38af5271e2e0c2e384610bad0c3e2d1889b03da00542d3859f08c21b4418a83da84fb15e408f42799396047a135c4ed2591097e39b8da0844f3c3c7c78adf2029083e6a885791aa5081e661803b0b822b7406691ec811b0234243847f243218ac31b408d841e121c23f91450c4e0cfc046924721661ecc2618207063d083e243800d090e11fc317921906c5081e135821883e7015401a41bd8176078c1c540078586478c0038db0831f0e4423683a907f102fe05f82d126a2064c3af8717064d05e60ad884482ab060477e84030285054e17a8d69005105367898ed50e663c6a094c68f0709044e4ca81e91421031681590230a5a3db204ac347068a0ea4249405f823e1d5c15783588077017c11c803a80bf017c68982430075017e0f98d410a1235f413b8d8b1abe14ac6c48579172d00ee2848d7d04ee362c02f8d810076361c1a680950ed628bc6a040958a1235f413b803b00be02546c581f31b12135c6c08d87069a184411d8d5f04be21da04ac3c3225e166a02fc34d0076361c2848d7d04ee362c02f876b012a0eb468981f31b12135c2bc87d50ef21b241038d40812b14248978d7c80bf017c0f98d8880bf0d3401d8d87030e14246be82771b1618442bc805f075a344c3ea87790d924ad46a0405f813e45145e1403b8a1235f413b8d8b24be07cc2768d131b12135c2bc80950ed600ec02f834d0306243c6828d5f1b02025c29f83a9074a109404f84851951017e04a876b0a1235f4317805f1b020ea404580191b060ff40d3405f8a12017c6be40958a1235f4276804b06a2360402fd25f1a2609dc1878d8a808715b42a040158596005200bc669119500568b281ed03d2040407d8015089e051400b849700be044c02184c30976132c29d85c90252119c04a8709073a031402e82208253130c29b8405072e450c0bc411380be03ec0808af322ca1ce40c4405f8022005200bc017002a0d5c0a2844f03da017c02d811302520a04678911b0492089c2854113802a113c00b805b06b649b202fc015089e005c8b2827d00b6154449d401781f64594943834b03d20a243b9802923ee2e4c7844015a8ce07a48b2889b091e00541af8caf286a192c089801700be1e9c1ec411397d6018e1be834a80bf0ddc5794017855a0ddc0de4015995e191c3258015002e0d749ae805f176a0f5c87d87a7097a44cc7e14017995e07b43e2801706d619bc431405f8732115200bccaf0cba07a404f860103da0d7c009801d00be33141d5815702ee0ab40798029065e1c54357818f08e6519a00ac1ed03d200541b392df0026007c0a98e3702990056a338caf0cba07a404f860106be11cc08982ad065e1c54357801502aa07a404f860103da005c260401586be07a404f8601195e19740f68113055a0cbc38a86af08e6191c107801500c60db400bc3e504f200a200ac4b9098613148399133002a005c86d83a326990f96260845900bd044e8938221082a044c894435f82f6451404f83f516b210a45af835f02160f943a986a7024a18044a187b90f9a2a84051815702b64cbc58c43e588522d7c1fa8b5906be05ec2d691e907ca104c453865916b5104e0e283f516b20d7c2148b5f02f619b42d6865916b611fc252435f85e631b40bdcb49128605ec04f81a503c610a41fa81e908762d745af8b610cbe2d640698b5b090205b41888641233603cc2489275011a46343e6845f20c21ed2069c65f0b5a19640dd80d30c261d2c2b9878282f72d240bd8b6108522d7c1fa8b5908f60d7c17182f301ee4db41f38b5b0f0a2c64209914d05490d7e5b0842916be2b9c9c382f3059644a4226815102020d7c079817b085a0bd40149051216910b62148b5f07ea2d6421b847b02f633ec6448b5b18fa10443a486b1082608c430344298cde2d242258429059a106a214c5a31692112c5508b5d0ad20fd45ac836515ce16d45b08e57089650cc0e28ced013e19bc24f84730d6e2c64213c60500b1106e28d85b90bd5104e04f8601163200a489043f596ae1d345a443ef8026007468e81ed19890e7e00a802520ca109c8b542fb97aa25da09bc13721c5030e18380c2854b0bec1524387815e1f621b2c2c7073d0d8e04c824882e70afc0b9435b813210b214bc1e7052d046e032811a83e7087c0f9435781fe171203fc03700fd02562998094868710e420d43158f42194a184c2fb070d096e012825a85cb05ec525407b848601ea098c2c702610a8e21482de8377197c0dd421780ae49920ecc21700b1065e109801a830b0e3c209418181023bda086c3471e65030e6428605068101061a083710081028e19080bb0bb1024648483171e41010e96880910e11003e13b912f259a493462480430fce028c6f88e411a42375c02b800f013e)))) (q (q (q (ReplayFast.packedGroup 6 0x30415a81a316ea2a9c5b68665039f16b435941a3868625145528a4302e22dba0cfc15d05210306060818994922aac5bd8b77129605c60ae80bb0ad20a42060c097068629c44168be0812f2f945f18a7505fa0982047c28700d611cc079819f0332025c03389af04421bb422f8235011e1edc0608489090210fc1f883fb051a0a74897803f19860de418c848b06a6069415a8bb706862ef2060c199033e1bb422283fb2096016204bc287044205240cc819f0dda117c08180fd00d6025c88f801715c1025e0608097031207e481b414989122bca035c28700420524056833f03460eec11d8047000e026c239843501e60884661832726b6504c9f58d1d01d60ca41bc8ff306a60c2c14c828d066e05c41e381cf06122714245803b027e01ac484430986120cb41308b47027e0ad45bc834316e50cb65048b7d04de2f9a184c0f50612158c51b893f07be3aac39d87750a990c2607a866104c22d1c09f8309056a29140698a4286130c2417e8b1d06862c7a194c1a31a3a011c9f59413067e0524702849911be0f2c17b949308a50c9e1108149015a0cfc0d183bb008e001c07d882b06f2062408f8757286a0324805904905fa005c05e4165a74e059218dd1e11cae0b1218cc48906bd0c567b58c7d1db10bee220844b22860b3418f42f7a72a011c469821884cb2504496890d055e0992178c0cd041d0a6e225801710c610fc943896f003e46e41b4426b8dba0a2a10bc0b5042d099607b93810672042c4b6425392260ad448541b988962cfa0d5c6fb0e021b9c390873f0e320f840668880831b401492e8d9e831750d4226805a80bb017410c4169831a05a447688f505fa062c47f80f514c6062c47f816911da11e40c6c0171209062e00b890502d223b447a91470e1e1b6c477818b11e6181c111917f11f646e4179418b802e24140b488ed11ea451c0c5890305e611f4a2388f683171c443bd8169054a23b20b4c31105e602d447a801703d612240dc919b120a06ac05888f311fe062c0b48475074223a421588f08317062c479818d11ea23f417980b500e223fc10bc311233501c623a80710f11063647a82f911e6062e58982f282df0084870415f9e5631f480d412d81ee277208bce431c4237cc69182171bb1028e051875e81a309ac943408d928e23fc15a8970802f05bc09680d10cda167c2d3808d0c42005c43790b5022e0f6c57941178a0a0fa43444017825a18840689145013e168c1898473022e19b4179945f002e057c0c5829b272e086c996418b86be2f04334896305e603dc3e68b0502120b141ee858328021d345d7415f86be03dc2d3859f056a10f4648866720de1c543878767058a16ac31f86af0db606fc0db8653031a0dc404d863704465074129932d1505005e04f80f706be00a44348bc112c62d0c00b412d81a2045c336914528fe398425281c703920c4c2d1818b0b4e057c21f896f05e6027c01480f702860a048978287025a1f343b9415f8b4e18c41b087cf113a2bca068c5a3232e0724650848701a2045c33683130b3e169c318918b08b60cb4a4b889d0f9d045e08b831302bd045e08b866d08fe12940e481c50c0618b4033826507322bca08bc66d08fe12940e281c90c06045c1898264856725d44808969115a2522132c5fb0c62167c1d38561246215bc28283d884ab0ab418f82ad0b0e23c418982f10fc20c444bd80bb0ad20bd43308307056617c40ad82f704aa087441c4255864210fc1ba82210412095437186e10d5e16cc13289a685ef0ab47f9831f00221382178c80f05e22c52161c80b00010a9e63b8f0e829b048402d40c591661e049aa40079c0e48a496683b7075a090c11d834517a20a9c1b7837501a23fb4226844b087e001c0a680c50102000401b8cd709b61afc36386c30d821c9434587770cea482c7f48cdd1fbd031617d82c30c2240b481a8f7907922024062873485870b0c17b83151e3e1ccc78a4315806e335c26d86bf0d8e1b04838872520ea1a2c33a920b204a4acc4088f9108ae0fcc81342f79db23dcc65d8f6e829b0d341618db5029a36aa161c61105f505361e48809030e031439a82871a4d031616882f71635001e16180c51b8a36a46a78579000d0316062814c858740a48198f7710ba086c7a740c5818a0b0c39583dd26310a9e966834504860344226844b17a20124654810527d6037c68e85a910c61624153830f84320c7a180c14302660d32163c2b505e5078e0e1941c817f240421e83e2817b02f44f18b55017e50d406440bf83c62d5405e89e303d229644ac811f0f7e1c4c3a78b95286a2e2c5d491b9174611dc8b28b9d086e0f9c2d6841906a602fa0f1c0bd0596278a05ec0bd058e049445a83231ea5031e36d93c8817b0b1c4ac81e3024a047c596830114b22d5445a8f5303260c6438987150e1e1a8436d80c701ee2e740858439017a4fb2180c2c7024a22d43ce8b8a858f2e541938301086a0b1c6768a58858f047c4ac8b5515720c5419382c7160204243df870f03c60c6c05d830f0c3d0c9e5d4843d06010c561808435062a1bc45c54315972a2e2c52c8959023e2d543df870f0db60c6c0f191b91746057455c80bb1166187c104810902162c0498b8b9c861f05745d191b917150c065aa83011752047c55c856912b21efc38786db0f0208243898787115a2e7418788cf1601) (ReplayFast.packedGroup 6 0x26940f682cb089a0b8c85d8a8d15960ac421b81a68213042400b810b00e22b5c9fa87130f0e2ae415a843d115a233c5658a8d087e03ea084c10b027a07940388137270a042209bc1e5024a04dc0b182b5087a22b483785ab0b5e059415f81a702e205dc509843f142d05de15f81a882e32acc21f8ac482cb28345438a8515020c44320919b087e040c05584a30771058e0388a1d159e0c448cd80b5157d04de085813d024a01c40b18a1d02ca161c54587bf0e262adc3a7881b15921d3409b416580e20afc0b28ac902e2037e06f80e082e3107431e4165857e4d1439780e104ae0be467f839a82c711d40f282b5087a22b4474906f01c216bc1178b13142e4d14506413d83ca01c449382b5270a241c09e89230bde11d445b82f912322c4c48f413d862219040798287065606a448b413787ba2b0a094c99f23720f744cd4119802e01c40858927143a2b5c0f38109957e0f7456191b901462b3a038c07102121e745574109821201c4557410982120464094813702460b04070413780e2284a094c11900e210d4509810900e216449c0815b055e03841918a80823301c408c844f132d0466166811902470b34337841b0b4a030c0e294328233046408480e107360c9438a870d286a521c4ce847d0c7a267a08cc071123904262d180bd00e350d408482f30cde168c4d2844b00e2079c11288f912f2028c4cf410980e2148c08582cd0ed216ac08c82af02121efc38986f322b2088208cc44b059a19bc20d85230b760d9408c85a300ce042c5468a850872326c17c82fd01c228340b5842680e3112c33781190b4624a429182cd0b4a16ec217841b199224840388919100208cc0b581770136241c457892280e30be4038892311f2247a08cc10b0cd20bd42d1811912520c441838289120e0384167815b0be2231c0b441198622168c08c810b0cd20bd49ee87130d42079c337844b06ca04a4091943505e608b41578109027a0b1416682890119048e2d1811905ea042c33493dd0e221dec22591df0cde23e450c944708e619bc85a844b11f2168c08c810b0cd20bd49ee87150d5e079c0518123133d04a65418a0d11f2028c543412381ee232418380e08233042c33482f527ba1c54357866f08960c4450f8ac1288e23e485a847315a2269407b88928217042c00b8ad4821704a450d8119134224940f3810b15a60ad421e8123026e03842f882f9116e259c23a85af159a06a4544413796262af2091c1191342042c569843d056a24940f382bf1ffa2a22085c2cd0216048c544410b823e04644d082af0a46112c01d810b034e338404641298232268408f938515a6042c55e41238b7a1da408f411982322a24171811e823350d408f8ad30562113416581a722ca10dc563410b889619bc331892503ce1e7485a88f91436268456682fd01ee09ca07dc2bf034d038654980e115362a6400b80fb141e07a44c98a91153a1bc410b8435087e2a5c0698a9481f7042c07d89928217246400b8a9d151e2a4c0ef80a3152e11f42468a9081f7005c54e8a8f01c24e1454d40e1802e19bc54e80e1141e434454940b183d612240588b0e81c32a4448c8a8f152619bc0f3844b11f2028c54b40df84ce4ee437c811d08bd033e0b48137105248dc3d740c18126030c57840a385fa11ec531409782320ea41ea83d3039247fa046c13b09e9018699e85c702c900fe1438221272a4634229803f08fa44bc7f9906d0f0a27cc8bc8cd908e100fe01f823d04460a1c110808f00d611cc21a80f300c24f4c00b848f014602340608097056a17049f88c7d0e261d1c2084097802e03049e9809717c229ec56b8977021605c204bc0170f3e049410485ef081e244c50e91d1012e1acc4bd81630b564dec51c40c1824a0cb4207826f14ed0236046826f17c5023606082b5011a2f92060c03b0b820ce402990ab02164744562408d824a0ad40468acf14ea0b9c86740a380c2005c04793d3047a088c1438221041201ac07980a316ea251c5228aa716ee2de45b680bb0e0e4e1c2b486650b5a042c58f8aed0d660a4413385ed27ad028e23980f301462dec9c78b6e814703cc2398017014608242b482510dbe1d3c0608b7f17fa2dca060c0f308e6049400b80a30ad2123c9e98097036e05740c481bb1485028e552938f1555025e2f78661092e126400b8d1d272a082423985690d6609442d586e30e1a44fc1c083c1009604a407085b1019d018601f82870442023c0358097002e01844bf89d5139a274c4ca89d1139e19844714061802e05a4111820900c2267c4c48a0501760b9c1274097847a0a1c110806b028e040407d87b7119a0844226818b102a081c08f4061847a088c1048473272a03d400b8499092e123c03083810782012c09480e1274e4f1c067406180c206fc0db8097227e11741f389fe812f1d6c3af86e10e2e093c9e285de80c31e7c03080a3130e25e44c685ad0d66262a030c1690c7617bc4c789a50176067a01fc23d04460a1c8c682210412023c0358473086a03cc08381c703a6051406f8061096e4e5407a8453024600fc6618017051a0a8414e906d06f20f1c1a98cf1230e4e5c9e38ce70bda0f5c1c0848b0182068c3cf81ab012e028c4c641ab8356267c4fc81cf140106ae05181c1130d028e0b4882d0ec6057405189a4834703d44bf89d5056e273c0d581fa8183)) (q (ReplayFast.packedGroup 6 0x375a002c021050a0284000821b000a0a1c26f803703fe01dc36386950042003c87790ad07521f4203bc4df006e07fc36187770d8e1a7435f80210596006c7088dff184e375c06a800f13fa0ea414a82931c8a0cd484f907f00fe1fbc33085750c1a020c09386f50aba0d22002c28700420a14050821b014a10d416581ad01ea00dc0ff86c70d2a1afc00082ad019a039c85190ad000a05a403c8077184637f40c1830d13f9029626f803703fe1b0c3bb86c50e160084000801b1c9e38446ff87d50c2241fc4688e451c123364168830315be31fc0c38e471c8211946eb40a1850e02840918cd70d8e1a2c10d8099014a04a666b86c70d2a136c1aa40a59c9a38040f98dd88143048c142821b01320a1c05081291ce203345f780a48253048c14380a119ae1b1c34581288143006c142843519ae1b0433a86bf0d96086c01082bf05960b3404c82ad1c2638046ec800f014232e419d83b306de0a54097906f002e41dc417412980aa51e2091ccd702331b0433a810a821f006c1aa8e10821715e484a84af2459039e00d8e27019a39f43c78f9481cb375c3d88eba803709ec00d401f845a0bcc18d835e8037006c13b801e81bb136c90540c58492078c06240c1883e370a012c4ed0049007e140827f003613b400f8025802e32a200fc01b0042088413f80dd21c21694140801f0df209b4a128c330c9a092406082151075007e00d802101ba0a042d2822104fe06c4010826b1866009400f864d0962092206ec27f0036008411080070492078c14080c584920e0c0ec82e90a7a084c8c3802504d5030e01d80210442080436187770d8e1a2c2628219009e1e44a3c80d31c06427471040938ad2031202ec5df056a1c3c44881dc809b03245a94043802e064a00dc27b003500be8e8890c80370a0400d4027842207ac587401b80422454363868b063e009c00d8043006230cc1bd805b007608dc08592671f4d006e0138ced0035009e2c7801b228a009c37b802700361fac13f831f008600bc05581eb009a09b40b586ed119901360f5858f04d6039c0b3872900b900be13f802f0035010e13f801b0fd60c7c1348211071a11a47bd40278036451413f8027048e41dc0ea402784fe169400d85e30bba1fac18f80271866010c05580b50c8207ac3d9804d04da32740cd88cc809b163c13580e708d64cfa021c27f0fd617742d28027005f09240498f7a804f0a741b984230156053a00ec7b11c75006e140802100360c7c619802706f6005c00e886300b6086401d876b046e013c0858a3e803b163c41d8013003a007c091802e804f0c7c013801703da113c43187e2804f09fc01089150d8e1a2c00d831f1866163c0388017004e218c37b805d0432013c0218c7d063e30cc00b88630432007c37b80c3009a3fcc00b8855017a18447d840c3893206747f9885501ba047a021c915069a050c1708a3f249221ea013c01701ea10d413f8021063e082419085cb0b4a112c19283f3021e02f408f8569004e064c3b7826501761e04371816102ae030c63e84ef083e382c1058ea2804f0d340a180010db23f442018fe080370084013801704fe163c18f801b04ce095c0a8802906fe1dfc016401b8426099c13f801b1e66010c08a402788c6009a026cea1031a3eb2021c0ad13620922013c27f063e084c1338043047a08ec66c804d022a08d401383c113060394172846e8087010c13f831f04ce163c0948115002e1bdc12480ad023104a613f82671e66046601480e5845a050a021c31f0426010c0f181d8808709fc18f821300b20a7c2f1853b0a5e1694108826904ce163c1248043022a02b41ff80e480870084799804301cb112c579404380b2178c29d852f0b4a168c2e581c300860f3c1c8860f089603940c988a0822b0a7c1b941138af23682088cd1704be368a085d0c32815042680d85cd203d03ee163835e81f307b4337844f05921694228811102de332413584fb1001039600b866f0b761822070c3b506e5037e67892550865034e01d80cd01c901c6038835f00e2034c06f8aa5086e10e407040df80e22a7c069813d132a10f45558523059a16ea069c071153e2aa448d80d30e9a03e2069c071002e2ab45548aa501be2844089879d042e2aac0698aa681bf01c4554891b01be2a9c8dc80f987ba2a8a06fc071002e2ab423d8aa501be420c1f393410eb1038655594351329037e03880e1155619bc06f80f9132a42d454f40e180e2038454f40f981e601c407b8b1114210386079807101be03843788a1101ee23844ca40e181be01c400b8aad155210d4226843f132a2a9407b80d31422085c55340df86be01c606f810900e2268c0f4811881bf04dc07080df086e03ec0f482cb03da42ec50b81e101462aec07c8ac481f7037c21a81370212042c37881a481bf04dc084811502d2079c08580df28b241bc4ce85af087e03ec4c840df821205a409b8071055a161c0d4899f08ea1d1417c80de821704240b481e7021625e417980a30251045609b81e90596113417181a70562245c50681e701462a0c07c8a8681c304540b181370212265c48e829703d20b2c83780e10b5e2a020b1c109086e265c558813d8596459208ac07100b604244cb82ad026e07a4070c0e1120e04548a340e1827a0e6c070413d94260456388877b054a038608a80e0826f005c05e80170212) (ReplayFast.packedGroup 6 0x440058037280e1b0433a8c7d02160072028c2890011002e004801b0006002c0918289225e13b413a80210442012c1be817510720c2c146918d00a20eb411d80ad076a038a028c037280e1b1c34a86bf0dce137c3d88873021d00f60c882ba8017002400d800302460a2413a836f004200040038249044601c419080030442082401b94070d8a1c2c363868b0d7e1b9c00d81f10f6201e47088e410666015c933940f027204ac065824f0dc6058406d82d50cfa09740ac82af05fd002602a8009001631f4010901e801700dc001801b03fe1b1c345803d00aa0144004806f0016136c0a881690d8219d436286ff0e421afc37392ed02be3a947d88f8f0d361734256946f080e0af4131866907ba18cc9fd4009800600f402a803700360c7c0ff86c70d160a2c01084ed00123f3c75d903d07fa2fdc81c8407205a163481f850d0682500c0458cf1047238e2004c003007a01540048051811a2062004c03d000605440b48009019a00dc001801b03fe1b1c345803d00aa01bc0a8816909b61a6c0ef805300a2002c36086750d7e1b9c14582f500ea101c1218e131856388424a84ad02b6098a03ac2431c99002601b800303fe1b1c345803d00aa01bc004815105e605a426d86c10cea1a5435f90750ed63ad42e6946f06aa32041ee907b095e0e247574055807a0154091800302a201d426f801b051601dc0018075006e006c18f81ff0d8e05440b4872105160fb40668243043a38ea03bc16905ea0bcc12184df006e07fc363868b00de1a6c0ef805300a2002401086c50dfe1afc83a8079019a20dc72584071c9e12541d4815d28da391203ac08d0266069a02ac00300360a2c010824300a900f601b81ff0d8e1c845108003003600f403a8011203e0a2c09482431c7901d603a8007007a000c008803703fe1b1c34580771f9e394c09986ee80ef000c00d831f007a001c26d812900ba045a03ac007007a00446ec81291d7500f60e8803c808b000c00d8045051500f601e80030036004401b81ff0d8219d414587b10216090c71d403d8006137c008803d0bba01d406b807680f300dc0ff86c10cea000c3d8810b1c3d01de2d185cb000e004405e811f0cc2000c01b801b063e07fc363868b04120a2c17a807101261b6c3878077026647b49ee84be80ef047c001929f01a6250202ec36f1c0900f603a80350006006c00384ed09be00dc18f81ff0d8a1bfc35f86e704120a2c17a831104720c1c1898071003238342d4886319e20d1c2c0858900ee04cc932803d23da0a341b9848305de1a6c0ef92c505760adc1c9805c80ef001c26f803703fe1afc3738003003601dc14687b110cd01de0038003018501d6003801100ab00dc0ff86c10cea042c072403d8432013c581812504a900d6001801b22d6004c276828b062616a467881210e85001602d8121062633c2001cc7d013200140018da304363d2410f80371986080c35f82cb006a090c11d8f6b050e026400d8f8f191e368c80f86cb041a092c12682d319720a4c14a86e700aa00dc6678ea501aa098c25984b50b0a07d401e800d05e6395c093403da03e368c01b8ccf016a03d437a857d180500d600280990006368c10f80371986080c363868b04363d2402a94791c79000e14380050062501c36387211442087c03b803d00ea001401a8031280e1afc83882cb059a08ec00d8f8d00023da495982ab201e404c2ca801719e20b941828003203901de1218034807b001410f8ea30062501c3608675043650647364035806a00140189223280d00d601a8005043e368439b8d16806b01dc0028031280e1b1c3908285043e00f434a8e27006a000203bc0050062501c10f821b0d8219d471d94191bed00f601e8ea280eb00140188119280d00f601890cb1c4e373a002c099050a001492f803d050e0d34003802107a201d46e38dbf1b86137c03b4075800e01d46e08dc5080e34e203ac4db000e1e64361877700ea01dc66e8db080ef1e6436187770c2241fc2038d2e80eb34cc6de8a2f1b5d00f61438021050a001492f803d0002001c10d809907a201d481e903f080e3aea03ac4ed006e0084a0386c70d861a2c3bb807500ee3d3c0f98eb680ef137c308907f080e3ab203ac00700423acc81d8a2f208240ba01ec2870132086c1428005000e335c363868b024600f400d86bf20e201d403c83d100ed01e609a8407099e3d4203bce7f1d5e4acc11d8e7880eb026410d8285000a001c66b86c70d16048c01e801b09da1afc8388f93047641047ba92b3206100f60a18f4703e63fea007c6110639001614380050042003c04c8dc7050a0d34690801b1aee2f2c6b39119109a36cc4b980210132371c88c8d210f321b1438586c70d2a00f426f834d059a01d2007c2870036001404c80771af2348c10d8d5d26260a145eb86c10cea1b1c34e84db069a34e40c1834900f2371403f833b087a003c6e0407f875213cc6da40798132001403b8d23050a0d3400d8d3926262f5c3638695059a090412484011b6a36ec66c858d0d3e383203bc737000a086c68782872086081203ac07705a200f41668099014e01d48c38527194e33c203bc01b0606182c3088e0d14d900161428037014207fc3638695000a02640108e5300020a1c75d8035830642b2002c21b014200143d8803703fe1b1c34580211c9637fc02a8035050e))) (q (q (ReplayFast.packedGroup 6 0xc02b8f0c807315e401c4057800639942058f2c807b011401e8053800637c46a882d71d8d00f62bc82d8803f0b2c10d800b050a00f411d82870006001c21f82bf086a0ab4018827b06f2014c02b8f25000600c400b801f21961c6c838805907623b440fe8ed700023b8c04e8f1c80b3000c79140578006330c7618edf1d9e418c7868f0709ee0b4c054405388420a6c59c403d850e000c142800b049210fc00b82cb057e086c21a82ad208600f4661801f0b2e0f1c0298df31aa63b2416b8f0e80a7000c66180450e321c7439d83e107be003c6564045800635147618f0d14b6379201ec249002e0dbc4318e0d09da00642d4810d0b16103401e83c308d6137201ed2a9115622ec0e680b88037000c0aa400b850e002a007c00305e1002e001800b043601140078ec5000609e40018f2b1e5228b41bf82a31e31003e00d800f001600f4022c2cd03ee004600b80108037002c1a7801b016a0bca01ec37f24be4b8200dc31120ee0d3c179401183d633c4278400b80060b2c0058011048608ec00d800f04f1006e01a80170136064c30388528023002c165821b050a00440078003003500de21e822a802309241118071057e0b341568035002e0042007c0031452047c2bc88b9041d002e16582cd050a003c005823b0006005c1bf8081076e128424f81c50c8e4f3c51b8fc11395002e14282cb00e20afc166821b055a26bc111800a806b000c0c08eff0812050a005c003002e0dfc04080110036000c0058d251a1a083c0c1843d14ed002e001800b026a3722008c003064205a40088fd31b1e112466385770ad2474486789d513521b8430685af0b65006e7628f291e56353452d8dec802305a44bf91d11315003e00182850596086c00b800f0476491c1bf8081009251f401484d10ca2021c0bd809f05fa289a007c003002e410c1bf8081001e37b46e48d0d0fce37c46f98ddb0af20b6a007c00305e6003c6a98d510af22362007c00300163b147948a5b1e55002e0018a29026a399c52d8e548013000c7878e6708163cba001c003048e003a001c0090022006c001831f0016417200dc003063e006c702800900420044022800b8006002418f800f003600dc005828a80234b340074009801200d401e8c7d1b460044010837e8023137c63e8009040200443608da10cea15e4835922c807b00d4001801b007a00841108e05008b000c004803b1986080463e86c11b4236746cc8675067900f601a8011001231f408f81131b4500d600780030036008402483ad044200d4032850d1c0a0d1402940378486003a01ac0030042003c003801b06fa090c13a400f8042003a00ec017091d003e00780670006088400d8e050006003c00b80090076006c00e8aff048a08f4145834d036a13a49e8861d03262bcc07e8404803b000c0078277051e1b1c3908cb1001200ec2ac855f144236646d080452646172c0a6400f806e003c897800f0096007401e800304421434032801b0432381414c8345006a015c00b86f10b524e5412c405799920e7c46940358f4e4d4c0ca400f80ae000c110904303fe1afc373801b09da0a2c00e803d0a1a0194004831304320c2c1468073107616a42c08035001d015e001801b003a00f4145822100ab13b4286806504720864702834709060ea4078403d8006088400d805c803b007401e8cb1051e1b1c3908a21008b000c004803b1b3a36643ed8da0807b007401e8063007a00740018009009600ec1be8f270192025c3ab403d807a13b400e9480807b006c001828b047201c400e815106260bd4110820906fa033c08f80bd017622cc33086db0e1e0f749ee80971695007600e8037801231f4088401d803a44bc022401d803a2054025828909da000c00d89af002e475c2258cf110c6228c12d93ca803b00741a3801b00060a2c189904303fe1afc37384ed001200ec00791d70896095470685a9051a160401acbdb258a34c200ec4ed006a178c2ee859d089e000c00d828b062203d41898009017a007403e83c307b611f43ab900b014604b200ec5cb00120ea429d80ed00b2402c277847b0181003e004801b1aee344439b8d788013002415c8009048e000c11080090036019c702800904ee00dc0ff86c10cea1b1c34a868b0d7e1c9463e8037182638ec06e8e328017011c1ab881d016d0026010800f003a002c00480370006088466182030d8a1bfc02a805718fa057c7d88109027600f202bccc30036090c6478e31047631f418a8f8f05a6089a02ac037001e007466182030d8219d4363868b0d7e1c940058c7d203e482c804401d8012011c001802104420074032850d225e13b41d680538476014610c80ad01c1007600380210cf1003e0078021001600dc661820318fa1b1c71e868b0d2a304a007c009102a003c01b8003004208840ff86c70d2a1a2c35f86e70016006c1be830b186646341468c131c262f6c724400f806e00840ff86c10cea1b1c34a868b0d7e1c94004804b001614c46098e531c861f9c905400b8016003c001831f043a0dfc0018c7d00360c7c01b94070d8e1a2c702827d1f5e40645fb9006801f0144004801d0476002c63e800f0036000c0088037280e1b0433a86bf0dce0de47f98e31051a042c8098c4f1ed20aac7c6400f80a2002400e823b00d600440058037023e31f426f827d05863da4007901c803b) (ReplayFast.packedGroup 6 0x8842e5801700163474011823b05ee011c27781db03260d340068c050001008e011801b002a347407a8009003a0a042ce85a504420bec337800b002e02f43fe8029038a071c0e48543047a0bac11483bd0326138c3ab85ed0e61008e0048015003600742ce822105f6002c00b80bd00d600a411e81d5075e065c01140298016000c08f401d8512006e0048325003e0a2c1f9804b0012007c192828b07e600fc00483250016007c18f91430b4a1774145866f0932006c32081ef070e0fac0a487b304e1006e0148009064a002c00f831f22860a2c1f9801b002e02f400a8043035e1dbc758826d003a017c799802a80530024192800b003e0c7c8a1859d0b4a008414583f3002e02f400a80c5047a075483b81970046310c01f402380a2400c02f876e803f002c08f8243048a0084001ccc3009e000c02a80cd1189006601380310c22008a00ad4350042006402c8057028a051c00482210202049400580150886450c00f93530422065c0448454803f0024005805b005200cca1d806d09b2007a02bc0090032002c07f80170f960fbc02b87430ded0166144801880af07b409290d504421f2c33b892b00b100660048057004203e400c405999860884619801e8033005c00c40578012015c2278150803f016c00f405786260062014c11f00b6014a00cc00903da052c2318863061d002604c821f0011002e010800a802300ec0118039003215c4014400b8022112c005401180ce0024008800b80ce002a001c003054d0156001820e80a7000c2e040518006105a025c00318dd012600183be808b000c3d7403f80063c2a01ec0031dd100e60018ee68067000c779403180063bc2014c0031bc1009e0018ee48047000c77a401980063b2a007c0031dfd00360018180801701c4006800f0012088410480190016008c8a28029011e040c40e80fd135e009c1bc8a6710560d7c17980fb046207945e28b3505f200f2013c023044200a440e89af011e415c829810306de009c0f582830f9a47240eb402984420a2c0148007015e02ac08a8ff28053451404287d906f222940bf40238006008c014823b00623fcc01983c501f62f044b1820f019a013a019d395007e125c0304031805208ec011828b06f23fcc758826919b210841e08153003500a60118071135e00a47f98017000605cc1bc88a5044200c409f8b47146e0ad4332820f025605cc51b8569008e4ec403580f504120c8408d8c93016e06141b980910b5602ec45986e10c8a16cc0bc82dd0a5228ea018c00300020d340c080391e0900a64d7828b0442008c1bc8ff302e609a4210801b005202b4059882a8047001c4d784ed004a012c082801710c600c2005c009001e002c1bf9145010a1bc4897400b8012008c006800f06fe08ec110837d1072143401280170006012c040800b04664ee42768259068100c6678825a80470dfc00789af00320024110800d0092008c05a881d01560a2c08a87cc8047003c4d780490012088416f837d02ea143496684ed00a1002e51b8fc100150066001800f001200ec00c803104763784011800300663bcc77a84d706de3ba42e087a8806326bc003802280330024007800d003208ec01d80031bc2069c77985c1019a02fa00cc221135e006440e80af01560a2c08a88388033000c4d78ee5000620e42e08173002e28da006c44d00120032007c313001e112c0078a7f0012090c13f822106fa01542124011837220e2007c003006209fc14480090442082417a8311048608e482180710022006407a8ff306f2008c3978299078e00f41e090b7079a0e3c24c80e9009e011400782b304a6083c15380f71f1600e4792400f800603340078d4b17ba09bc88b4045808a05a2027c0031a1a37c46f980391bc901160018633001e354c6a882d91a8900f61af80fb0bbe258c5e080c70e1d006600480d88023000c21a827f05120bd400c84ed1c1a0dbc1a38cf10b52004406c8255090602542118259072a041c022803d02d201a418b8e62808b000c6e48deb080237ba01ec003019a003c69288710ac500c61bf800304860a2400487af02a209fc110837d00aa0bca017c0030f5e1e8c0b44023800600ec7798ef500723b9a00fc00300763ba40118ee68023000c2ab400d85c620e2005c0031395002600582cd003e00bc006827b050e002400b81eb091233c400c811f017a13c44418b2504c20be41af400d800600bc166801f0436002c156827b050e002400682bf00623c3c0088f24806300c401e81a108e610d400b8641087e12241548cf1034a0d7c47484f1110637a44568b2e807b330c01e40118b1a14e2006c2cd050e0042004c287005e0b3400f800b035a001c0228009050e06b413d80570af2322c11d800d11063262008c00700220922022c0030302050c2058f00805f0b34188801f8006086c00582ad057e007c0178007008a2ba411d827b050e013c7828f0f008603ac3038cd31e49013e0018007023e01c42b4823b1986026c0298043223a181c17680bd0bd226ac2f68545197a0a9c2bc807b06623b1c771856b009e1a0a029c57900010116121802f8006007c1428287005e37cc6a98f05198e225a017c01f043600bc6618044805f000c142801f05960afc00582ad09da020400b85a9086a047c02180bd21b22dac3b7938100e2088c0174045823e01142bc805280af)) (q (ReplayFast.packedGroup 4 0x16c006801f000601c408f8569002e02f400a800900420a04397800103261dbc1158ce7056a2d340dd8b4e8003003c00085cd009900460068003001219bc0d8841b002247d40f581990cee0c7a008c00d00060024010831f07de20ea006c00300120034004801f0516095c0018017002a002c00c805b1d6209a400d8211002211a41c3817e8037002c02d828b002e4c5c01a81930c820fdc0244019864a0fcc024400d846e00e2001c00b002e02f400a8009001a006c0018023004e00a42298021063e0074047881d1866006482b84e901bd00a60798435023e02f433080f504561dbc00e8a2b113d008e00d800d002a0024005805b003b0a0460d401b801a10d400480030516095c00d8027003a1904077804a803b00243b5800b002e02f4038801501ea064c115876f1d62007417e817d128206f4572401d947a3ff4512401b801200340058003004208841458257002e005402d8eb1002207ac1c383eb022900460c983010059000e00680150012002c1218239048a000c0d980108007002c08f8243048a000a006c021003a006c17d80f300120c942e5843500e2002c08f8569002e02f400a82210412008c07a800d007600e40198027007a3c4426c80430ede27c40988af902821a8c3c0402383d6023c3fe400d8036002400a801d0502) (q (ReplayFast.packedGroup 3 0x3c9c009886480070004005881500020024001800b04ea001c00b8085063e09dc0624003848a0084005811f0012014c000800b000613b40024003802a0c4418382f50002002c08f80090cde3134276916b04fe167418f80131c0a000c10c88df01da017c00640039c0a0c940688229042607340e381d3031e010400187fc801b08fc47b400381ea005c05e84730eae402c5318b270b222772000c00b002e00540048003003e00340088001034e003c0f58b9b0502218c397831f0cee072c0b69208801f069c013800b017a00dc3b740018022003400f80150012002c02d800101fa0a0408e846901624c22000c00b0022) (ReplayFast.packedGroup 1 0x2c00480010006001400388150049001e0058001102a090c00580090002000c0028015008a271c064802e800b008433781b102de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30559 : (runProg 6 (evenMask 217) (s30559,get4 s30559 0) p30559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h84 h86 h88 h90 h104 h106 h112 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4110 u120 120),Z7730,(R u1 Z3 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5048 u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2143 42),(R Z5998 u68 68),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3163 127),Z6930,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4518 u38 38) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5433 u36 36) u87 87),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u112 Z2378 112),Z6278,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,Z7107,Z3327,Z3327⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4748 u72 72) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5616 u36 36),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),Z6683,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3586,(R Z7244 u82 82),Z3586,Z3586⟩⟩,⟨⟨Z683,(R Z4911 u36 36),Z683,Z683⟩,⟨Z1871,(R (R Z5753 u36 36) u38 38),Z1871,Z1871⟩,⟨Z2912,(R Z6821 u68 68),Z2912,Z2912⟩,⟨Z3854,Z7582,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4166,Z7770,(R u65 Z26 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5115,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R u122 Z3209 122),Z6980,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4558 u36 36),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1387,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1387,Z1387⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6430,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3434,Z7133,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4807 u72 72) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5660 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2689 84),(R Z6728 u68 68),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3639,(R Z7278 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z712,(R (R Z4963 u87 87) u120 120),Z712,Z712⟩,⟨Z1919,(R Z5781 u36 36),Z1919,Z1919⟩,⟨(R u122 Z3002 122),(R Z6845 u68 68),(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3881,Z7639,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1112 86),(R Z5140 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u112 Z2274 112),Z6146,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3242 63),Z7006,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4612 u38 38) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1423 90),(R (R Z5480 u38 38) u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7177 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z588,(R (R (R Z4849 u36 36) u72 72) u96 96),Z588,Z588⟩,⟨Z1712,(R Z5699 u120 120),Z1712,Z1712⟩,⟨Z2750,(R (R Z6752 u68 68) u82 82),Z2750,Z2750⟩,⟨Z3696,Z7348,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z737 15),Z4994,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1973 u104 104),(R (R Z5814 u38 38) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6876 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z3990 u72 72) u87 87),Z7673,(R (R Z3990 u72 72) u87 87),(R (R Z3990 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4458 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),(R Z5163 u38 38),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,(R Z6210 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R Z7048 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,Z5596,Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z6610,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,(R Z7222 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1800,(R (R Z5724 u38 38) u96 96),Z1800,Z1800⟩,⟨(R u86 Z2799 86),(R Z6782 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3756,Z7436,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z761 15),(R Z5019 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z5862,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u122 Z3108 122),(R Z6905 u82 82),(R u122 Z3108 122),(R u122 Z3108 122)⟩,⟨(R (R Z4038 u72 72) u120 120),Z7699,(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4130 u87 87),Z7739,(R u1 Z8 1)⟩,⟨Z917,(R Z5055 u120 120),Z917,Z917⟩,⟨(R u42 Z2151 42),(R Z6018 u68 68),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3175,Z6943,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z225 65),(R Z4530 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5440 u87 87) u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u112 Z2389 112),Z6306,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z518 15),(R Z4756 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1532 90),Z5626,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6703,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3598,(R Z7252 u82 82),Z3598,Z3598⟩⟩,⟨⟨Z691,Z4916,Z691,Z691⟩,⟨(R Z1894 u38 38),(R (R Z5759 u36 36) u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6826 u68 68),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3861,Z7589,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4184,Z7791,(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z5121,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2224,Z6090,Z2224,Z2224⟩,⟨(R u122 Z3216 122),Z6986,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4572 u36 36),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1392,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6474,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3446,Z7143,Z3446,Z3446⟩⟩,⟨⟨Z568,(R (R Z4812 u72 72) u87 87),Z568,Z568⟩,⟨(R Z1628 u24 24),(R (R Z5669 u36 36) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6736 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,(R Z7284 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z720,(R Z4980 u96 96),Z720,Z720⟩,⟨Z1955,(R Z5788 u36 36),Z1955,Z1955⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6852 u68 68),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,⟨Z3885,Z7646,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5146 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2278,Z6159,Z2278,Z2278⟩,⟨(R u127 Z3249 127),Z7025,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4628,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1430,(R Z5497 u87 87),Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6554,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7186 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z607,(R (R (R Z4856 u72 72) u96 96) u120 120),Z607,Z607⟩,⟨(R Z1759 u106 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2774 u38 38),(R (R Z6756 u68 68) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3715,Z7360,Z3715,Z3715⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5003 u38 38) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1978 40),(R Z5825 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3068,(R Z6884 u82 82),Z3068,Z3068⟩,⟨(R Z4002 u72 72),Z7680,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨Z146,(R Z4472 u96 96),Z146,Z146⟩,⟨(R u90 Z1264 90),(R Z5169 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2342 u111 111),(R Z6223 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3273 63),Z7056,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4726 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z5600 u96 96),Z1491,Z1491⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6622,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3555,(R Z7229 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4891 u72 72) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,(R Z5730 u96 96),Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R Z6791 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,Z7450,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z785 79),(R Z5024 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2102,(R Z5887 u82 82),Z2102,Z2102⟩,⟨Z3116,(R Z6909 u82 82),Z3116,Z3116⟩,⟨(R Z4046 u72 72),Z7703,(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4147 u96 96),Z7754,(R u1 Z18 1)⟩,⟨(R u84 Z951 84),(R (R Z5091 u87 87) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6038,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨Z3197,Z6968,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4542 u96 96) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R (R Z5444 u36 36) u87 87),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6326,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,Z7118,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z539 79),(R Z4763 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5642,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2647,(R Z6718 u68 68),Z2647,Z2647⟩,⟨Z3615,(R Z7260 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z695,(R Z4953 u87 87),Z695,Z695⟩,⟨Z1900,(R (R Z5765 u36 36) u120 120),Z1900,Z1900⟩,⟨(R u113 Z2952 113),(R Z6834 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,Z7603,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R Z4322 u87 87),Z7810,Z35⟩,⟨(R u86 Z1057 86),(R Z5128 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2240 u111 111),(R Z6102 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3227,Z6990,Z3227,Z3227⟩⟩,⟨⟨Z291,(R Z4586 u36 36),Z291,Z291⟩,⟨Z1401,(R (R Z5467 u36 36) u87 87),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6502,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7161,Z3458,Z3458⟩⟩,⟨⟨Z577,(R Z4833 u72 72),Z577,Z577⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5675 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6742 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,(R Z7290 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z726 15),Z4985,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1959,(R Z5795 u38 38),Z1959,Z1959⟩,⟨(R u63 Z3030 63),(R Z6859 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨(R Z3931 u96 96),Z7650,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4428 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1151 u24 24),(R Z5151 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2288,(R Z6174 u82 82),Z2288,Z2288⟩,⟨(R u127 Z3254 127),Z7032,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,Z4642,Z406,Z406⟩,⟨Z1447,(R Z5502 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6562,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R Z7194 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4862 u36 36) u72 72),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1763 u106 106),(R (R (R Z5714 u36 36) u96 96) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6761 u68 68) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3722,Z7393,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5009 u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2022,Z5830,Z2022,Z2022⟩,⟨(R Z3093 u58 58),Z6892,(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨(R (R Z4012 u36 36) u72 72),Z7688,(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4480 u38 38),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1271 90),Z5181,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2347 u111 111),Z6242,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩,⟨⟨Z455,(R Z4738 u72 72),Z455,Z455⟩,⟨Z1497,(R Z5606 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2595 49),Z6662,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R Z7234 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z657 79),(R Z4896 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1847,(R Z5741 u96 96),Z1847,Z1847⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6810 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3800,Z7464,Z3800,Z3800⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5030,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2131 u106 106),(R Z5954 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6914 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4070,Z7718,Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4154 u38 38),Z7760,(R u65 Z22 65)⟩,⟨(R Z969 u87 87),(R Z5097 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨Z3201,Z6976,Z3201,Z3201⟩⟩,⟨⟨Z244,(R Z4550 u96 96),Z244,Z244⟩,⟨Z1364,(R (R Z5451 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u112 Z2493 112),Z6406,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3397,Z7124,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4801 u72 72) u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R (R Z5654 u38 38) u96 96),Z1553,Z1553⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6722 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3620,(R Z7267 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z704,(R (R Z4957 u38 38) u87 87),Z704,Z704⟩,⟨Z1912,(R (R Z5776 u36 36) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R Z6839 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3876,Z7634,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4330 u36 36) u87 87),Z7840,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5136,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2246 42),Z6126,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3237 63),Z6997,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z300,(R Z4600 u38 38),Z300,Z300⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5472 u36 36) u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z6522,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,Z7168,Z3464,Z3464⟩⟩,⟨⟨Z582,(R (R Z4840 u38 38) u72 72),Z582,Z582⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5684 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6746 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,Z7338,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z732 15),Z4990,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1969,(R Z5806 u38 38),Z1969,Z1969⟩,⟨(R u127 Z3049 127),(R Z6870 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3974 u72 72),Z7662,(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4438,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1247,(R Z5156 u36 36),Z1247,Z1247⟩,⟨Z2301,(R Z6194 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3261 127),(R Z7041 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4682 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1455,(R Z5587 u96 96),Z1455,Z1455⟩,⟨(R u49 Z2544 49),Z6582,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R Z7200 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4867 u36 36) u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1796,(R (R Z5719 u38 38) u96 96),Z1796,Z1796⟩,⟨(R u86 Z2789 86),(R Z6771 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3737,Z7429,Z3737,Z3737⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5013 u36 36),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5855,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3097 u58 58),Z6899,(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨(R Z4026 u72 72),Z7693,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4502 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1317 90),(R Z5191 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2358,Z6258,Z2358,Z2358⟩,⟨Z3322,Z7080,Z3322,Z3322⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4742 u38 38) u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1504,(R Z5611 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2609 49),Z6674,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3579,(R Z7239 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z669,(R Z4906 u87 87),Z669,Z669⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5746 u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u40 Z2871 40),(R Z6816 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3817,Z7486,Z3817,Z3817⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5042,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2137 42),(R Z5970 u68 68),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3152 127),Z6923,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4084 u36 36),Z7724,(R Z4084 u36 36),(R Z4084 u36 36)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,Z7736,(R u1 Z4 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5049,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2145 42),(R Z6006 u68 68),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3164 127),Z6934,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4520 u38 38) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1326 90),(R (R Z5434 u38 38) u87 87),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2382,Z6282,Z2382,Z2382⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z502 90),(R Z4749 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5619 u38 38),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),Z6690,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R Z7245 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z688,(R Z4912 u38 38),Z688,Z688⟩,⟨Z1886,(R (R Z5755 u36 36) u38 38),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R Z6823 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3858,Z7584,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4170,Z7772,(R u65 Z27 65)⟩,⟨Z1023,(R Z5116 u96 96),Z1023,Z1023⟩,⟨Z2218,Z6082,Z2218,Z2218⟩,⟨(R u122 Z3210 122),Z6982,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4560 u36 36),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1388,(R (R Z5456 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6434,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3436,Z7134,Z3436,Z3436⟩⟩,⟨⟨Z562,(R (R Z4808 u72 72) u87 87),Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5661 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2693 84),(R Z6729 u68 68),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3641,(R Z7279 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z715,(R Z4964 u87 87),Z715,Z715⟩,⟨Z1920,(R Z5782 u36 36),Z1920,Z1920⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6846 u68 68),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,⟨Z3882,Z7640,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4346 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u112 Z2275 112),Z6150,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u63 Z3244 63),Z7007,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4616 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1424 90),(R Z5486 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),Z6546,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7178 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z590,(R (R (R Z4850 u38 38) u72 72) u96 96),Z590,Z590⟩,⟨(R (R Z1735 u36 36) u38 38),Z5700,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R (R Z6753 u68 68) u82 82),Z2753,Z2753⟩,⟨Z3707,Z7349,Z3707,Z3707⟩⟩,⟨⟨(R u15 Z741 15),Z5000,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1974 u104 104),(R (R Z5815 u38 38) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6878 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z3992 u72 72) u87 87),Z7675,(R (R Z3992 u72 72) u87 87),(R (R Z3992 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),(R Z5164 u38 38),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R Z6214 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R Z7049 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4706,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z5597,Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z6614,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3542,(R Z7224 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4874 u38 38) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z5726 u96 96),Z1808,Z1808⟩,⟨(R Z2800 u120 120),(R Z6783 u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3763,Z7440,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z763 15),(R Z5020 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5866 u120 120),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u122 Z3109 122),(R Z6906 u82 82),(R u122 Z3109 122),(R u122 Z3109 122)⟩,⟨(R (R Z4040 u72 72) u120 120),Z7700,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4138,Z7742,(R u1 Z9 1)⟩,⟨Z934,Z5056,Z934,Z934⟩,⟨(R u42 Z2154 42),(R Z6022 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3177,Z6959,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z226 65),(R Z4532 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5441 u87 87),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u112 Z2390 112),Z6310,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4757 u72 72) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1533 90),Z5630,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2635 113),(R Z6713 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,(R Z7253 u82 82),Z3602,Z3602⟩⟩,⟨⟨Z692,(R Z4918 u120 120),Z692,Z692⟩,⟨(R Z1896 u38 38),(R (R Z5760 u36 36) u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6827 u68 68),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3863,Z7592,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,Z7792,(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),Z5125,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2236 u111 111),Z6093,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u122 Z3220 122),Z6987,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4580 u36 36) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1393,(R (R Z5462 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6482,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z7146,Z3451,Z3451⟩⟩,⟨⟨Z573,(R (R Z4827 u72 72) u96 96),Z573,Z573⟩,⟨Z1629,(R Z5670 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6737 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7285 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z721,(R Z4981 u36 36),Z721,Z721⟩,⟨Z1956,(R Z5790 u38 38),Z1956,Z1956⟩,⟨Z3018,(R Z6854 u68 68),Z3018,Z3018⟩,⟨Z3886,Z7647,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4366 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R Z5147 u96 96),Z1141,Z1141⟩,⟨(R u112 Z2285 112),Z6162,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3250 127),Z7028,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4630,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5498 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2534 113),Z6558,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7190 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4857 u72 72) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1760 u106 106),(R (R Z5709 u36 36) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2775 u22 22),(R (R Z6758 u68 68) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3716,Z7365,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z745 79),(R Z5004 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨Z3071,Z6889,Z3071,Z3071⟩,⟨(R (R Z4006 u72 72) u96 96),Z7682,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨Z152,(R Z4474 u36 36),Z152,Z152⟩,⟨(R u90 Z1265 90),Z5170,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2343 u111 111),(R Z6226 u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3291 127),Z7057,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4732,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,(R Z5602 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3557,(R Z7230 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z647 79),(R Z4892 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,(R Z5731 u96 96),Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R Z6806 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,Z7451,Z3794,Z3794⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5026 u38 38) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2122,Z5891,Z2122,Z2122⟩,⟨Z3122,(R Z6911 u82 82),Z3122,Z3122⟩,⟨(R Z4048 u72 72),Z7707,(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u96 96),Z7756,(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R (R Z5092 u36 36) u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R Z3198 u58 58),Z6969,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4544 u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1355,(R (R Z5445 u38 38) u87 87),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6330,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,Z7119,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z543 79),(R Z4766 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5650 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6719 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3616,(R Z7261 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z696,(R Z4954 u87 87),Z696,Z696⟩,⟨Z1901,(R Z5766 u36 36),Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R Z6835 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,Z7625,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4324 u87 87),Z7812,(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),(R Z5129 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2241 u111 111),Z6106,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3232 63),Z6992,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4588 u36 36),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1404,(R (R Z5468 u36 36) u87 87),Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6510,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z7164,Z3460,Z3460⟩⟩,⟨⟨Z579,(R Z4836 u72 72),Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5677 u38 38) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6743 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,Z7321,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),Z4986,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1960,(R Z5802 u38 38),Z1960,Z1960⟩,⟨(R u63 Z3031 63),(R Z6860 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z3934 u36 36),Z7655,(R Z3934 u36 36),(R Z3934 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4430 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),(R Z5152 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2292 u106 106),(R Z6182 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3256 127),Z7034,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4646,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,(R (R Z5506 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z6563,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7197 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4863 u36 36) u72 72),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1765,(R (R Z5715 u36 36) u96 96),Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6762 u68 68) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3724,Z7412,Z3724,Z3724⟩⟩,⟨⟨(R u79 Z751 79),(R Z5010 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5831,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3094 u58 58),Z6896,(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨(R (R Z4014 u38 38) u72 72),Z7689,(R (R Z4014 u38 38) u72 72),(R (R Z4014 u38 38) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4482,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1277,Z5182,Z1277,Z1277⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨Z3318,Z7070,Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4739 u72 72),Z459,Z459⟩,⟨Z1499,(R Z5607 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2596 49),Z6663,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,(R Z7235 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z658 79),(R Z4897 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1852,(R Z5742 u96 96),Z1852,Z1852⟩,⟨Z2860,(R Z6813 u68 68),Z2860,Z2860⟩,⟨Z3810,Z7466,Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5031,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),(R Z5958 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6915 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4074,Z7719,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4155 u38 38),Z7761,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5099 u87 87) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2211,Z6062,Z2211,Z2211⟩,⟨(R Z3202 u58 58),Z6977,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z247,(R Z4552 u96 96),Z247,Z247⟩,⟨Z1366,(R Z5452 u87 87),Z1366,Z1366⟩,⟨(R u112 Z2496 112),Z6407,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2682 84),(R Z6725 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3632,(R Z7268 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z706,(R Z4958 u87 87),Z706,Z706⟩,⟨Z1913,(R Z5777 u36 36),Z1913,Z1913⟩,⟨(R u122 Z2992 122),(R Z6842 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3878,Z7635,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4332 u36 36) u87 87),Z7843,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5137,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2252,Z6127,Z2252,Z2252⟩,⟨(R u63 Z3238 63),Z6998,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4602 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5475 u38 38) u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6526,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7170,Z3465,Z3465⟩⟩,⟨⟨Z585,(R Z4844 u72 72),Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5685,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,Z7341,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z733 15),(R Z4991 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1970,(R (R Z5808 u38 38) u120 120),Z1970,Z1970⟩,⟨(R u127 Z3050 127),(R Z6872 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3978 u72 72),Z7663,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4440,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,(R Z5157 u38 38),Z1248,Z1248⟩,⟨Z2316,(R Z6198 u82 82),Z2316,Z2316⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7042 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4690,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1456,(R Z5588 u36 36),Z1456,Z1456⟩,⟨(R u49 Z2545 49),Z6590,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z7215 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4868 u38 38) u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,(R (R Z5720 u38 38) u96 96),Z1797,Z1797⟩,⟨Z2796,(R Z6774 u68 68),Z2796,Z2796⟩,⟨Z3738,Z7430,Z3738,Z3738⟩⟩,⟨⟨Z758,(R Z5015 u36 36),Z758,Z758⟩,⟨(R Z2029 u111 111),Z5856,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u122 Z3099 122),(R Z6901 u82 82),(R u122 Z3099 122),(R u122 Z3099 122)⟩,⟨(R Z4028 u72 72),Z7694,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4506,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5192,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u42 Z2367 42),Z6262,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3324,Z7096,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z488 90),(R Z4743 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1510,(R Z5612 u36 36),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6678,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3581,(R Z7240 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R Z1868 u68 68),(R (R Z5750 u96 96) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u40 Z2873 40),(R Z6818 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3823,Z7567,Z3823,Z3823⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2138 42),(R Z5986 u68 68),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3153 127),Z6927,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4086 u38 38),Z7725,(R Z4086 u38 38),(R Z4086 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,Z7737,(R u1 Z5 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5050,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2147 42),(R Z6010 u68 68),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3165 127),Z6935,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4522 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5437 u87 87),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨Z3351,Z7110,Z3351,Z3351⟩⟩,⟨⟨(R Z507 u106 106),(R Z4750 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5623 u38 38),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6695,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7246 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z689,Z4913,Z689,Z689⟩,⟨(R Z1892 u38 38),(R (R Z5756 u36 36) u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6824 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3859,Z7585,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4178 u120 120),Z7774,(R u65 Z28 65)⟩,⟨Z1037,(R Z5117 u36 36),Z1037,Z1037⟩,⟨Z2219,Z6086,Z2219,Z2219⟩,⟨(R u122 Z3214 122),Z6983,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4568 u36 36),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1389,(R (R Z5458 u87 87) u96 96),Z1389,Z1389⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6438,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3437,Z7135,Z3437,Z3437⟩⟩,⟨⟨Z565,(R (R (R Z4810 u72 72) u87 87) u120 120),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5663 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u120 120),(R (R Z6731 u68 68) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3642,(R Z7281 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z718,(R Z4965 u87 87),Z718,Z718⟩,⟨Z1922,(R (R Z5786 u36 36) u120 120),Z1922,Z1922⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6848 u68 68),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩,⟨Z3883,Z7641,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4350 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5143 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2276,Z6154,Z2276,Z2276⟩,⟨(R u63 Z3247 63),Z7013,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4618 u38 38),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1428 84),(R Z5494 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2531 113),Z6550,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7183 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z595,(R (R Z4853 u72 72) u96 96),Z595,Z595⟩,⟨Z1750,(R Z5706 u120 120),Z1750,Z1750⟩,⟨Z2755,(R (R Z6754 u68 68) u82 82),Z2755,Z2755⟩,⟨Z3708,Z7350,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z742 79),Z5001,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1976 u104 104),(R Z5816 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6879 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3998 u72 72),Z7676,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1261,Z5166,Z1261,Z1261⟩,⟨Z2328,(R Z6218 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R Z7050 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4722 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5598 u36 36) u96 96),Z1471,Z1471⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6618,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3543,(R Z7227 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z643,(R (R Z4875 u38 38) u72 72),Z643,Z643⟩,⟨Z1812,(R Z5727 u96 96),Z1812,Z1812⟩,⟨Z2806,(R Z6788 u68 68),Z2806,Z2806⟩,⟨Z3765,Z7441,Z3765,Z3765⟩⟩,⟨⟨(R u15 Z764 15),(R Z5021 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u122 Z3111 122),(R Z6907 u82 82),(R u122 Z3111 122),(R u122 Z3111 122)⟩,⟨(R Z4042 u72 72),Z7701,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4142,Z7743,(R u1 Z11 1)⟩,⟨(R Z940 u20 20),(R Z5089 u87 87),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6030,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3186,Z6960,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z227 65),(R Z4534 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z5442 u87 87),Z1341,Z1341⟩,⟨Z2394,Z6314,Z2394,Z2394⟩,⟨Z3359,Z7115,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4758 u36 36) u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1534 86),Z5638,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7254 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z693,Z4919,Z693,Z693⟩,⟨Z1897,(R Z5762 u36 36),Z1897,Z1897⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6829 u68 68),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3864,Z7594,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4318 u87 87),Z7794,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z5126,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2237 u111 111),Z6094,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u122 Z3221 122),Z6988,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4582 u36 36),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1394,(R (R Z5463 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6487,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7149,Z3452,Z3452⟩⟩,⟨⟨Z575,(R (R Z4828 u36 36) u72 72),Z575,Z575⟩,⟨(R Z1630 u24 24),(R Z5671 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6738 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7287 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z722,(R Z4982 u38 38),Z722,Z722⟩,⟨Z1957,(R Z5791 u38 38),Z1957,Z1957⟩,⟨(R u63 Z3024 63),(R Z6857 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3895 u72 72),Z7648,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4422,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1142,(R (R Z5148 u36 36) u38 38),Z1142,Z1142⟩,⟨(R u112 Z2286 112),Z6163,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3252 127),Z7029,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4632,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5500 u87 87) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z7191 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4858 u72 72) u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1761,(R (R Z5711 u36 36) u96 96),Z1761,Z1761⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6759 u68 68) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3718,Z7368,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z747 79),(R Z5006 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨Z3091,Z6890,Z3091,Z3091⟩,⟨(R (R Z4008 u72 72) u96 96),Z7683,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4476 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),Z5178,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2344 u111 111),(R Z6227 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7058,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4733 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1495,(R Z5603 u96 96),Z1495,Z1495⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6654,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3559,(R Z7232 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z648 79),(R Z4893 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R Z5738 u96 96),Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z6807 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3795,Z7457,Z3795,Z3795⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5027 u38 38),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2125,Z5915,Z2125,Z2125⟩,⟨Z3124,(R Z6912 u82 82),Z3124,Z3124⟩,⟨Z4050,Z7708,Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u36 36),Z7757,(R u65 Z20 65)⟩,⟨(R u84 Z953 84),(R Z5094 u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2191,Z6050,Z2191,Z2191⟩,⟨(R Z3199 u58 58),Z6971,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4546 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,(R Z5448 u87 87),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6338,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,Z7120,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z544 79),(R Z4767 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1545 90),Z5652,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6720 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3618,(R Z7263 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z697,(R (R Z4955 u87 87) u96 96),Z697,Z697⟩,⟨Z1906,(R Z5767 u36 36),Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R Z6836 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,Z7627,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4326 u87 87) u96 96),Z7815,(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),Z5130,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨(R u63 Z3233 63),Z6993,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4590 u38 38),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1413,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2521 49),Z6514,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3462,Z7165,Z3462,Z3462⟩⟩,⟨⟨Z580,(R (R Z4838 u72 72) u96 96),Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5678 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6744 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,Z7332,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z730 15),(R Z4988 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1967,(R (R Z5804 u38 38) u120 120),Z1967,Z1967⟩,⟨(R u63 Z3037 63),(R Z6861 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z3963 u120 120),Z7656,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4432 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R (R Z5154 u36 36) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R Z6186 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7037 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4674,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1453,(R (R Z5507 u87 87) u120 120),Z1453,Z1453⟩,⟨Z2541,Z6570,Z2541,Z2541⟩,⟨Z3521,(R Z7198 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R Z617 u68 68),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1788 u36 36),(R (R Z5716 u36 36) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2787,(R Z6767 u68 68),Z2787,Z2787⟩,⟨Z3733,Z7423,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z752 79),(R Z5011 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5837,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3095 u58 58),Z6897,(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R (R Z4016 u38 38) u72 72),Z7691,(R (R Z4016 u38 38) u72 72),(R (R Z4016 u38 38) u72 72)⟩⟩⟩,⟨⟨⟨Z194,Z4490,Z194,Z194⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨(R u42 Z2354 42),Z6250,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩,⟨⟨Z460,(R (R Z4740 u72 72) u96 96),Z460,Z460⟩,⟨Z1500,(R (R Z5608 u36 36) u38 38),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6666,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3577,(R Z7236 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4901 u72 72) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1858,(R (R Z5744 u96 96) u120 120),Z1858,Z1858⟩,⟨(R u40 Z2862 40),(R Z6814 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3811,Z7481,Z3811,Z3811⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5034,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z5962 u68 68) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),Z6921,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4078 u96 96),Z7720,(R Z4078 u96 96),(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4156 u38 38),Z7763,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5100 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R Z3203 u58 58),Z6978,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z249,(R (R Z4554 u36 36) u38 38),Z249,Z249⟩,⟨Z1381,(R Z5453 u87 87),Z1381,Z1381⟩,⟨(R u112 Z2499 112),Z6410,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3418,Z7126,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5657 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2683 84),(R Z6726 u68 68),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3633,(R Z7269 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z708,(R Z4960 u87 87),Z708,Z708⟩,⟨Z1917,(R Z5778 u36 36),Z1917,Z1917⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6843 u68 68),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,⟨Z3879,Z7637,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4334 u38 38) u87 87),Z7846,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5138 u36 36) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2258 42),Z6130,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3239 63),Z6999,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4604 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5478 u38 38) u87 87) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7175 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z586,(R Z4847 u72 72),Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,Z7343,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z734 15),(R Z4992 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1971 u104 104),(R Z5809 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6874 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3979 u72 72),Z7664,(R Z3979 u72 72),(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1256 u26 26),(R Z5159 u38 38),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,(R Z6202 u82 82),Z2317,Z2317⟩,⟨Z3264,(R Z7043 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),(R Z4698 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1457,(R Z5589 u38 38),Z1457,Z1457⟩,⟨(R u49 Z2547 49),Z6594,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,(R Z7216 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4870 u38 38) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1798,Z1798⟩,⟨(R u86 Z2797 86),(R Z6777 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3739,Z7432,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z759 15),(R Z5016 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2040 40),(R Z5860 u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u122 Z3100 122),(R Z6902 u82 82),(R u122 Z3100 122),(R u122 Z3100 122)⟩,⟨(R Z4030 u72 72),Z7695,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1320 90),(R Z5431 u87 87),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2376 112),Z6270,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩,⟨⟨(R u90 Z491 90),(R Z4745 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1516,(R (R Z5614 u36 36) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6679,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3582,(R Z7242 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z677,Z4909,Z677,Z677⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5751 u96 96) u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u40 Z2876 40),(R Z6819 u68 68),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3830,Z7568,Z3830,Z3830⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5045,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2140 42),(R Z5990 u68 68),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3154 127),Z6928,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4088 u38 38),Z7727,(R Z4088 u38 38),(R Z4088 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,Z7738,(R u1 Z7 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5054 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2149 42),(R Z6014 u68 68),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3166 127),Z6936,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4524 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5438 u87 87),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u112 Z2388 112),Z6298,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z4753 u72 72) u87 87),Z512,Z512⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5624 u38 38),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2633 113),Z6702,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7251 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z690,Z4915,Z690,Z690⟩,⟨(R Z1893 u38 38),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6825 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,Z7586,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4182,Z7785,(R u65 Z29 65)⟩,⟨Z1038,(R Z5118 u38 38),Z1038,Z1038⟩,⟨Z2223,Z6089,Z2223,Z2223⟩,⟨(R u122 Z3215 122),Z6984,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4570 u36 36),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1390,(R (R Z5459 u87 87) u96 96),Z1390,Z1390⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6454,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3439,Z7139,Z3439,Z3439⟩⟩,⟨⟨Z567,(R (R Z4811 u72 72) u87 87),Z567,Z567⟩,⟨(R Z1627 u24 24),(R Z5667 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z6733 u68 68),Z2700,Z2700⟩,⟨Z3644,(R Z7283 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z719,Z4979,Z719,Z719⟩,⟨Z1923,(R (R Z5787 u36 36) u120 120),Z1923,Z1923⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6851 u68 68),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩,⟨Z3884,Z7643,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4358 u87 87) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5145 u96 96) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2277,Z6158,Z2277,Z2277⟩,⟨(R u127 Z3248 127),Z7024,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z354,Z4626,Z354,Z354⟩,⟨(R u84 Z1429 84),(R (R Z5496 u87 87) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2532 113),Z6551,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7185 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z604,(R (R Z4854 u72 72) u96 96),Z604,Z604⟩,⟨Z1751,Z5707,Z1751,Z1751⟩,⟨Z2764,(R (R Z6755 u68 68) u82 82),Z2764,Z2764⟩,⟨Z3710,Z7351,Z3710,Z3710⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5002 u36 36) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z6881 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4000 u72 72),Z7679,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4470 u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u90 Z1262 90),Z5167,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R Z6222 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R Z7051 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4724 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R Z5599 u38 38) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7228 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z645 79),(R Z4889 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,(R (R Z5729 u96 96) u120 120),Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R Z6790 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3767,Z7448,Z3767,Z3767⟩⟩,⟨⟨(R u15 Z766 15),(R Z5023 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2084 42),(R Z5872 u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 Z3113 122),(R Z6908 u82 82),(R u122 Z3113 122),(R u122 Z3113 122)⟩,⟨(R Z4044 u72 72),Z7702,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u96 96),Z7745,(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R Z5090 u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6034 u82 82),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z3192,Z6961,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z232 65),(R Z4536 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5443 u87 87) u96 96),Z1343,Z1343⟩,⟨(R Z2399 u106 106),Z6318,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3372,Z7116,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4759 u38 38) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),(R Z5640 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,(R Z6715 u68 68),Z2645,Z2645⟩,⟨Z3614,(R Z7255 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z694,Z4920,Z694,Z694⟩,⟨Z1899,(R Z5763 u36 36),Z1899,Z1899⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6833 u68 68),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3866,Z7595,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4320 u87 87),Z7809,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z5127 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2238 u111 111),Z6095,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u122 Z3222 122),Z6989,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4584 u36 36),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1400,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z6494,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7150,Z3456,Z3456⟩⟩,⟨⟨Z576,(R Z4832 u72 72),Z576,Z576⟩,⟨(R Z1631 u24 24),(R Z5674 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6740 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7288 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z723,Z4983,Z723,Z723⟩,⟨Z1958,(R Z5794 u38 38),Z1958,Z1958⟩,⟨(R u63 Z3025 63),(R Z6858 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3903,Z7649,Z3903,Z3903⟩⟩⟩,⟨⟨⟨Z88,(R Z4426 u96 96),Z88,Z88⟩,⟨(R Z1150 u24 24),(R Z5149 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u112 Z2287 112),(R Z6170 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u127 Z3253 127),Z7031,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4638 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u84 Z1440 84),(R Z5501 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2537 113),Z6561,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7192 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z614,(R (R (R Z4859 u36 36) u38 38) u72 72),Z614,Z614⟩,⟨(R Z1762 u106 106),(R (R Z5712 u36 36) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6760 u68 68) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z748 79),(R Z5007 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2019,(R Z5829 u120 120),Z2019,Z2019⟩,⟨(R Z3092 u58 58),Z6891,(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨(R (R Z4010 u36 36) u72 72),Z7685,(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4478 u38 38),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),(R Z5180 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2345 u111 111),Z6234,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7064,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4736 u72 72) u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1496,(R (R Z5605 u96 96) u120 120),Z1496,Z1496⟩,⟨Z2594,Z6658,Z2594,Z2594⟩,⟨Z3561,(R Z7233 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4895 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1846,(R (R Z5740 u96 96) u120 120),Z1846,Z1846⟩,⟨(R u127 Z2849 127),(R Z6808 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,Z7459,Z3799,Z3799⟩⟩,⟨⟨Z811,(R Z5028 u38 38),Z811,Z811⟩,⟨(R Z2130 u106 106),Z5935,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6913 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4062 u87 87),Z7709,(R Z4062 u87 87),(R Z4062 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4153 u38 38),Z7759,(R u65 Z21 65)⟩,⟨Z963,(R Z5096 u87 87),Z963,Z963⟩,⟨Z2209,Z6054,Z2209,Z2209⟩,⟨(R Z3200 u58 58),Z6972,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4548 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1361,(R Z5449 u87 87),Z1361,Z1361⟩,⟨(R u112 Z2492 112),Z6403,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3380,Z7123,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4800 u72 72) u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1546 86),(R (R Z5653 u36 36) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6721 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3619,(R Z7266 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z702,(R (R Z4956 u36 36) u87 87),Z702,Z702⟩,⟨Z1911,(R Z5774 u36 36),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z6837 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,Z7633,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4328 u87 87) u96 96),Z7835,(R u1 Z38 1)⟩,⟨(R Z1075 u87 87),(R Z5135 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2245 42),Z6122,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3235 63),Z6995,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4592 u38 38),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5471 u36 36) u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7167,Z3463,Z3463⟩⟩,⟨⟨Z581,(R (R Z4839 u36 36) u72 72),Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5679 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6745 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,Z7333,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z731 15),Z4989,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1968,(R Z5805 u38 38),Z1968,Z1968⟩,⟨(R u127 Z3045 127),(R Z6869 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3971,Z7658,Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4434 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5155 u36 36),Z1235,Z1235⟩,⟨Z2300,(R Z6190 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R Z7040 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1454,(R Z5508 u87 87),Z1454,Z1454⟩,⟨(R u49 Z2542 49),Z6578,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3522,(R Z7199 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z618,(R (R Z4866 u36 36) u72 72),Z618,Z618⟩,⟨(R Z1789 u36 36),(R (R Z5717 u38 38) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),(R Z6769 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3735,Z7424,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5012 u36 36) u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5854 u120 120),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3096,Z6898,Z3096,Z3096⟩,⟨(R Z4018 u72 72),Z7692,(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4494,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,(R Z5190 u120 120),Z1287,Z1287⟩,⟨(R u42 Z2355 42),Z6254,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3321,Z7077,Z3321,Z3321⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4741 u36 36) u72 72),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1503,(R Z5609 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7238 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z660 79),(R Z4903 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5745 u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2870,(R Z6815 u68 68),Z2870,Z2870⟩,⟨Z3813,Z7483,Z3813,Z3813⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5035,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z5966 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4080 u96 96),Z7723,(R Z4080 u96 96),(R Z4080 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,Z7766,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5101 u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨(R u122 Z3208 122),Z6979,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z258,(R (R Z4556 u36 36) u38 38),Z258,Z258⟩,⟨Z1382,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1382,Z1382⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6418,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3432,Z7132,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5658 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2688 84),(R Z6727 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3635,(R Z7270 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z710,(R Z4961 u87 87),Z710,Z710⟩,⟨Z1918,(R (R Z5780 u36 36) u120 120),Z1918,Z1918⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6844 u68 68),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,⟨Z3880,Z7638,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4336 u38 38) u87 87),Z7849,(R u1 Z42 1)⟩,⟨(R u86 Z1110 86),(R (R Z5139 u38 38) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u112 Z2273 112),Z6138,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3241 63),Z7005,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4610 u38 38) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5479 u38 38) u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7176 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z587,(R Z4848 u72 72),Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3694,Z7347,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z735 15),(R Z4993 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1972 u104 104),(R Z5810 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6875 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3980 u72 72),Z7665,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1257 u26 26),(R (R Z5162 u38 38) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2318,(R Z6203 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R Z7047 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4702,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R Z5595 u120 120),Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z6606,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3539,(R Z7217 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4871 u38 38) u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,(R (R Z5723 u38 38) u96 96),Z1799,Z1799⟩,⟨(R u86 Z2798 86),(R Z6781 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3741,Z7434,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u36 36) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5861 u120 120),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3107,(R Z6904 u82 82),Z3107,Z3107⟩,⟨(R Z4032 u72 72),Z7697,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4514 u36 36) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5432 u87 87) u96 96),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u112 Z2377 112),Z6274,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z497 90),(R Z4746 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5615 u36 36),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),Z6682,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3585,(R Z7243 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z682,(R Z4910 u96 96),Z682,Z682⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5752 u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6820 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3832,Z7578,Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5046,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2141 42),(R Z5994 u68 68),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3162 127),Z6929,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4090,Z7728,Z4090,Z4090⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30559 ok30559)
