import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s32525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 990899676335603748) (lf 57349)) (node (lf 15100813469) (lf 7822203192758487072784) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 1135039055815114824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 6789032397843495747592) (lf 1974501) (lf 1974501))) (node (node (lf 79791760605869320014209028) (lf 107212048367632) (lf 990899676335603760) (lf 79791760605869320014209028)) (node (lf 10994736874783047434250) (lf 1135002771930857496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045637) (lf 747674510333100044) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 7231970428395444469768) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 927837191689322542) (lf 8560235109484052758588) (lf 10805715085)) (node (lf 11363464596172407341076) (lf 954848890963263516) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6241869909) (lf 105015977410596) (lf 6241869909) (lf 6241869909)) (node (lf 2056439) (lf 8117396131735627300876) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 9298239969427482083368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 860290895269298232) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 7305757411287486660628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1098969576328527910) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 954842291477479440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 8855446078252865290324) (lf 6241738765) (lf 6241738765)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 123158389325848) (lf 7231952437086679138354) (lf 13624254603)) (node (lf 11142328842871013425166) (lf 1008922871206674456) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443416773) (lf 1044957718492545036) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 9002920909869565952008) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 927848737836482614) (lf 8117513257211776352326) (lf 14161240211)) (node (lf 135802102669463) (lf 8855220874082240544808) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890977949) (lf 860285396503117862) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 8560199054298754662412) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 1080983770423492698) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 7822347324439237607470) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 990895278490615868) (lf 1876165) (lf 1876165)) (node (lf 3440955) (lf 8117477200926966628372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 6936777505910978658346) (lf 4630814725)) (node (lf 31338833174565) (lf 8855446040869469945872) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079569) (lf 1135039055815180400) (lf 16175079569) (lf 16175079569)) (node (lf 1974505) (lf 1044909887320260616) (lf 1974505) (lf 1974505))) (node (node (lf 10537279629) (lf 927848736091652124) (lf 9003001997752602951730) (lf 10537279629)) (node (lf 7583703057) (lf 7822176177757792567324) (lf 7583703057) (lf 7583703057)) (node (lf 15101255893) (lf 1004400583371014164) (lf 15101255893) (lf 15101255893)) (node (lf 2072701) (lf 747674506507878412) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 954855485617012776) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 882798991828877354) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 1098959680723779604) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 783705503086870544) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1080963973643829302) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 846770192460890148) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 1098976173398310960) (lf 11208302727)) (node (lf 57728186064937) (lf 837761893560287256) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092925651) (lf 882780300131205128) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 837761900606865448) (lf 8117477220718175928376) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 837755297430192156) (lf 4094058533) (lf 4094058533)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 828739301008605196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598984) (lf 131948912115747) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 8855392010868080934952) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 120952655151152) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 9297861653864642740240) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 9298167921729048674362) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960491) (lf 990907373118521426) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 990889780730806308) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1044943972181000228) (lf 155655)) (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 6107553867) (lf 9298113889528636407886) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 107212852920344) (lf 1044943972181000240) (lf 79174032212100)) (node (lf 15772016811) (lf 102259413696536) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879364) (lf 860285394758287372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 8560136001704948105224) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 8117459212916736180292) (lf 3422724115)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 108864469516324) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 7453331359479384997900) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 1080980471888609364) (lf 51131384569869) (lf 51131384569869)) (node (lf 499771) (lf 8264961095818015064110) (lf 499771) (lf 499771)) (node (lf 1597603) (lf 891813887665029176) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 8560136008302017871892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3375481) (lf 6936804525309719674918) (lf 1597587)) (node (lf 127005338443943) (lf 1080943082922901520) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339945998) (lf 9298239993616737894484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 13087211544) (lf 7453331380370105925682) (lf 13624369291)) (node (lf 131403384938639) (lf 1080981565829988376) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 81370236092436) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 8560280116893024223240) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 1008906383028650038) (lf 8117513259410799607882) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 8264961092519480180776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218709) (lf 882796792805621798) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 8560280119092047478796) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 1080987068958376032) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 954858786567913518) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 9002956945263654748180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8117396148228301717546) (lf 10000375941)) (node (lf 26940786663433) (lf 9298239956233342550032) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429406352) (lf 630578720997998600) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679219) (lf 6936723444023752441864) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 8117414170323392626744) (lf 3154255887)) (node (lf 102816619585683) (lf 8855193845887406506012) (lf 102816619585683) (lf 102816619585683)) (node (lf 1753300) (lf 882810540257738772) (lf 1753300) (lf 1753300)) (node (lf 114852675792889672658288700) (lf 846753699786424332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 107214866939962) (lf 5838675991) (lf 5838675991)) (node (lf 991289) (lf 1080956277062434856) (lf 991289) (lf 991289)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 9002758786880050085908) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 1008885487810838544) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 8265123229802647207990) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 1044943972181205062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 107756703318052) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 909828284765110320) (lf 11208417415)) (node (lf 101716168335497) (lf 963862685005709336) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953375891) (lf 945830694914506760) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131109) (lf 1098953083654111240) (lf 8121131109) (lf 8121131109))) (node (node (lf 26939175837705) (lf 1008898686447255592) (lf 8560280143281303289912) (lf 26939175837705)) (node (lf 7852154917) (lf 9297996768450533867548) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855771) (lf 1044957719029415956) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 945832893065068556) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 10939727944) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446281242) (lf 8265105207707556298792) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942187) (lf 134148203995184) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 7305712375291212873748) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 756683907067609104) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1080980466318344264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056427) (lf 1044956072647655516) (lf 2056427) (lf 2056427)) (node (lf 3424597) (lf 882806686598234148) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1044946171204288548) (lf 1138821)) (node (lf 1400995) (lf 8264961079325340647440) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 8265123242996786741326) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 666607514057605128) (lf 7449960495) (lf 7449960495))) (node (node (lf 92368641532036) (lf 107214597963800) (lf 1044946171204288560) (lf 92368641532036)) (node (lf 1548459) (lf 116553870278680) (lf 1548459) (lf 1548459)) (node (lf 16443416787) (lf 882810539720867852) (lf 16443416787) (lf 16443416787)) (node (lf 1112522164304265398) (lf 8117450172732132589576) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570453523) (lf 1080959579020197934) (lf 8117513256112264724548) (lf 5570453523)) (node (lf 11437512781245968695334) (lf 9298239962830412316700) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389402717) (lf 115455096930340) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663780156267462668) (lf 1008923975214694486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 8855274920576303972398) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 990893079467360312) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 7748515297854340235284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 8560136018197622521894) (lf 1409359877)) (node (lf 127005875364007) (lf 8265069165716397735952) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 9298167937122211463254) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323209264) (lf 801715503818375176) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1140957195) (lf 878294296783290396) (lf 7453367409167124955186) (lf 1140957195)) (node (lf 1071961176664227982) (lf 123153356161048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 1004393986301149204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 6272559594774731063308) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 1135007172595253302) (lf 8560280157574954451026) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 7600896320263237877800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 990883183862710310) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 801722100888141844) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 1135030264486920288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441222253529727024) (lf 8265123225404600696878) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 15638257863) (lf 1004413780731969604) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 91262686642212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 89619861536784) (lf 8560172049193664806954) (lf 1105927)) (node (lf 57727112241161) (lf 85766739034136) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 105012487553032) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 7305676339897124077576) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 1080971123422527516) (lf 7453367412465659838520) (lf 9731956871)) (node (lf 1089973376620322978) (lf 783712101901647900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 891794096455729172) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 945832893064970252) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 116559171977288) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 7896134297435675148328) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 103360468844592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 828743699055116308) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 6198808649475800924176) (lf 1319055) (lf 1319055)) (node (lf 4899512325) (lf 1008908577555415098) (lf 4899512325) (lf 4899512325)) (node (lf 132506789404841) (lf 990902981514461258) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 120952453464100) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 963859940119330832) (lf 882808885621522480) (lf 1122313)) (node (lf 101166412513416) (lf 92367030124568) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 1098983321566609416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 6936804508817045258248) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244966473436872716) (lf 107213658980392) (lf 7453367414664683094076) (lf 10035244966473436872716)) (node (lf 7852236857) (lf 1080949679992668188) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 122606686879780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 6789203536828359393292) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 954876383787122766) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 8265123222106065813544) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 882803389875388466) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 8043537100045640073232) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 1080981565829988424) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 1098999263142862940) (lf 16040943787) (lf 16040943787)) (node (lf 3539287) (lf 1098979471933243428) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1099005860212703268) (lf 1138823)) (node (lf 30239724216359) (lf 8264979093723850162192) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 1080977168320561230) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 116561319460888) (lf 1044956066809086000) (lf 5033517067)) (node (lf 1433647) (lf 138546787188760) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 945832893937762316) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 8117459179931387346952) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 9003002007648207601732) (lf 14161191059)) (node (lf 101717107957911) (lf 7600842277067709333544) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 127550328922148) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 9002893890470824935436) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 1008901980485648430) (lf 8389107741) (lf 8389107741)) (node (lf 1908965) (lf 882810542942093372) (lf 1908965) (lf 1908965)) (node (lf 3506487) (lf 8117459186528457113620) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 9003056034351061729318) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 8265105194513416765456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1080983765390327898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200673840) (lf 891787497707962376) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 9887580933094851559428) (lf 878301993364799516) (lf 7453376416366379712562) (lf 9887580933094851559428)) (node (lf 7583703087) (lf 6420223628153316507676) (lf 7583703087) (lf 7583703087)) (node (lf 16577650887) (lf 81370236190740) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 7453151215494289850380) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 954870335869190202) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655833) (lf 8855274917277769089064) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232471708) (lf 1098969576328912934) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3285391) (lf 891794094777729044) (lf 3285391) (lf 3285391))) (node (node (lf 8117414155484147122316) (lf 1135039060579942512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 1080959576134516782) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1004423676336767044) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 909818389160312868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 756694357259911184) (lf 828760191729549360) (lf 2617434119)) (node (lf 31338833158153) (lf 85769960259608) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 74773166424072) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 801715503818473480) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 9002893914660080746552) (lf 13892706443)) (node (lf 4094107699) (lf 783712105122873372) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050845) (lf 8560036924712169029644) (lf 17249050845) (lf 17249050845))) (node (node (lf 31338296188937) (lf 117660831105096) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416630952) (lf 927833890268758056) (lf 12416630952) (lf 12416630952)) (node (lf 2105569) (lf 111063492804656) (lf 2105569) (lf 2105569)) (node (lf 3473689) (lf 909808493555744788) (lf 3473689) (lf 3473689))) (node (node (lf 1269903) (lf 7822122127965194256400) (lf 1269903) (lf 1269903)) (node (lf 125357547602052) (lf 7896134307331279798330) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108541542568) (lf 1044946171204460618) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539279) (lf 846774590507466788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40134926082057) (lf 1008895936393117712) (lf 1098981670956531760) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 963865983540641816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 666609717040283660) (lf 51132995624981) (lf 51132995624981)) (node (lf 134706416615636) (lf 7748461248061741924360) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731956877) (lf 837765199141748782) (lf 8560181066288524214332) (lf 9731956877)) (node (lf 4093943829) (lf 7896134290838605381660) (lf 4093943829) (lf 4093943829)) (node (lf 53332555817045) (lf 6375735332) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 6936804511016068513804) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 8855446054063609479208) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 990896933328093234) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8117396136133673811988) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 9297915697060171284496) (lf 270353) (lf 270353)) (node (lf 1035941177349128326) (lf 1080987063388209224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517099) (lf 5460866824533992112136) (lf 16980517099) (lf 16980517099)) (node (lf 3490139) (lf 1044938474622779428) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 1044942872669356068) (lf 155653)) (node (lf 15100813457) (lf 7895990169053459496976) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 138546787582024) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072817) (lf 6936606350433440595976) (lf 2072817) (lf 2072817))) (node (node (lf 92918464454791) (lf 1134996725959720976) (lf 1044942872669356080) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 100060390408216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995510293) (lf 1004393985764278284) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 7305757404690416893960) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 954858789453594670) (lf 8560280145480326545468) (lf 10805715081)) (node (lf 11363716797751540088852) (lf 9298113862040845713436) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 68725718605909) (lf 103360468844580) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 8560117989505461846028) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 1134999473396580392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 882810542673657912) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3506545) (lf 6789203551122010554406) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 963849490866438160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 1008922872817385556) (lf 6241689613) (lf 6241689613)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 131952334995480) (lf 7305739413381651562546) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 1080980466318344216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14295802005) (lf 1098983321835044876) (lf 14295802005) (lf 14295802005)) (node (lf 8389615731) (lf 8117513223126915891208) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 954870335600754742) (lf 8560280150977884684358) (lf 14161436819)) (node (lf 100617327796375) (lf 783718702192640040) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 1004400584578973734) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056881) (lf 9002920912068589207564) (lf 1056881) (lf 1056881))) (node (node (lf 121506840682645) (lf 119859854639194) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091037) (lf 7896161322331974303790) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 1044940129527726140) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 8560199058696801173524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9002812842170206535722) (lf 9463472261)) (node (lf 22542605918217) (lf 1008885489422041104) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107962574) (lf 105013293342740) (lf 16107962574) (lf 16107962574)) (node (lf 2105585) (lf 1098953083654012936) (lf 2105585) (lf 2105585))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 9003056040948131495986) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 7895963154052764991516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15034138836) (lf 860288693830090772) (lf 15034138836) (lf 15034138836)) (node (lf 68727329235005) (lf 76969035464716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910035) (lf 1080966176089964602) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 963862685005971496) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 945849386612178986) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 6789149498030877360148) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 819734300642705424) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 100063611781174) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1098986069003329604) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 97859890708516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 846777889042399280) (lf 13355786375)) (node (lf 57727649128457) (lf 92363808899096) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211795902611) (lf 891817738707189768) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867123) (lf 909801896485978120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 878304193193394216) (lf 9002920936257845018680) (lf 1187857)) (node (lf 4094058517) (lf 7822257242551085383708) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139035) (lf 1004423673115541524) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980353213) (lf 846753699786522636) (lf 16980353213) (lf 16980353213))) (node (node (lf 10330428900450345582600) (lf 131952334995528) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 954855488033030184) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 127556167467056) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 6789203541226405904404) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 6420223621556246741008) (lf 1564815) (lf 1564815)) (node (lf 56630687883271) (lf 954876376337989704) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266859) (lf 1044950569250971730) (lf 8255266859) (lf 8255266859)) (node (lf 3293523) (lf 1044932977064558628) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 1098987168514752548) (lf 155659)) (node (lf 352291) (lf 783705508053106704) (lf 352291) (lf 352291)) (node (lf 6107521035) (lf 8043744299713359953998) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 8117197971152999383048) (lf 7584211023) (lf 7584211023))) (node (node (lf 756683911430455428) (lf 92369915805720) (lf 1098987168514752560) (lf 756683911430455428)) (node (lf 12550758539) (lf 1008908577555300376) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509764628) (lf 860288693293219852) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 9002857859474782650376) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 981880387217866798) (lf 9002902928456405270596) (lf 5570207763)) (node (lf 65424633258007) (lf 8855446047466539712540) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 108858027065380) (lf 6510321749) (lf 6510321749)) (node (lf 1958111) (lf 8117414146134136815628) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 116561319755860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8855256906177794457646) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 909832140437930040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 9002857866071852417044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 79172890853392) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339913230) (lf 1135023662652391508) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856913457) (lf 9002677715489687502856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 138549404860440) (lf 8117414167024857743410) (lf 13624500363)) (node (lf 855780147877691534) (lf 1008926169741606936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 122605478903828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 9003001974662858768392) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1008913531129298998) (lf 9002956974950468698186) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8855256902879259574312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890928797) (lf 1004410480183771174) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952545) (lf 9003001976861882023948) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 123156242038880) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 9298113871936450363438) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 8560280123490093989908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 9002839863767970807850) (lf 13221601413)) (node (lf 57727649128487) (lf 1134986279257047056) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429406352) (lf 860268901815189512) (lf 131956429406352) (lf 131956429406352)) (node (lf 7718199347) (lf 8560036922513145774088) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 8560136028093227171896) (lf 5301739535)) (node (lf 133603213631667) (lf 756690507358601244) (lf 133603213631667) (lf 133603213631667)) (node (lf 1835222) (lf 882786897200971796) (lf 1835222) (lf 1835222)) (node (lf 14020102025499227422780) (lf 882782497342259212) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 92367030386728) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 97862910623792) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 6936741465019331723284) (lf 3375377) (lf 3375377))) (node (node (lf 10551960966120767406094) (lf 1080943082922508304) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 1098987173548294214) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195211) (lf 108856349163556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 990893079265738800) (lf 13355901063)) (node (lf 128105521160359) (lf 981877083783626776) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092909203) (lf 990866691188293640) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131093) (lf 6789203534629336137736) (lf 8121131093) (lf 8121131093))) (node (node (lf 26940249612301) (lf 1008913530189774888) (lf 9003002001051137835064) (lf 26940249612301)) (node (lf 7852154901) (lf 954848888547246108) (lf 7852154901) (lf 7852154901)) (node (lf 138003407790235) (lf 1098983322371915796) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 990868890009862156) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 13087211592) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446215706) (lf 8855401018067335692328) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8560090972305744085012) (lf 3440927) (lf 3440927))) (node (node (lf 2214830105) (lf 7600815242275805528080) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 116556286296136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925323) (lf 1044956066809110620) (lf 1925323) (lf 1925323)) (node (lf 3359063) (lf 891813885987192868) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1098989367538040868) (lf 1204357)) (node (lf 1466531) (lf 8855256889685120040976) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 8855419053356566134862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 6124985639985762959368) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 10939334680) (lf 1098989367538040880) (lf 1138699)) (node (lf 1400973) (lf 123151745351704) (lf 1400973) (lf 1400973)) (node (lf 14295916693) (lf 882782499154460684) (lf 14295916693) (lf 14295916693)) (node (lf 70926621122665) (lf 9002893888271801679880) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 8560235113882099269700) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 6715398561528040243240) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510321693) (lf 120959097602084) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 7748515293456293724172) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736230924) (lf 1008923977362178134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 954858784151896110) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1044940129259290680) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 8117450179329202356244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 9002857875967457067046) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 8855391997673941401616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 8855446081551400173658) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 828737101985251336) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1946263563) (lf 783715955829489692) (lf 8117450195821876772914) (lf 1946263563)) (node (lf 3288719401) (lf 1135030259721961496) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 860280997248581652) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 666609713886167052) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 1135014320695902262) (lf 9003002015344788996178) (lf 117108525670533)) (node (lf 1515577) (lf 7822257249148155150376) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 1004423674323501094) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195139) (lf 828743699055018004) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 131952335061104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253529727008) (lf 8855446057362144362542) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15638257831) (lf 945863686705791044) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 828753594659684388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 107212047581200) (lf 8560181056392919564330) (lf 2617319431)) (node (lf 31339370061861) (lf 954848888546885656) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033483997203) (lf 74773166325768) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662515) (lf 8117333079141820743688) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 89620667629596) (lf 7748515317645549535288) (lf 11745239183)) (node (lf 1089971177395601554) (lf 7822203199355556839452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 1004411578487455764) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599005) (lf 990868890009763852) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 116561319460936) (lf 14429642887) (lf 14429642887)) (node (lf 12416630952) (lf 8043708250025619996712) (lf 12416630952) (lf 12416630952)) (node (lf 1585337444088922144) (lf 107764957872176) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375385) (lf 846758097833033748) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 1564833) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 1080966172667084858) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 990902975072010314) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 127550328537124) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133852209157) (lf 963877532305375248) (lf 891816085010481200) (lf 40133852209157)) (node (lf 127555698237606) (lf 1134999473395925016) (lf 127555698237606) (lf 127555698237606)) (node (lf 1744981) (lf 1098953083654496264) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 7231952413996934955016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244966473436872712) (lf 1134999476013858856) (lf 8117450201319434911804) (lf 10035244966473436872712)) (node (lf 3825508373) (lf 85769960620060) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 105014769303588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 6936777489418304241676) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 8855419032465845207080) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 891817741525762098) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 8264898028930557345808) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 1008926169741606984) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250187) (lf 1099005865245966440) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 882808885621522468) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 828753594659766310) (lf 1204359)) (node (lf 56627600613383) (lf 8855274904083629555728) (lf 56627600613383) (lf 56627600613383)) (node (lf 8634058124478159274122) (lf 8265105231896812109908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 117658683621400) (lf 1098999263142838320) (lf 9597722763)) (node (lf 26941189349415) (lf 954876376337989656) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804037) (lf 990868890211549196) (lf 14832804037) (lf 14832804037)) (node (lf 13872496543863466164280) (lf 9002902895471056437256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 135802102669491) (lf 7822203205952626606120) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 127558314950692) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 7453376395475658784780) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 1008926174237950042) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 1080959575597318190) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 882808887433527356) (lf 16443580645) (lf 16443580645)) (node (lf 3522871) (lf 8560181044298291658772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 846770192460939306) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8855401004873196158992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079631) (lf 1080987063925211232) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 909801896485879816) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940491) (lf 837759151358033948) (lf 8117459203021131530290) (lf 9731940491)) (node (lf 62125695688721) (lf 6862945485923151052828) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 122605479002132) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 7748299120674179547148) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 963877535123947578) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 837761897721184296) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1099000915765919782) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 909808493555646484) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615890572) (lf 138551552344184) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 9298239972726016966702) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1044942878508122180) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 1044926379994693668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 846774590507466800) (lf 4765048839)) (node (lf 57728185999397) (lf 1134992876326060056) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 860285394489851912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 8117459206319666413624) (lf 11745222791)) (node (lf 3825623077) (lf 9297942725255005323292) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608357357895706) (lf 945860935041040404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050813) (lf 9002758782482003574796) (lf 17249050813) (lf 17249050813))) (node (node (lf 84626873552489231146975240) (lf 119859854393416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416630952) (lf 9298086847040151207976) (lf 12416630952) (lf 12416630952)) (node (lf 1843361) (lf 111057050353712) (lf 1843361) (lf 1843361)) (node (lf 3490073) (lf 945837291111579668) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 8264843985735028801552) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 954865383637680186) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582760) (lf 1044957722653294666) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162451) (lf 882803388063301668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605864921497911300) (lf 1080953530431176720) (lf 891820483057057840) (lf 79791760605864921497911300)) (node (lf 127555698237576) (lf 1008901980485435416) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158341) (lf 1004384090159480844) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 8117396129536604045320) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956873) (lf 878304193596047406) (lf 9002902924058358759484) (lf 9731956873)) (node (lf 7852236837) (lf 8043735265026314502172) (lf 7852236837) (lf 7852236837)) (node (lf 6510321755) (lf 105015306240036) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 7231952416195958210572) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 1008898683561574440) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 990889780932476978) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 6715398548333900709904) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 123153356161096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974507) (lf 630578717038575624) (lf 1974507) (lf 1974507)) (node (lf 3539291) (lf 1098981670956531748) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 1098986069003108388) (lf 286725)) (node (lf 123156108116112) (lf 8043564121643404345360) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259970569) (lf 8043735292514105196622) (lf 57729259970569) (lf 57729259970569)) (node (lf 2072805) (lf 7231754255613330292744) (lf 2072805) (lf 2072805))) (node (node (lf 92918464454789) (lf 1135014318145765392) (lf 1098986069003108400) (lf 92918464454789)) (node (lf 12550791339) (lf 1008906378532012056) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045589) (lf 105012756086796) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 7453331357280361742344) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 954870335063883822) (lf 9003002003250161090620) (lf 720655664502898824)) (node (lf 11363716799950965997588) (lf 8265105201110486532124) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8389369947) (lf 107764957872164) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 1008922875703066708) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 819750794525327406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 882806688410271800) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 7748479269057321205780) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3539313) (lf 6936777503711955402790) (lf 1597579)) (node (lf 100617059377319) (lf 981863889644355600) (lf 100617059377319) (lf 100617059377319)) (node (lf 182525104783372) (lf 9298167936022699835476) (lf 182525104783372) (lf 182525104783372)) (node (lf 16040714415) (lf 7748299118475156291592) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 131954482479128) (lf 9002839868166017318962) (lf 13624270987)) (node (lf 131403384971431) (lf 116556286296088) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 1098955282677751820) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 8560235080896750436360) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 9003002008747719229510) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9297942731852075089960) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 860288695038050342) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056865) (lf 8117513225325939146764) (lf 1056865) (lf 1056865))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551150198940) (lf 8265096203806836424750) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 1098983325056270396) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 9002920916466635718676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 7231952432688632627242) (lf 10000343173)) (node (lf 57727112241189) (lf 9298167898639304491024) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034073232) (lf 107764958093380) (lf 15034073232) (lf 15034073232)) (node (lf 1990771) (lf 747672308155727880) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 7231970454783723536440) (lf 702640716170477700)) (node (lf 1466419) (lf 8043537106642709839900) (lf 1466419) (lf 1466419)) (node (lf 15034138836) (lf 860290892853379092) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619420) (lf 801717702841630732) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1677910023) (lf 1080971125435793466) (lf 1677910023) (lf 1677910023)) (node (lf 466985) (lf 981877083783888936) (lf 466985) (lf 466985)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 6936723450620822208532) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 837748699420622864) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1135007169977581622) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 945864779774967878) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 101158828245028) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 89619861930000) (lf 882806686598234160) (lf 11208351879)) (node (lf 57728185999369) (lf 927833887449874456) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 891787499385962504) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 990866690986606600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 954870334661230632) (lf 8117513249515194957880) (lf 26939175854093)) (node (lf 7852236851) (lf 8264979100320919928860) (lf 7852236851) (lf 7852236851)) (node (lf 138003407855819) (lf 1044940126843371540) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 882782497342357516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 131948912115779) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 9298113868637915480104) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 876647) (lf 127550328922160) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 6936777493816350752788) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 6715371526736136437776) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 963886874261880904) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 1098976173398310948) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 945866977925742628) (lf 77978150488493595035746308)) (node (lf 417827) (lf 9297942718657935556624) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 8265105228598277226574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 8559919828922833928200) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368171745412) (lf 95668450738200) (lf 945866977925742640) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 1080966172666970136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804051) (lf 828739303625916428) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1008901984982138926) (lf 8117477227315245695044) (lf 5570224147)) (node (lf 65424633159703) (lf 9298167905236374257692) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 8560136003903971360780) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 1135023667417153620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 819750797746552878) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 909828286174543928) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 7305793440084505690132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8560118003799113007142) (lf 1089541)) (node (lf 127005875314855) (lf 1134986279256653840) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198023) (lf 8265123247394833252438) (lf 13893198023) (lf 13893198023)) (node (lf 70926084153393) (lf 747672307484622856) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7453250302387237781643) (lf 138551552344088) (lf 9002857882564526833714) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1080983764853276696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 860278798225293332) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 9003056017858387312648) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704458261) (lf 1080971125167358006) (lf 8560280153176907939914) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 819747499211669544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 891803992060379174) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304157569248) (lf 9003056020057410568204) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 121508719730837) (lf 123158389522528) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094107697) (lf 8265105211006091182126) (lf 4094107697) (lf 4094107697)) (node (lf 16040927463) (lf 909834889686761540) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 9003001981259928535060) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 9002857878166480322602) (lf 13221666949)) (node (lf 31338833174537) (lf 756690501989793816) (lf 31338833174537) (lf 31338833174537)) (node (lf 16107962512) (lf 666607518017028104) (lf 16107962512) (lf 16107962512)) (node (lf 16577896691) (lf 9002758780282980319240) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 1008913529384468508) (lf 9002857885863061717048) (lf 5301985295)) (node (lf 133602945163411) (lf 9297915703657241051164) (lf 133602945163411) (lf 133602945163411)) (node (lf 1835220) (lf 1004410478975811604) (lf 1835220) (lf 1835220)) (node (lf 14020088513050675216444) (lf 891789696731217932) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 1134999473396187176) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 105015708942384) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3457297) (lf 7453250299084138692628) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 79172890460176) (lf 1319067) (lf 1319067)) (node (lf 5704851525) (lf 9298167919530025418806) (lf 5704851525) (lf 5704851525)) (node (lf 108807456308923179341512744) (lf 1098987168514957382) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244363) (lf 111055640854564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 1044936275599491120) (lf 13356032135)) (node (lf 128104447402121) (lf 1008898681950502936) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 1044940126038065160) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 8117369107938839773192) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035172900632860393480) (lf 1080956280485314600) (lf 9003056044246666379320) (lf 10035172900632860393480)) (node (lf 4094107685) (lf 981870486714122268) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 1099000914557960212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 1044912086343614476) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 138549404860488) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 963862687287787560) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 9002812830075578630164) (lf 3473695) (lf 3473695))) (node (node (lf 2214830097) (lf 7822176171160722800656) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 1135023662652096584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925291) (lf 1044957723861254236) (lf 1925291) (lf 1925291)) (node (lf 3424599) (lf 990893079265738788) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 990907372917112868) (lf 1335429)) (node (lf 10773348921001831055364) (lf 9297978747454954586128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 981897976518230094) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 6272559592575707807752) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 13086818328) (lf 990907372917112880) (lf 2885787659)) (node (lf 1548429) (lf 131948912115736) (lf 1548429) (lf 1548429)) (node (lf 121510330785989) (lf 891789698409218060) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 7453376393276635529224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 95668451344430) (lf 9002956971651933814852) (lf 10403094675)) (node (lf 11437512781245968597014) (lf 6862972514117985091624) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057693) (lf 120952655151140) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 8117450174931155845132) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 499741) (lf 963865983540854830) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 1044936275599810616) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 8560172037099036901396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8560172046994641551398) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 954842293893496848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165199) (lf 1008926171352268890) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200722992) (lf 846751500763168776) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1140957189) (lf 878297595318222876) (lf 8560172053591711318066) (lf 1140957189)) (node (lf 26941189333009) (lf 131949449314328) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 1004396185324437524) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 107214866546746) (lf 9003056058540317540434) (lf 85771907383428)) (node (lf 466999) (lf 7896044225443127574568) (lf 466999) (lf 466999)) (node (lf 1135030266232520860) (lf 1044926379995160614) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 846758097832935444) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 131954482544752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529661472) (lf 1008901982096457774) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 846767993437601828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 9002920928561263624234) (lf 4764803079)) (node (lf 26940786647049) (lf 1008892084880637976) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222141603906) (lf 122604673597448) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 8560054936911655288840) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 107212853674012) (lf 8117450199120411656248) (lf 13892722831)) (node (lf 1089973376418857106) (lf 8264925057125391384604) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 909832138022010900) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598973) (lf 1044912086343516172) (lf 16980598973) (lf 16980598973))) (node (node (lf 14429905047) (lf 117658683621448) (lf 14429905047) (lf 14429905047)) (node (lf 12416630952) (lf 8265069178910537269288) (lf 12416630952) (lf 12416630952)) (node (lf 1843421) (lf 107758515421232) (lf 1843421) (lf 1843421)) (node (lf 3408153) (lf 882786895388868628) (lf 3408153) (lf 3408153))) (node (node (lf 1826977) (lf 6715317483540607893520) (lf 1826977) (lf 1826977)) (node (lf 125358554259650) (lf 102262635036730) (lf 125358554259650) (lf 125358554259650)) (node (lf 1080992019110461608) (lf 1004423676739420234) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 134148203610148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541666230281) (lf 981874338628845584) (lf 909830483788398640) (lf 22541666230281)) (node (lf 127554691580040) (lf 95662343831576) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995625029) (lf 1099000913752653832) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 7305739390291907379208) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035244966473436856328) (lf 1135014319756378152) (lf 8560172059089269456956) (lf 10035244966473436856328)) (node (lf 7852204069) (lf 1134992876326420508) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 93464864047140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8117369110137863028748) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 981877085797302312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 909832140035276850) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173))) (node (node (lf 270361) (lf 8855193839290336739344) (lf 270361) (lf 270361)) (node (lf 1035945575865442498) (lf 1080983764853276744) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 1099005860212703327) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 909830483788398628) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 846767993437683750) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 837748703581650960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241738821) (lf 8265123246295321624660) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 117660831105048) (lf 1099005860212703280) (lf 10403029131)) (node (lf 26941189316623) (lf 1080977167783411736) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482325) (lf 1044940126306500620) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259417144) (lf 8117477194329896861704) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 878304194132918326) (lf 8117477228414757322822) (lf 14161207443)) (node (lf 101717107859607) (lf 7895990182247599030312) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 134153237332004) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 8560181039900245147660) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730843) (lf 1008926176385433690) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 95665565270062) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 891816086688284732) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 9002902902068126203924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1098971775351783466) (lf 2483200005)) (node (lf 1384489) (lf 8265123208911926280208) (lf 1384489) (lf 1384489)) (node (lf 15101190289) (lf 9298240000213807661152) (lf 15101190289) (lf 15101190289)) (node (lf 1974511) (lf 945830694041714696) (lf 1974511) (lf 1974511))) (node (node (lf 10537246859) (lf 89620667236380) (lf 9002902918560800620594) (lf 10537246859)) (node (lf 3288670225) (lf 756690504137375772) (lf 3288670225) (lf 3288670225)) (node (lf 16577650839) (lf 860285395295158292) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 8117234002149041668108) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 981891933633462330) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 9297996775047603634216) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 860288695306485802) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 990873288056274964) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 702640708586242064) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1135002771931463726) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1044942872669577284) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 93461709930532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 882803388063301680) (lf 9597689991)) (node (lf 57727112224777) (lf 783718697226534936) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222074355730) (lf 860288693024784392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 878297596123529256) (lf 8560181064089500958776) (lf 13892706439)) (node (lf 3825623061) (lf 819740898920677404) (lf 3825623061) (lf 3825623061)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 9002776796880513089548) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428900450345598996) (lf 123156241842248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515688) (lf 8043735271623384268840) (lf 1515688) (lf 1515688)) (node (lf 17248821409) (lf 115455096930352) (lf 17248821409) (lf 17248821409)) (node (lf 3522841) (lf 990873288056373268) (lf 3522841) (lf 3522841))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 9298113878533520130106) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033566376) (lf 1098989372571549770) (lf 131957033566376) (lf 131957033566376)) (node (lf 3195219) (lf 891810587452260388) (lf 3195219) (lf 3195219)))) (node (node (node (lf 79791760605869319544422404) (lf 1080971122617221136) (lf 909834881834975280) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1080959575597105176) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 105012755988492) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639444) (lf 8560117987306438590472) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 88520417976457) (lf 95668450951214) (lf 8117477222917199183932) (lf 88520417976457)) (node (lf 7852236821) (lf 8265096193911231774748) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057755) (lf 105015708942372) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 7305739392490930634764) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 113262784872526) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 9298167911833444024360) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 1044940128856637490) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245))) (node (node (lf 794657) (lf 6862972500923845558288) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 1135030259721961544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072811) (lf 630578717843881992) (lf 2072811) (lf 2072811)) (node (lf 3318163) (lf 891820483057057828) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 990900775847247908) (lf 548869)) (node (lf 303139) (lf 8264925050528321617936) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 138554573144292) (lf 7305541231908302716936) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 756683911430455428) (lf 89620666875928) (lf 990900775847247920) (lf 756683911430455428)) (node (lf 11745452171) (lf 100063611633688) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 76972189679628) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8117414143935113560072) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 963865988708352046) (lf 7453376426261984362564) (lf 1204243)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 107758515421220) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 1008922877850550356) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 891817741928415288) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8117414150532183326740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3252619) (lf 9002812839971183280166) (lf 1335443)) (node (lf 96218610196615) (lf 1008885487811231760) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1080980466855444564) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 10939727896) (lf 7231970451485188653106) (lf 11476885643)) (node (lf 131403384971407) (lf 1135023662652096536) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 105013292859412) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 981891933365026870) (lf 9003056051943247773766) (lf 1220629)) (node (lf 135801968320663) (lf 819747495990444072) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 1004406082137194534) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 9002956940865608237068) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719763613) (lf 1080987066810892384) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564859) (lf 8855392014166615818286) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1098981670956818492) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8117513229723985657876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7453313361573549899818) (lf 13221568645)) (node (lf 31339370061863) (lf 1080943083460100112) (lf 31339370061863) (lf 31339370061863)) (node (lf 16107815056) (lf 860264503768612872) (lf 16107815056) (lf 16107815056)) (node (lf 7852679251) (lf 6789149491433807593480) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 981874339434151964) (lf 7305757431078695960632) (lf 1171471)) (node (lf 3959873587) (lf 8264898035527627112476) (lf 3959873587) (lf 3959873587)) (node (lf 15034138836) (lf 1004406080929234964) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619388) (lf 828739301008506892) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3691192343) (lf 102265521111098) (lf 3691192343) (lf 3691192343)) (node (lf 466969) (lf 1008898681950765096) (lf 466969) (lf 466969)) (node (lf 1827031) (lf 1098971775352168490) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 7453232284685629177876) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 79169669234704) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 990900776048754758) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 103358119936036) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 107212047974416) (lf 891813885987192880) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 954855485616750616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 133605361377491) (lf 909801897895477256) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1044909887320358920) (lf 8389599349) (lf 8389599349))) (node (node (lf 26939175854089) (lf 981877088682983464) (lf 9002956965054864048184) (lf 26939175854089)) (node (lf 3422855189) (lf 8855274910680699322396) (lf 3422855189) (lf 3422855189)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 909804095509233676) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 131954482479176) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281258) (lf 8043744278822639026216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 942183) (lf 134153237332016) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 7231925398996240449556) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 6862945479326081286160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 981901273039798344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958123) (lf 1098993765584724050) (lf 1958123) (lf 1958123)) (node (lf 3391829) (lf 846777889042399268) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 990902974870536228) (lf 1106053)) (node (lf 1368227) (lf 819734301850910736) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 9002641686692668473352) (lf 7449960527) (lf 7449960527))) (node (node (lf 92368641532038) (lf 107214061027352) (lf 990902974870536240) (lf 92368641532038)) (node (lf 12684976269) (lf 113254932742168) (lf 12684976269) (lf 12684976269)) (node (lf 14295916741) (lf 860290892316508172) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 7748515291257270468616) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 1008913530592428078) (lf 8560199085085080240196) (lf 5570256915)) (node (lf 11437233557518980268054) (lf 1080949680529866780) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332555767837) (lf 111057050353700) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 9002857861673805905932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 837765193034842158) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 990896933730746424) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3449251) (lf 9002839861568947552294) (lf 872488965)) (node (lf 100617059360903) (lf 7822347307946563190800) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 8855446079352376918102) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 74770012209160) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 756694358065217564) (lf 7305793456577180106802) (lf 1155085)) (node (lf 1071961176664260750) (lf 1080987063388209176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 747678908379611156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 666609713080860684) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704491029) (lf 107214598504502) (lf 9003002010946742485066) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 837761894499958824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053717661) (lf 1004413778718703654) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 81367081975828) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730829) (lf 1135030262339436640) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441184869865881632) (lf 8855401021365870575662) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16577798375) (lf 909834883244310596) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 9003056024455457079316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 113262784528419) (lf 7305793452179133595690) (lf 882786900221427845)) (node (lf 57728185999399) (lf 783712100156669976) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 7305793459875714990136) (lf 9731956875)) (node (lf 837769598262853778) (lf 6862972507520915324956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 891817739512496148) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 909804095509135372) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429642899) (lf 113262784528456) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 7822347321140702724136) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 101161445556272) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 801722100888240148) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1319063) (lf 1319063)) (node (lf 6778593349) (lf 9298239977124063477814) (lf 6778593349) (lf 6778593349)) (node (lf 108807751456828358694338600) (lf 945866978798223434) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342667) (lf 115454224236580) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 1098979471933243440) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 1080956277062172696) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206032956583854226) (lf 1044909887320743944) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 9002812823478508863496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035244958226898321416) (lf 1080971124227833896) (lf 7305793462074738245692) (lf 10035244958226898321416)) (node (lf 4094107669) (lf 1008892084880998428) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 105014500835364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 1098955282677366796) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 138551552344136) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 9298122875837170237480) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079))) (node (node (lf 270365) (lf 7895963147455695224848) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 1008923970718318664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1098999268176199772) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 1044936275599491108) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1098999263142838308) (lf 1597573)) (node (lf 1368103) (lf 837748700360425488) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 9298140911126400680014) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 666607514862911496) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 113262784528408) (lf 1098993765584617520) (lf 5033271307)) (node (lf 12617859212) (lf 8053653528) (lf 12617859212) (lf 12617859212)) (node (lf 121510330785941) (lf 909804096918732812) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 7748524298456525225992) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 107214061633582) (lf 8560280149878373056580) (lf 12013707411)) (node (lf 101717107957927) (lf 783718698971414568) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 127556167467044) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 8560172032700990390284) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186389) (lf 117660831383638) (lf 103914386186389) (lf 103914386186389)) (node (lf 1024061) (lf 981880382318772270) (lf 1024061) (lf 1024061)) (node (lf 6778560549) (lf 1098983324787834936) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 9002893894868871446548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8560199068592405823526) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 9298113855443775946768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714383) (lf 9298167939321234718810) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209264) (lf 882780298319003656) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1946296333) (lf 819744752848519196) (lf 9002893911361545863218) (lf 1946296333)) (node (lf 3288719377) (lf 1135039055815114776) (lf 3288719377) (lf 3288719377)) (node (lf 14430134423) (lf 105013292957716) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 6936642381429482881036) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 927848738104918074) (lf 9003056064037875679324) (lf 954848892909928580)) (node (lf 3825655849) (lf 8264979106917989695528) (lf 3825655849) (lf 3825655849)) (node (lf 1135028616763703452) (lf 1098983323579875366) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260675) (lf 882786895388770324) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441222253261226016) (lf 9298167915131978907694) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 882796790993436708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 878287698908119056) (lf 9003056036550084984874) (lf 2617368583)) (node (lf 57727649128485) (lf 1080949679992307736) (lf 57727649128485) (lf 57727649128485)) (node (lf 102157552558725185994768402) (lf 105012487651336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 9002776794681489833992) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 8560172056890246201400) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 8855220867485170778140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 909808494965243924) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050869) (lf 1098955282677268492) (lf 17249050869) (lf 17249050869))) (node (node (lf 963870385950048390) (lf 117653516124227) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515702) (lf 8855364989270316662824) (lf 1515702) (lf 1515702)) (node (lf 17248821469) (lf 108858027065392) (lf 17248821469) (lf 17248821469)) (node (lf 3424537) (lf 891794094777827348) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 702640711539064848) (lf 1269911) (lf 1269911)) (node (lf 116561454579844) (lf 1135009369000837178) (lf 116561454579844) (lf 116561454579844)) (node (lf 1080992019110461608) (lf 1044946177043005514) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490127) (lf 828760191729549348) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133852274697) (lf 981891930814890000) (lf 1044938474622779440) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 954858784151683096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 860268902083624972) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754132) (lf 7453313342881852227592) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 79724190736521) (lf 878301994572759086) (lf 9002893916859104002108) (lf 79724190736521)) (node (lf 7852204053) (lf 7822347314543632957468) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 12818186276) (lf 1810525) (lf 1810525)) (node (lf 14093889000144529899614) (lf 9002812825677532119052) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 9298140890235679752232) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 945860937054306354) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 7748461254658811691028) (lf 3227941) (lf 3227941))) (node (node (lf 6509830169) (lf 756683910288834576) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 1135026961187029064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 1099005867393450088) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 990895278289027108) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1044926379994775590) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 927820693310603280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5033730061) (lf 9298140914424935563348) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 119859854393368) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 61026049810471) (lf 113257751363608) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832803989) (lf 1044912086343999500) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710125199416) (lf 8560199052099731406856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 107214598111286) (lf 8560199086184591867974) (lf 12013756563)) (node (lf 135802102669479) (lf 8264925063722461151272) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 134148203995172) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056889) (lf 8117477196528920117260) (lf 1056889) (lf 1056889))) (node (node (lf 88521223348365) (lf 1080983768276009050) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 1135002771931070510) (lf 16980091067) (lf 16980091067)) (node (lf 2007269) (lf 990896933999181884) (lf 2007269) (lf 2007269)) (node (lf 3391803) (lf 7748542319452104507412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 6789203553321033809962) (lf 4630683653)) (node (lf 26940786663461) (lf 8855419019271705673744) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174932113) (lf 1135030259722158176) (lf 16174932113) (lf 16174932113)) (node (lf 17248952553) (lf 990866690986508296) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940485) (lf 107212853280796) (lf 9002920932959310135346) (lf 9731940485)) (node (lf 7583703081) (lf 7600815248872875294748) (lf 7583703081) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 801722103908155412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 9002677717688710758412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702747780) (lf 1008908582051905594) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655833) (lf 927833887450136616) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 882810541734133802) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 1044916484390027284) (lf 3482023) (lf 3482023))) (node (node (lf 270359) (lf 756683904919994384) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1008906378532159542) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1044957722250641476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 828755793682972708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 990889780730806320) (lf 10134560903)) (node (lf 31339370061833) (lf 819747494782369816) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953392339) (lf 882810539452432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 819747502097350696) (lf 9002902921859335503928) (lf 13892968591)) (node (lf 7852204083) (lf 8855256896282189807644) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 801717702841729036) (lf 16980549821) (lf 16980549821))) (node (node (lf 10330428896601853558792) (lf 123158389325896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 8265096200508301541416) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 120959097602096) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 1044916484390125588) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 702640714760290320) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1098989367538212938) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 909824986230177828) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760605869320014209030) (lf 89619862323216) (lf 945863679390810160) (lf 79791760605869320014209030)) (node (lf 10994520702000933650442) (lf 95665565057048) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158293) (lf 76972189581324) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 107214061240366) (lf 9002920938456868274236) (lf 9731940489)) (node (lf 7852040213) (lf 8855392004271011168284) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 101161445556260) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 7453313345080875483148) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1080956277599633448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1098983324385181746) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 7231970434992514236436) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 783705504831881232) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 131949449314376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517093) (lf 6567671468958578475016) (lf 16980517093) (lf 16980517093)) (node (lf 3375457) (lf 909834881834975268) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p32525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84459651f9874e47e2901c3c9240547062de91c0a47f07ec8e351ad8e4a46b28ecc5e523b1470e32e91c2a3670f1c8d9523d80c646428c3c213230d46de1e391b6a3470ef48d143d987860f628d8c545236145ee1d5917aa477012c8b251698b3a45a28aec52722b945be026916e855b0eac15644398a9210e2276c54509d90f5e1e183d687ab0f0c1ea441b878e106a20ac3c70829104e1e38412a2af084c8ab432b87520caa197c3a9065d0cc61d48330870b0e9c1c2437f874e0dfa1bec3a706f908e61078238846b083c11a423b841e08ea167c213059d0b4e10982d288e30f242384233841e08ca1fdc3c507f512fe2a384be86530ea4194432d87520cb216bc21305ad0b4610982d085ab084c16a428d84220a321fcc3c507f10fd61e283f487ef0f141fb4417878e105a20cc3c7083111be1e4846e89eb151427a44f18a8a13c2277c54509dd13ce2a284f2a2a30f1c8a843fd878a0ff28d2c2132349463e1d4918ea473012c8b644a9809a12a291bc15d246b200c3abc82f0ead0abe11982390b6e0aba919c119027900fe01f83d2a46315e433a4785905e1e123f7c8090fdd1e5e4178796a45f0a141be522d82e206c2915c49f012148a62fc85ff0b15489e0bd813887fb01b42de83fca44b036c06b802a87a70eec1e952238a761c942a752218d62149c372521f8756034c8bd521d83de0e2c0b3818ca43711fc8885219819e079a90bc5990bb148560f8880b031a1d9e3da8766a42707f4902521182d61aac22884d8a41f1acc1bf45538a76154a1edc04707b548362d985d8a417185c30a858aa413200c416c82f1059481e1a783510682297a471c0c1037122c645888eb11c60e2c9024a879f5a446423e9132867b2a1c19e5097a10a3d8423e9096a40b14ec392854f235e0ed2596c3c70bee162a1c0c3a707011e363d3878c950f0d3419f8b2c867b2a1c19e8a70a40704642375201a3fa47fa263c5470a86131a8ffc061047147f62dd85b70e1d47ee142837e88db0f2408c846ca3f31acc1c051f7879211b23a2c7fd0e8947d6022808ca3e70f142d883f8a3e3083c2d98234a3df03241504383874e0e0a8f6c3a70d660e0a8f5c171036d47a638986670d910ac61d582b0a3cf163c2e751e58416025413f51e3855a187e311861f0b15478610580950505477e202858f07a547765ce82b71455476e1d3864f0ca60e128ecc20b01320a0a3dec7fd0f79475e2cf86df0ce94756370849d0ced474e7518eab08f63a428e8c5770af21afa8acc5bd22b1473e097818ca39b16642d986aea3971c84306873e903720f441f881aa3931c641d951c78a761c842a8513b818202f489d80650055471604c8280a387048c23847438e861ee28e0c31722b10b36015915f059a0cb28dfc54702a600ac0b681e6a37b1ea43c7c8490f1d46ee40091b9907e1d82357c6af0d5a162a11bc20f046d46de0508416a2b3083c8ac51b5838e03c28d9c0a1083146c635a846509e146be3d888079012201a8d6c1fd076d46ae355816b06d146a61d386bb0c2a1c3a8d3c545074e1af438743d9809a0f628d2c65d02460b4a0ddc64d0cf106e60dc81cd0375468e2d5805b07d54686053857d0af615dc14681750055467e121919d842a466e03d88398eea1d0e41c8742a3331fac4248752a32f097410a51958e621eda8c9c257042946462b9856d07f1463e3478155065946363148446a31703fc04451898c7e18ec38751878cb61af416a518583e2072c2a7876910921ffa8c1c1490d02058434e91818eb62024419517f894a02428bec1d1039e0ac4383832ea2f7186c158413f828e1a0c18a869d0f2a212441441398d6213c2048c13f002604e2047c091001e023a8bbc3c722ed45e68ba8134a2ef17dc0558416a2eb045408981e6a2e70eac15751718a92189421c513b832a067c05e81e70226083c062802b032a067c89d47c98f061f163fe87c48f8320dc3e447318e621f02002c005000216a411047e18f8220dc40944a9878612a23c3c8370f0d1f2e3e187ca8e731ce43f04007800e000440ac5a707d11cd639a88148f871cd43e1516f8786128c1eb478190721e02254c5a3095145b61e1859d07b112a625483da85570eac155516b8f0220e43c451698946459e1e183da8eff20dc3bf516587860f628b1c5a90b9d4586402874d90421d320a9c14f02a600aa8afc151029a00aa8aec6b102e613c28adc0c9056e03ca8acc06d04711cfe402873f103e18d28abc11705a519f60418085005519de33e85710ced45561a48335068e2a1a8a9c1cf03ae06da870d15321aa107c87051538842108c868515182de05cc20c514f83a207640db514da1d60bec7f6514b890211d48735149862e0d5a10ac207042944fe1078579059608ea84fd0a5227e427a779cef31d920ba4787513fa27e3fec16d90aca14b429417882d905da3f928a1d14305e20bb47ea513f85be0bd47ec487da27e244c15b887ca28f3f1c174905aa28b0f1c1e190f721fe1074882509fa13e429685282e505f63f5a852cff105c242924fec2b9058227f28a1cfc505f641ba84fcfe7213e0ba48665141868e0d24454513f85720b0442e513d80ca44ee03481e694170ae41608a0a87bb012c1ee4037809204f2018c031006e00bc0198eae806f00c470880391bf100c60188037007a37ea89cc1fd0765) (ReplayFast.packedGroup 6 0x4d2e22f84caa693144428984fb16114d1e023808c94b714442898a5aa68b12dc25553438872110a9a0c5110a26142c581533f80220064046533d8e3a4a6e0fb929aa67707d41cb871926730d1c1d95337874e05c40f3530182e20e0a965d13f2595052e0a59300a66b4c3c84f479f8f3e1eaa963c3a1258d4cce0b891f8a663194c33c52d18a5a08048f548198ee220622edc5db0ada17728dac1ed0e9e1d948da52c9a2c203c23ccc17125a11a160a5868503961e64189476381b608bc158475fa59203c2072c16703da1d7c0c580e501d21d863b0875702b51d7e3b1875f0eae1cf4073815aa6374c6c0bb82cea65f167c33a532d80a6088a995c44726071894981532985224c9e9228446a64b077c198532380ee058298dd1a526360b42990c12903d6063298fc1f123254c761748e68a637196c2785319808a022298bc14d06511f563ea8804a62b05b409881b2a6270b1c8d55311858e0da2987c117059d4c369219207a40e1b22985c3130f361bda984c47109554c1e91282b0a60b0f241e384eea607037c15853018d0a0c4a97fc01b02694bf63b487d8a4e349c40c752fb8eca1e8a939c1670d5249cc0c745518a2a154297cc28722e54bd611282ad05561c1c97a52f7844a0ac497ac1df065d4bce16882cf023e46c2978c285248b037c92252efa2ea04ea976c045238a00aa975c04707ad4ba63ab87ad076d4b9e0b98521036d4b9608b813aa5ab0a2c96a52e38fda200a970c7f510014b7e1da92dd831e4b6e3b287b0a5b31c0c93d52d78fd61ffc2a952d5859200aa969c16d02de19f2968c28523d90dae0b3836aa59f05b40b7802aa59b1c8439f924286d70e4c1b552cb86460b4a964c74d0ed5206640c8634a58f05c48f652c582da04c40da52358aa648d40b152c38d520e343654eeb8232124c09d4ee79dd63b9420e8ee6a5831a1c38752bf88124af63098428a577195c38752b98e6a1dd295bc063011141f695b8423084241f295bd081083e423a95ac28524f607648f652b382ce0e2c0c752b187321c641da4751819218343a852af81920adc07852ad850a1be437e838303b249ea955c139234a47e28e5c2bb23950dae354836aa55307f43928552a54f1c6495183b4a54b203c3d552a3a3f61eaa950c225065e077c8bd529f870e496a94ec1fb00ee4a6e2a9923502c14a661979154a503012c1eb41c7838e4a0294bc77d0f7d4a56355840909b549e6305872324f14a4e1d9924d02c14a468af832ea51f0334215528d8d7a13d2945c6010b154a2605f80bb00554a1e1129154a50b0adc0649280a50701240625281876a4974078527f8c1a0ae493c527d81a649ee1429172a4f3498493bd24f0c6949d63f9875ea4e71b2c938c767108949be35486caa4db018411b51b5a36a063a935c5b3046d49a62d083d4a4cf05240b0526582e613ca931c5bd07f51bae35384da8c731e9c42146338c721bac319526183de497a902c1f10a26481292fc723076949763a787b0a4b707f439283b524b31ec44038552a4af034c8b9525581a6491a929c8110c6d494635884f2a49f1ecc412524d8eb61ec2925c60b0c6d49260698285248f186c8b952458c4a45ca917c59d07a91eee39c87baa4231a9c26c5207901e2002900c2511fa547ee40786caa3c7004c8fb51df8f62473640392408f1b1a9c365476d8f1a1db28e2c05d00be079a3a8c0f10c6a1d44412519f9f92164c7ea51938e2e1454921518588f63d528bec61b0559456e091865d05a944ee007801b0279213640786ce9097012489d42cd87520b32424c53b23090abe10782ae908f0eac8f1483f841e480241ec033233d153e38e854e827f0d0c09f4837874e48ba417c53d2421209e01a91de90430eac8fd433da40e0cf240fc20f239920562f291c49013074c8be47fd877a20523fcc59123250a0e10582828503082c140440d877e10323dac1f922b50f961de83e487d70ef41f542238412088a10fc209043d08861048220843b082410e427f841609fa22cc3c108b10f9e1de83e687d30ef41f443ed877a0fb222ac3c108a911761e0845c88af0f0422b44db8a7a136a214c54108511da63da87688f671ed43d947a58f6a1e923cdc7b50f351d763da875c8ea31ed43a841cb9012072a3b2c8090ec91f5e40487d68f4f20243fc474f90121d3a3adc8090eb500363d3800c8efb1e9c3be47478f4e1d1a39dc7fd0e751d263fe87488fc71ff43f148119042207a3eac8210fa91fa641787e88f2720bc3c947ed905e1fb2407c83f10791fd641f87f48fcf20fc3f347d1907e1f423cfc83f0f3d1dc642487708e7b212439e47f390921fca3f5c8490fd51f4e42487d28f3b21243ce479590921e523e6c8270f991e4641387908edf20dc3b7472f906e1cba3edc8370fb51bde42686f6901b212c37b4771908e1bda2b5c80f0ad51dbe406856a8edb20442b541cb8ede072a3b5c76d03951da63b881ca8ec31dac0e5473d8ed2072a006c73d00191cee39d800c8e6f1cdc00647338e660032397c72f001915460f8853b0aa2200441f876102ce063441e86a90d921ffc424879d05d60da226cc53d09b112be29f84ae896314fc258442b8a8210aa22dc3c108b5490e29d854e8a9b14ec2a652278a8a489a920c1fd2445483e1d3920e87b70f0c1ed41398a8a04e28ffc20f23fd0f761e183dc965b)) (q (ReplayFast.packedGroup 6 0x1a1410e53ed852a33141d68cb69947349465153d58b324762692c3a70752349295bc3a707524c3a8c5c3a707564f526a2c3a707524c3c66493b3074e0ea46a28cdb18ee462c23d92b6a3170eec08485a9048a0ea48c58c4b00a6101441387b70f721dfc39a822323ce0cec1ab8cc2a56f3494675518b874e0ea4167801b1bcb010c8c54ddd808603fc95b4d459992010408485a927660e9c1d483ab05fe0b3c1688107004219142bf8653051a328c6a28de508fa37743fc8d669bbb0eec08482090ee61f6c3b7845b0bca133c9e28ddc99930b141d383a9261e4f6417f8cc8a7d710b42234c47988e00d40178c90988f317c01d8c46a7d3169c2e64d7780c24c62656c65123ed316e1d383ab23e1042665681091aee316a5e1c33f06a22f0a6bbd3dd1aed4f9e04a80971a7e35d46d64743806a0f4c3a1807aa7c71554320844ca3e30a5c2f6828c9b1f19046c1c6e3276135de1d483ab0b6608ec00c8051001e47c411e826b04da4f2c67e8d8318ba361c2cb8041080208543bd87450f7a01ec6bb83d301c603149f18d97090e120466181ab1b1d4f8e2d993df8b36476632085d28edb17943b691d89aef361c6a68c8b00aa35da9eec3a922a9316e0848c5b27af4f5c2c8858f1a094f5e6dd85971a2d316e0848c5b19594f3e2bb8606a74b167c339857f0c0d37be0a4934f1b9746040ae4dc1895a13226d9c5eb236d36062cf93a49aef03a403d4d6b894a19ea631c57f0ce9316e9e583a727ba316c6d48d051ade4f7c1de820705c20b9c16d8dc11b3235dc6648d830b3e1b7c6e593d7074a317c24c81a9052200cc02a8db319224f3c69f4c5b98b64f7467d8c631a134ea467e4c6d8ca2046424c91f698c70e9c16f82dd05b234746538d010dbe0e940d681a91a26108c63e4c5b87520eac0208d6b18b60b8417382db1aee34242cf8def1b020a4414a82150ef61d243de93e318c6018411d857923ad318e9e58c6d18c6312c1ff93d708e60f4a9f1c3a7074a06049f181ad27524f966c7842319154f8e63b8cb3196e03a404a80b8a7af0ea41d5867b0af208ec007801b027537be36f8d81a75236026e5c269271d34266bb80412796372c6f98da519d6365c2d383ff27c209a463880551a120f4c2398091035a06a46f78423194535de11e938f047a0ea46bb83531b2535de12b825d18ad316e9ee93cb1afe4f5c6be8d77047a09749c78c5a9aef010410a83ff0b3e1dec3de83d308e619e433b86510dba35dc23a8d789ad701049ee93cb05d20bd46b58d731afa0ffc9f0823d042a1dec3ba87bd0e6a0f4c3359396a7c30ea41aa53df9a0a0ba46b753dd874e0ea41d593db85a20b3c2bc801b04754f5e1d383a927ad4f661d383a91b8234946b753d79ae634946e553d5813e0a329e8c5770b4a46dc21383e8a79b03fc8c6c555089935d61d383ab1a1b17dc055828c9a130ea43df87b90e8e1cd403e85cf06960d5c6cb41098b420422667c577082d042665683d50212459241cc83904290fae2a080cd039504269e583a707520eac0078011002600b40268047009608cc11d823d0aee15e42d285b305ae4f440848ccf1a120b9c6b94109821233946258ca70b22100c02a82150ee61dec3ba87310e8a1cd41f4807b0b9a109c071918c82130e9c1d482d7021231441738c5a82130e9c1d482d7279a10646868421012e4f540848403093637a2084c20700aa0ef41d383a905ae35d4398872f07d6042c08484ad08e235da9eac49b1a254f4e3b987310ff94f3e04a8111279e08523f1c7e30ef535d63b9821505ce16446be4d0d99aa34341738d74a7a331dc64482e718f94f3e39d877aa79b1c140ed848f093613c29e5c3a907564f262de806d04754f1e00c823aa78b17ac8d953c381124f0600c80c4a77f10b48bb53bd8b4e0f929ddc4b32773018c1fd53b78b460f529dac6510ce54ece1d383a90246197416b53b18bd6181a9d7c59d27254eb62aa84cca2d301348b44d258ca60b42677c5550a7132b66568cee9a43008409d4cad995a348416d93a91a494eae2cd8678a7530ea41ab53a78ca24e9636e867aa7471b8c1d253a184ea4e7e023939d8b4245929cdc4030b4e01541f553998b460f6a9cbc3ff0b4e479a9cac119027534de2d184a107b532b61d383a905a24c3c3298cad05fe34da9c9c04722c94e463289202a71f0ea41d5938d80c208ca9c5c39723914e263548770a70f1e543d45297a52e08529c2c57907f211aa9c1c211041e0ab2235c46b097d4aee32d92baa7031a0c163833b06214dfe2aa8444a5f300ac91292f8a6fb02dc0f6818ea6f7168c91d5379a2e60ac414482290b154dde2f68606a57b033495e52078d020524258519389fa1a9c38b81f123260e6c903537582fa1af4278530d8e2e4c329b9c0cf01a200aa9b8d25d076d4dbe3548368a6db0e7c8f6536b8d1a0cc29b4c1fb0aa54d9e0a48681095d4d963cb87a0a6c714749395089a1121004841536184b23f4a9afc59707a549ce1c99272a6bb4d749af8fef04aa41b29afc26304ba3f129aece5b1cfa095c719535b900620149acc82d10224d5e34e86f50c5d4d562a983150f36202a5e6c491097d04fe61e8ab3179a04fc5fe533d86864cf218ac343028e1a0c18a413f8b8604fa9a9c5c317054d460aa84bea69f1a0434c533d828e4cf29a6c16d03610476090811d03cd) (ReplayFast.packedGroup 6 0x151c2a286470c92337c6288cc0a4c706b40485253868e477e0ae9197a49a0eca669c021027920f6029883c989f313c1ff8cd283ab1db40ea4e13822e04d26d8c0390ff107566d881d5093e131a6fbc5a900a609441104ded8b22465a6dfc591042936e60fe872523be0eda0eacdb103aa3362627c5470a9210141fb8063189d075605781d503ba36e40d88dbf09361a4a6dccdb91b7f107c6664db98a86151424d85329b6336c46df4cb18a8e15242d485a719620ff46694db19b62128c2634db19b72108c6d84429a5fa10a22e7c58f080a09742e74db1884236c26eac061011936e66ea84c70946107c6dc4ddb809a0f5a6dfcce30842336268dc65319e7045c16a4ca19942131c24e8ded03ca36fc20e8e1299d333cc1d94ca18a8615146fb81e51b7e1db46ed841d083e37b46508d1b0a6606ac6744d1b9bee494c674cd1b19d1494e0f28dbf0eda376c20e849f1bd907962a1854903ca111239bc7390e6d4786904869ca387151c2a486109a370bfc68d51898b4248ea62ac5430a8a3152773c5a11d43126c1ea4e578afe11c271dc65305a938c6416869c9c474a943634e1786620d5a70ac04d094604ea709c76d1bb507960f281d50b424e4c91d81049c231c8c1d84cc5a4a61eba65ed2a50d9131d61fb83f5001e15b48b24c558dba14c2628c3c92385312e2e68cbd00f51e2e2a1854709951db62a285490e7717ac20946938a86151437185308c23018c1fb41c78a3a02dc0f6871507320b040e392de8bc71af40be83828bbb41f477344cf9d663d6420f8f5488b3144434c92092485112e107827287c701b4931436da4121a6210dc55b0206112a086c047009a004c008844f24d2177410d810d18aa3144638849b07c60b3c16a836d1c76105c216842f274e4aec2ac84ca87c738fc22793750832108471d436d808e31d2086c5dd05fe043213fc05b044104362ee8047009a31c42ee8047009a043417a8e1a821b00440268047043604342ee85950c8e49a4239802d0026003c13f82150ee61f6c22d84cf0832388c26883e284ff08f41b693ed04fd0db62bc82d3062e09fe1b68e12821b1774023804d005a003c088810b1c3204343b9859505ea386c10a823d1c2e1fe411f8e291c2616cc9f6410d8216013402385dd24d2086c17a82fb1c3a00440888e19189e312c08680090016004c227827f0dc61b6c71384211c4610649ba82d5257610bc20b427f809a011c70d877f0f0e31346278c4b1c32165410386470b4200b40098011001e0f042278607052209fc3148e151c2e15e432b865b231238a43fc82570eea1cd4308876f0b9617942f186931c46116420c849b1c264dd418b92f28c2315942d482811c260a6418b823a8bbf1904303427f85220b541698e151c2e0d7c18b827f0536384a22cc22104461844341930a843749a4023804d0bd6086c0858e2308420f8e24d8e2686db08fc70b421ba4d217742f5857f0bbe191c2398047009a00b4009800f078233147088e23040e165404b83e30ee631c417d82f505aa0b4c70e8e1b06be0db418b8e151c26478410a876d0f16086c39d43e38aee177c1e087db0ede1cbc22c84ad07c64ff2662c5dd24d20bfc02385eb1c7631d6210849b1c7d31c663882e905d63842638ce1905fe38c22eec04728023a84721804d1c56042c9348473002600442f58419099e17743c387db08b633142b486451cde0be474582911cae47841af82d48bbb49a4008804728023a842f58419099e390c103804d1c56042c6388c7508e6168401680150026003c1e183c10ee60b9c17c8e6f1d16461c14893f90bba395c7568563012a116c3f2800d27fe162c32b91890ba550060239269084250029e1c6410c0e39362bb93d48bbb0b9c7378c7118ea4fe410a8ead047a177431d863f257639a49e1823f1c99500624d8eaaa7ff16cc2d88e4d00b63a6a9fec3fb1c414fee35884eca7f3164410a82e705e608f41228e6f1cfe393418b93c30af208e29fbc5eb082d17de2fb8418a7eb155422153f38a6205cc29c53f18a6214e49f7c17309e90fa62d3840300aa0fa29f6c31704714cb62d4932ca7b310f41fc47338f021cca9e1c2f305a60c5c73f53b3862e0b4a9d3c68f26a14b462b7856d085a0fe48d9c019082d462e1d092d09b4b00e40198e049adb0a2c0bc837c9a3b322416d8d1c9a8b08fc10a4d1da752322a684c309191534065c6869899f720a434e4cb3852a324263bccb305b2043c14a8c8905ce31da679c73d0f51336e2cd8cd58ca219e2662c1110c96116a659c2d9021e32cc6b682e7198932ce16c810f196533260878cc385c235ba65ec2bb044132ce17c82e11979329e2cf867a9947167c9d34c438e3e1a641db8b8d8f6620d216cc10f05b23422342c71f076d0b6667d8c7d02120c241d483ab05b234041478cf319ee0a6c1a48b8c821f043c63e83a707524c3c1688653052a347465382fd1a0117663bf8220821f0b1408785970b2a4f62087cd45256e33240878ca319924adc6a2810f05fe31da087c10f05fe0be469282951b49087602193c28413004c01080c4821f0e9c1d48ce505a24ecc66d93ed1a4a33ac323847b058a32dc2bf918b196615c42bc8cc3188601040848209047e0a6c10a87730eee1e1c3bf87db0f22205466a91b30ba61764267862904de116c22a82c31896002408781f901ce))) (q (q (ReplayFast.packedGroup 6 0xc3aa68c02100360382187c79d061e0a6c1b35237a46e488a8ddc1f3025202dc8dd54cf82aa0cc28ddc39b237553366718ced080606f2a65c129025a2bfaa64c07104e9485690a9242a98f08941394fe38e3a2dfa79cc26304aa3ce2671cce31e733ce47f190189c87314403d41bd837a390a3aac7130eaa1d6c4078833298b1b1c3778698a843170ca10541d8c5e507434f4fe385d60bfc7f154c38f0609faa60c1030a9152fe0ff8548a97b0524a58919902c152ee28a8399286152e61a09426a96f0f3428c8f14a9630524a5854b583ae0cc2a59c14725f920162e181fd100952c61f08681096120ae407882aa95f07dc9aa54ad8e42154aa55c7210a993ce66718f3e99db33b479c541f8e36507aa54c3cd0a3204ac7c954a784ea08941ab827aa94b0e54a1a54a3870e50d27fec40508063ff2a50c5c31009527e1ba81e6900b1c844028552a93b1c647ee549b8e4a4a6aa4cc1f502520e548cb815ea92f047c0f3484d909a1eaaa4ad18102c1524e390929aa9231c947ee548fa8f609d29a5d34b0999523624984bea91716ac1f6548982fa05d42375487806637b42018055233552160b091810d31520e0aa832ea9031d5c0af5263893e498a2ecc5d90ee551fe00d8088a2c307ec2a9916101d909fe2d5827ea8fb0b4c1c0442b8fae10aaa3dc22506ad51e608f9456a8ef07bc1cc91c8a89b0d7486b5271a89a0412638c7f50f5506fe0b492710f1906f66388e2b05ce39ba0c8c7f32529058e0c881bd032500f601e821482bf058c0df815ea63f07140c651bb8a2a4c7c8dd8192a7231c5c9c8547587f2036c1555473a8be01b43128d3aa8e31334265848d097d51be0ba867ca8db09841238fbaa8d71c7c7ee5469a8d239f41258e46a8d3098c124902ca8cf0cd4595529384be091c716500b95520f8454e4fdd83ea4a4a79cd00b1e720bac7ee546580be12faa31ca6302522af2a30c17d0709517e0368236a8bb38b41258e409c8731c472153878e3e07d49c3545ba8622aba74dce9b1d5a0ffc749545980d612ec1fd545786de0b52a2ac1f70d06051c38e85531006514e3ab8797105a4bf40ae82eb0d3151467ca8cf11f5d513e096866b060951361018442a8971c4c3338698a3471c748b5c1f70aa51f168b582208f071e0c3e291a2a89318942235447886601b41fc540f8022503aa22ce430802402aa21c0550e854e1e18a93870765510624793a69c630ecc71887aca87f07d4a17543d8f660eca8f0c1fd23c150ee91b8552a8730574a1bc1c5031550d60fe942e90635064418543383be0412a18d241235e44e2a17c72524b244e2a16c11d08e147868f08552a85710bc8bb5429893a1332a13c6830d39509603191f2a41348242a954238702046c33e54218e361a0ca0fc62f0d3a5076416881ca837034c1554805900a5066408862ea82f0d241a38ab4a82b2dfc1a88a6ea827199c1a490cca8230a94313540f80320222a06c1cd03b20412a05c1ff0361502621791b6a80f018c1fc540583fe0412625c0530f6e1efc3dc877f0e8e1cd4625540385761732425c20f10954be69c192f8a6f3187c9bc523583ee48d23a8c2bb0ea10b362c282cc9a4707e46914d1d821e3472965c069259549fe391927ea50b07e494253918722154241fd38f107d42be2d690ae99b3047c66c4cb583e232d2658c1fb196100fe2c7803ea57f033495f529582d64a52957c1f9255d153e29d854ea6a309b49a84d2f82a234ba65dc68f197537b60198deca65b09449964da580823692235c68708d51e661cf8798a56307bc95852e784024b9a413c3bb104d20561058814a2731c9489c515d89324e422a2c54522b95006a00894b0716235aa00c38d073222ea9ffc0cb03f2472492e80eca7fb05c41c253f9a6ba094c1308e40a7db137420c5385a2ea04f29b0c04502754d462cd920ca61716b42d7870ea5fb1a0c18952f3873a4b7e14285e2813f027c04d9172a5af05cc27852c98af615cc2e952b380d60fda94bc1d7039e06ca91fc01b029e4e128dec5ef083542be2f385990b153da6137808e9a7716d41fc4d3380ce079a697c22b065d34ae9ae8d2784be09949b04d23856e0ebc8de91ee99e312042438faa99db33b417482e71f3933b67b482ff2179338e67190c305fe3daa671c2e905ce3eba66fd10b05d242ba66cc1dd03b6333695d82d48a93152406a81e6998f07d40ae4cc1841e0f142de86ae997712449a84cb589fe490a44ec89b113a162a4dec1ef03f207d44de461d8c3a162a658c2bb01924b2491f4cab83de4aca641c71d269d315692082bf10161ecc8d6476d8e3a07dc96b9366807f0ffc01f46498ca619d2263d29707a50efe9a781e58fd620a20eac1e5077e07546418cf10092192469d82e905f6348c693811718a9079626381e51a66127469d82ff19e107960f28d2b083a1db46974ca1850a4db263dc7c50ef50f762d183dc98ab06a409a4c518e8e1f1a349c473098519262a18547094a130a1dfc1d5194231ec65586490d260efa627c31705a11a4e2c8864926f6333402086930f7e1df43fc8cba8d2715149e28cd907a610742398c5519c51926627918919990efe0ea8c7b194207946668cab008233b43248545278a33642c883bf07a610742398ce30d260bec66343bf8a8a4f1466c83bf0b22081c65887b70ede17941498cb48c93) (ReplayFast.packedGroup 6 0xa2c0564761872a10f460c80cd0a8207ac5ff820300e21c0c0a081d703be056c3b0959f0ea61d5c0b493930fa61eb461c952f257a47246138407188214a427952198e1a1c2cace94af243151be0bc946ea8470a2ca1155a184d20d5c8af8330ab331c8ca4c5577872a295aa40c1292902200aab7d4992ad5539e1968269066152be053959ca91b1c84a4c545b80e21c34385810303ce4d560a0946a979b55bc31385b704e52b7e109811f0cf929ee2be85830c4d296e38f83b2827f179c31e813f087a55da09fc4cd099604fc31e95712866179c383957704f609d406a84330666083cacd8bcd291a514c3029149299a557456d9434827f0a5405d80bf0182179c38687030e161bf4304863d01f20404abb95710c4210f4219827b04ea132c2668333041e085ca7384910792123408e86e5251208ac56f955f2ad61c7c09f839914f6296a56fcadf0e42516cac49599295e2e1256fc1fd2b422b7c38f935514ae52ec55b545b83fa5284a2d8ad8ab33300ca5d8af2aa9b562c0948ad8979f0ae45db4bcba5aa5664ace4bb5aa9a338a56fcbcf15be52ec5e54a7b857250d453d8bb5270e2e22ad4c65305a538c638f8e30851f1c0c14783812b39569e1ce8cf2ab2b0d24aca55a580aa4676019919cab4701a4aa9445986961162ad0d55f15b252ec620545b857252ec5de4a5baad2296ca1a93871795296e5578a5b28b5567e386870b22f156762f8828cab3707fc0608104ab33008416a55978b6a0fd2a19c1cf28650546068815100dd56561a3958bab162ad2ab6c56d2ad9564ea1a955cab23007400c800f0456457c0374b8585722e12ac7c2b91751563625584c8ab170ae453f5589857229d2527c1ef03ea295c15c8a4ea9cf4e9c38384bf29ce09d4a8f92c90aea054aac3c06d1a75514e3839452955f561c5575453897e514c1e4861cab0f0ae453d55859a5e0b32574c389072a0e5c5744be189961c1c25f94530792482a572c38917c20e6c57255838292477aabbc6272ade55daaaed55d17f1560638c8723188155fe38f957d8e462ffa568caf105722b42abdcbe905722e4a96dc3952a86064e96d8192aaf316b4abbc5b704e955d65ce82b917fd55ce2aa9116aae31664a8f4ad995b20ae4587556baad62c2aab7c70d0e061c2c37e930b2a3e55b62b78626987f1c6461f556b85722b52a09c397282554b60f783952a864b6c0c552dd83de0e5496e9542959f0e541c48ace95cf0e541c48ae6962315eca964adb96220ae41ca839715b52c461ca83971621554e38687030e161bf4aa95569a86a30eaab3c5ef082d559688c913707fe4492ab1c5c31d52448e8918401222d558606a8442aabf30ec15c8bb4aabb0ae45cc555b872a22fa04ec09d0136079aaacc00f00220382aabc06707f1052e163814aaaab1944276543da87a1fc2aa9d1fd04755356a6a87a8a91b52342654bcd979a132aaa8c35704d24e9c0aa95110661553e3898511248554e61a89538a9931704a64554d8cc21a6aaa5c51128614d969b28364aa931fbc3d84dcb8d0205246e5869caa1f0d0ca105453aa1e12fa98fc1470d06514a287c50f263d551e27b84aaaa8b1b7c33d54478b6a511a3eac3e10aa61f54947554383de0e541d95541841e09c2233c4670cbd53c628694f0aa7f15e42bf8626aa7b07d438f938b0a2e0e5c68087ab0dde203c8f4480d82520e5440647f58a824a5435587f4901b07ac40683b2a39f07d41ca91df076607143d88765239d20363d687b10eae1d9440654d7828e1a0ca6b5199a3324d9aa9dc523236154e62899430a9cb0e5ca7255298e2e04a4a9455378e061c1c165952baa560cc2680c3512676199c6805535872a50faa99c387287d1166389845890631c6c33388310d2d54c60eb813888b307c422c552f8aaa52a2a96c5810c4d54ae0eb8384aa53145498f5527809204d2a92c20f04260caa22cc39b08b14c7e0f59243100620043ab91b9101b4c7c0ae44598a2a199c22c47f58fea2032a91c3f9274d54862aa8f78aa3f16b42e9551d828a170c8cdc033233637b230ec6210c39536e0f994da885710ac3d8551b8e26199434c551382aa544c9d35519868e477a8c0d181198d545e2e183cd1f291fae3f594b0a3bf07d48ef5515825a19aca6b55138cba0cc2a5cc5c32971477e094839523bd544610983c90cba162a79ccf3903794026021808c8edb05243b6934f08fe50ea67dd0090802400a3f5c6810fd633eaa87c46109991a7e108820f28351a6e34f86e90d3554363708676aa171a0434e53f9a7f2097c9ae511f9d2a447c2029106aa130e3435495078cca1b22a82c0e103cd0db638e866b0a160db2a81c66b0cce2d92a80cc030cd62fb2a7fc4f503ae12faa7ec12d158148de0fb8147246d53ee333866d1751536638994d90d3d53e610b8272a9ef1aa41b354c5905a203ca62543f86a250faa7ac48d09e953ce3cb8312a9cb199ca7254e38996538c26654f1872e50c2a77c257047e392aa76c71326760e5c333884ca9d70e5ca1a54e9891e12fa1b6c36d0a99539e3839447047601a425f54e58e2614440fb8459a61a1bbc22c54e388be4e9aa70c263049209547dd54c58cce5312a6fc0610111537639281f50a22490c40587b3267549962939264a9b701dca5e54d990561b3aa6bcdcb0d3153563419388a9a71c742a9430f8f2a)) (q (ReplayFast.packedGroup 6 0x2bc509935495b70b0415b8adb15ad2e2e1608b8aa6ab04fc0578b11066627040fb871d24332e1456cc2b915b227743d8812923be0e543b29436977b525c0154b11827e2ef458889cc977b04fc90c8a0b29ba180c5de529d84e64a6e02194dea43304fc50594dd0c06292a5dec2b71779480e16082b7174e54f45dd51e18412549a8b0d54313a70ae44e9500b824611ba790ce7f080243626b6c34706922732620d557097d30e602d948a97bf010c0444a13971220724fdc9fb14252f3e333866b146d2f3638f91e0979718ecab84bb9856e23fa5dac2b910f52e2e15b8b8a93f70ae44fd4baf83d604a4a1c4b898e3a01dc94e81c922c1283650682b914912076160881c82c71d940b14aad83de2ab25c2ca0913a61c8c56dc12923be0714a964a039412274c50187232b052abe5578a289483290451dca3b1405281e56d8a0694830adc5204adb85822b6a520c2c1175d281e5038a4094770ae451d4b11856e29fa56dc2b717652abe15c89fe94172abc50582b717712abe5058a46907320e403e49c1955e0b0415c89c095b3550c4ee4aaf93960adc53e4aad872a38c2503c2b9140d2a7600a802301892a365cc82b7144d293e00793c0903b0adc5cd47d5836e127c0d847598e061c1ca7f452787fe4fa2257c341112104fe31e813e892f0ffc676442b867e24ba166c3ff1ee104fe09f80830c12179c166842b03fe03045c484af1a7654fc588956d14f64b4c56c958b155e1c743ac8a9514fa2a74aca81fd286a1f541c38397155206dc0d88ab7274e125c29392028eb3562c3ac8aae895f56542574805883a15262118f20895f04fc166842b2b16030421e8aaf0e3a14ec06a842f171207fc042870d0e06182440288a3114a50d496981fd070e15242a9814102aa457c40187ff155202b43f68681095e508c3b8844f151a13d43558aac900b0b3421e8aaf2b1618243acc8052b1110ae166813f2ae2179c04280830c121d641018a4f2b1610f4a9f8b1114f6189c2db8b85179a0ccc56d936b02aa207452b8a9514fa2a7480580cd0e3e10acaa1481dab12170c40e4adb84060c645e7481d8e3616dc101860926d6077cacf862f103a20b45da4a4f949e1d661668609155e562c0fe87592b2a55dca1a4759a9425622166c5e7027e0b341018759018210f4588956d14f64b4c56cc6070a5a1d861d181b68eb30b34101813f010a020c56d8bcd066609a43ac843d2a7e2c44ab68a7b170a1d8456c83872a7e2f7a56cc13f010602141668adb179a0ccc1348759087a54fc588956d14f6080c5c287610bce189c0388707052e2f2c9b595a11ada0504573946a8ec3080c3838ad92a9a2ee43b08331179f2f2c14b80fb185d2f362f3843d17991d6609f82cd15b609a421e953f179e080c3ac838717bf03ec5ef8c2f8e1a1c2c383833103ce525ca2b4bdf80e24d523acc5e7027e0b3456d8269087a080c53d8b11170a189ca9f8bcf010a020c03886090e0e0a5c5e5936b2b4235b40a0875928d52f3e09f8ad900e256625c2c085017603dc8af8c38959f0ae45674adb859a293e21e85e706ae2f323acc71b149e0ae40b08759102218bc2e18ad107162e3a166c13f2ae2179c0388b8515b607fc060959517122f3c2258bdf0e3e0b340a081d703be055494d8c2f0d02516c0fa8d012a2a0e1c61e8c210a5e06da166c1ff010a020c386870b0e0e0cb45e680d50a924cdca4b816f059a0b525efc1ff00e21c3461d89b525a61c9494d948c979f2e2409f8b8515b656540428071179e1c7c62081d703be0c6494d89a71352516c8af8387071235b45ef4c4184d203042f3808501061c3438395ab06620a5c10983a3188255b43034c4183fe1524303857325a52f3e13480c1010a020c0388c3b0e4a4a6cad58297070e55a25c4c13f2ae2020c1ab921895b72e2409f8b852ae201c438f959515b655bc5e794811882179c038870d0e161c1c1cf80ff25360cb45e6829701aa0dd408181e6a903020c90cd55304e52f3e1ab82690e3e2f3c620cae7286930e6386870b0e0e0cc456f81e6979f021404180710e1a1c1c1cf80ff052e4a6c108833125aa0dd4a608b1095b704fcaca8b890e3e01c456d943f2add2e265c2813f161e30ec03887252b2a52625c2c13f2ae21824620844b2902565461c8b850c0a0e8c5e78b890996110c219815528a52f3e38d80c103fe179c09f80710e164a6c5e6829701aa4cdc90c4b85827e3104ab894812b2a30e42f38b852aba2f3c2e186672b3a43b25c2c71b027e021404180710c1207dca50933d2536524c5c24c39818201c4aaf8721187248d41d18127025a06e4297958ea91b15245e65481ab2a5202620c13f010a020c038833304d252040ff80c106ae5234a9983a3052e56ac0eb814d1882454aad5c21103fe1c343838331243205c496a8549162154ce38d86092a6655745e785c3283b199ca0e55338e3618240fb94a12536524ea9980c103fe1c0c14b949324314a6e0a0929aa92708448f5817107024b5427b94ed12dd52361999481018207fc09f80712abe1c84a498c39028248d41d18127052e502c0b8921898731c840fb855310161ecc61c5481827e01c4304948d0e3655bc0fe94a129a65204568548daabe523456c4b89aaba508415c8b88ab3b167c30354978e1a1c2c08d9496988306c4297813a98730ae499d8bbc9833) (q (ReplayFast.packedGroup 6 0x22c645881fd11d538b67dd8e4b1c8238b41278e329c97467c12d82411c95467e8cf8e7c9f77513c132824d04b23eeaa27d4371f6609447f7543784ba090c81652018b6e08da8cfc2451c8d439e8cf85950b2e4212733ce67090e11f48734e67a1b211fc8694e49a402399c7248e2ea40350dc9008fb0a86f0974121901ea063399c12d8e2e9ff3425c23f848720fd392612e82451c8938d67fc8e891c6a09147244ff9a0623fe41288fb4a063090c12e90308b5b16b4844c5990bad244e59c838b159123be5bc82b9163d237646e82bf0566244a46ec8ef05722372730d0891cce39841ff8e5ea1134224201840520f54dae58b82b916914c7e563838b166d2ef61098bbca01719748054cc58e463314930530d97fe0d045e052fd899a53a426552598686535a904c1f506a2480e3408e30885712bc21551df9f4e11ec7c951cf8e460eda8c2c4bf099512be1a884ae86231a0c188516180e6058231ac7230c693d6e8c28f5a9e3b49648d64be188023c72318c7230c6129560fe81f503de2952231c4cd08c6132a5ddc28502e20e741c1442b885622a25c8c2b7173e2b645ca4b8daada284a5c2c4650a7121361cb884d2a8527f673f80e91e090c3e4fe938a838b1ea43ce81c5061d2c4638e920919052b6e2f7842f08251e96341833b058e1bdc3cd87a5147f4bf40e2c1c506d128ee1608bba9437274c4ee4a078cca1434986413f8c7a04fa31cc719071a4a5431c926e9407199c501933a909b14744264a03971a1a6a4fecb8d28951c2e04482748c2b084414b4303a2b64e9a151c05b044504fe30a813f1406282c4e082a30e160e8c18181f310fa0d2ca2a89fb17220e8c503870302e24c041c0821105960b045c2834b0e3a04b44fe4a078e061bf429786e5094a06e2385c2a3027e2704505870b0582480a502c149292a4d3a385c13f13820a8c5058a0705822eecaca94e48593127c26642a39406185409f82c907460a8c181ca070402462c29681b7295e0a5a151ca03059204fc6b689c10c2a07dc385943710f628240fb83a30dfa282c38f887d0e0618240b89301070209f41628a0505960a8c0dc86e5024e19842cf94571bde520499842a383ee13dc29792431466200c3ff866b025a1d5c3c987e9105a1e3c34d815f0606057424585910392101441e82a2940b07dc38f89fb234a4c7c2a28803147e13ec921470b827e280c30a8a0b1ada0b2438589c103ee50da385c9c10e3e51544fd83a310fa08f4381817126020e0410882c505961c2c0dc812713fb515c91a80712af11c2e0fb94d3100620b43f4879309ee14bc5f0866b025a122c34d923528760c0c202814523350b2609f8a031ada282c38f89c1141a199c8b08a0705920e1c1ce870b14364cec68086a90f561a044078a3b0d92130428b8a328e17282c50686670e3e27f435486c70cce210441694a0859304fc5018a0b138218546b69161140e2834333871f25ce0b2451f933b072e340435387ab0d02203c51d86c90982140c51942c98c2a280c09f8a0b1ada458450392e7141a0b244fe8391141a2814333850516225362164c615140604fc5058d6d22c2281c10089c115b627ec43e870d0e061c2c0b8930105160e040d8821105920b2c97690af04ea0c5c13d5161a6d62702502c2b914092b6ea4b8a0c9407458409f89c11416280c1a5871f056e2b5ca4c80e915b545861608a03827e2704505871f1ada280c4ee9161239e28ca8b0c13f1416270438f8d6d2b0628eca9a84c1140d280e09f823d298a274c4e08d6d14161c7c8b082b929ba1eb43c9882d14061304500866b289e477ca4c951d0d35473e28c91cea9bb50d450354c5872a274aa50cb110d35525e38986831a01524e05b8ef8971714a437249fb971627eaa46c7ad298a1eaaa45c04301894b6e09492daa78346e43d5933a983f14742838519183d4d5613d831d04e9185631e8614832707ac094839b0a3a064c99d4ad98cce1c4c0fc834927162e349a746158c2a2f2c09f87030dfa2b6406180bd10fa281c9aa852d07461b949e084470c4210cca45820f003a2f7c13a548b8e0e515c8af86510cde507625f84c8a6ab04fc4e093550c2a281ca0e8a0b24072eec389834b240634042608681148150761609355827e185450389c11ada282c38f8a0d283a3404a9e868126aa28caa0eca0b141a1c7c3048b1128394f061ab93c095b304fc4e08a0b15b202bc56dc34b0e3e2b6aa40ca3b0b6a32eaa2dc2c11709508e414944a97770adc5dd4b85856e2e9a56cc13f141602bc6b689c10e3e2b645c25355898228ea56cc9bd15b148665198be185722802509c5e70c0d185e0fe85528c2b185c09f8bcb0c2a4a7230bcbcb04f6185650986190c2e18542a58bcb0e0e18045f094072aa2132a5f0c3570c32152c13a820f063a561c5f04b118b862aba509cb11027e2704509921897230b0415b942f07122e42509c34b015e284a90ccbcb26aa112c09f887d13822c443839219018602f46b6936b284656148af832f045a515e2f394398c0a162aa1bd42f071227f450d542397964f0290cc13f138207dc588871d015e35b490c53c184f609cc0309552a6ab04fc4e08b11015e0ccc5099355027e2704588833326d64f041c4943ea7830e8c38194232782286aa11c3a30e0627f49e0c29326014daea728a0ca6ab0ccc588813f1382) (ReplayFast.packedGroup 6 0x4246cc82911a7e58140028c5f00a6092414a8c91188e159468240059aa63664002829102120a546488d0527ce00e4b04805b1b52015e2d893d4800b354c6cc82912c0a34fc0848217188a36ec2d4824b000a0a546488d0504e64f9c01c8db1066658243b9877b0eee016c02c80570f0e1dfc3a487911b5220548f2821f1b5a0a0407586030f020b0c05c862d03de059c674478181c64faa075cd530522581407585e1885a172ea0793f685030e9c1d4857105a20b1c6b740eb81c60b0c31493b0800b36646598d53021236ec1258d990522581469f80eb1b5a20543c487870f021dcc68280050ff103ae9f38d53021236ec12585a9188a0e9c1d483ab080e35d469f9605162a2c4c68293d700721fe42b287730ef61dd402d805900ae1e1c3a487351b520a042f080eb01c602e421681ef02ce10a458c40ebaa66278cad0860301d6172c59283410e3e535452d56099a7e0424b02823f0abd581e2169424aabf1664aaf560582120a6c69f5603a2ea4d824e4c1f503f22722adcc71d2b7158061bc8cd8abff082c04a872ea91b0ce44fd54238536159251fc719069252348e4445b8c8e116a3e2c5a12761159604a855f8aca15842af87c50501159610a85d90ee615943c382808bb3176410a433b86760b1c34186a928461e543ce8a3eabfb502406f8e40ab6756cc8d795b4abf705cc1008521036957e6281882eabef07fc06081b69bff37fc70782e91bf557960bd95e4aba3010cae855f58b36174aaf9c6c92be34a9452d55ef95de04a454955ed893a3072af5c6b50b16103c279464f8c9e194496b55e982fa1af41c052db868e4b6aaf3c473099957661e3859f2bb157960bb802aa5474a8c1d9407f80fe162aaf1c1df097d4a362d884be982b05f494646b98a8214f460a46b58d6a1ae42c555e188e61322aefc5eb2bbb02a420c4c058a8214f429d8c1109823012669c01119a5305e2d786870b15305660a8665182d576e2f485eb09d957662f5858aabaf150429e80990bca1032aeac53d0a7e191c22a55d3835648aaae8c0a100554ef62a0853f27791eee3dd95cf8a7a14fc0858456a5c701541f34d458b2e3512945c02f00f544f6a5692e30961413e2fd928a8bef02ac2fb4ffd887e034c8bd8e4180da39027edd13d04753cde79b82ff05d23d9a77ad18922de06ca727d04f20a2100c7274e399da60ba477a4cfb9c723ff467d4e418b7a0fe271cce411c6e0ffc71c4f379e6e0bac7ed537da5760b4293ad29524ea4df297dc16706d64bec9be5501aa0219b43338beaab9b57344c6866b1375573633686671315196632c86550e1d572e343870f0cb212faae4d3f722ee035c8b955c7892a49a2ae2cf231e56107478c55c38b6608e2ae0c64f0c9a1c3aadfc269011d56f6135920cab7704c4099922486cf1e7c1b355b98f62201c9b455b78b32174aa1cc3b703921eb43ab9322a6e317f4a1c40f383f24dc407955b58582473a991c1f32645493692691ceab671c849b446378dea18da762c3512359020675782eb1d8901fe011841880030204000807ea9330d1ca4c5533ab422c8415b89f4a8b719ac3368c02a433516c90c501faa66407c12d824f1f6156c63059276aad355a45a055af8b721c3aad6d30b0ba556aeabc85daab1f16cc1385503aa06563aac2c3972b092abe40e8aae9e433c8486f55a185820ae44f1559787c60ac43129596a26b11d42409134ab334e0c015922500c20ac2ac7cb630cda2e0aac5c9f705822dfa816c23f04a640b2045c015003a022aac4c1f9292d55beab78b4cab0f07e41da558587122f5a415c82b0d8d55e613895778b66174a076c1f901da49741d955718af2555aa7fd4ff2102426c2438f5caa6741b4a998fc4aadf2d0c5a58ad913d155b684084051cc955a65b185c316c132f61cb8719197a4cea209c5f30825492e15f924a9e3b07f478e52778e4649dc1d8555f8b62175aaa8c26b0bb52ae655c82b9159130ce2d0860697672cbc1c58abc961730cc61e8509161523be5d988eeaa9b426484383ff2101544e5fe839915dd42468418eed083e4242a08c2b916454b2e08d92ca8be317c4a0854b3868652caa41c68f2a254a3e309928ea47f1a1c91f52658d624992a2fc68f290550262de945e88d717bca04414f829e11aa999c3a1266510a62a08428a78716649e1546580c6519280fd01f04823f4aa39c5b728e554d62198d3a8b5b18ec2d65533848a406aa8ec34d069e2a929b5c01300360232913c995134211444c4520180c634ea318c1f50c612e6e9b582bf05662e6a84bc06124013fe69138ec89eb73fe47ad9096aa2b53a483b54ffa9fe3d842408f54a9ff12142419084a9df0acc15f8ba6a9d33f1c122901ca9cb0d3c55854e183de531239fc7210e7e52aaa6fc0d302093eee2db82348c6318c48e74bb385660afc5d94e499f763922a6ecb4b06a2298aa6cca6f05722972a69cb1305722caaa62d44f239d50462db9410a95f396c8368251203552861e685c30812443a927c5b50866189a318d24f0c61525ea27925ea92b38042028efaa90341b483284051cb5381e70383ff1c19449e2028401224d51762e485c7184d515e38d87eaa89f493c31a52279fe6107c7fa519fa44e4fda753c48108ea3a9a7ddd4e129de51727bbcb1b05722d822c9c593203139167b88f7d08f63dda475c2591c89))))) (q (q (q (ReplayFast.packedGroup 6 0x10244358077112d1dae01483c3002e0f1c1e4894f12b614042049129221a11f409d8fa08ebf05cc9824717879a1c5a3a6c5170a02269238bc3c3078a445c748863988064422214c8c30e2e05c40b9893913061dac4c384290c0618e2214c42903ea2262214c71703b226244c0876b130e1d340dc8173130607340b280291ffa21bc21e8971081210a4066890526c2537a214c75f08513ff638b816502e6260c29e81d9131226047fe875f0396208c160863493030f141e386090c1610e44b8476b8e9a1c5c0b9898302e224e435581d902ca0f141e384fb03fa1c943b5898d0c06262426d89710872182431292cd057224123b5c38d13011d36060871710de1d343afd0fd11311d360b281f903b23ff40b989830a7a1dac3a680af0ebe4abc160890513120a4c9234ffd878a0f1c06480cb1ff918e64c687330a0a18e421d8970a1fb0f141e481470292248a852c0df22e126061e183c709fa3c2c879841f21f9248e49193a713013ff64b8917112091c5e7fe898d072e00a400b8717130e080409d81b48e2f16142b98ffd0cf62634982898309fa441438b84fd0d4e1b2c7fb884505ea1ecc89c4ffda14a1acc98082931ff942962c2802905aa15cc2c28679131600a400b889902760d2c0da81e903fe08048e1886f130e56e452d4ffd8052005c09d81b89bb74a046ed81b283cb1a041a8936703ca1a6269dd5fd22e51e563ca8ffd1a75281e1c68a068f3f1e7ca3b4ffd9ffa023a1b3c6a906cd34ee3ca80631a76023c1f191590f2a42948e081c0a387470c17d8f6ca387470c7a082e51e61470e17182fd1fc9429672083e322b205543ca83ab29820f8c8ac918f1c82018c8e187952bfa51cc922843d011a011c022936b075607341ba922d1c76333426690a5095548b6a4f915aa42f1c3c2728ed8a0131b6480450a58db21cb2804c6d30e1d34ee9818d3b0562034c0474fb9885a4fda3cac795011d3b6632c846e9d830adc58b4cc3856e2c7a5aac39d24591e563ca8063267e4024a048b550c220d74a2f833d03fa50bc1c38c5b23e20a5c03183f90b7234ec308854b2386040c07d84430c861c3c1bd84bb03cd2d5621f87951d82502403894d91f724cf4a1f94d3075a2d54a4d814119852d562dc868f27711e56031936b267e4024a0480710f2a3b0476c861107f20d742bc945f067a2d5422094d91f72534c0a3868303ea1c7c7ee94850cc20b4c8524b55867a2dec5368b5516521c7c0fa8541019a184c341814702c23f743a983870e7a1dc48f881650d4251f276cc43d087e23ba3cad40900e23b0458f8b2314ba10f438f835103ea18441ae945f16261a0c0a3948502c23f743a9879505ca52ca760ced91d8130660bc8c18a05b07c427f92149f7350445bf4ed98b62485a760d4091d823b647dc4fb7a05a51b4b054ed980c610b41fc8577267e105a760d40901fe3b0476c841f1f6d3b6603193469d833b0411f960e9d833b6412b8ec09ba3108c20f8dd0ac2f14442858b64ac2b13942554f378c32480258acf371629584e47682b911b5179e2f385e90e1d541642c82b711b5027604e9504a79f15b49e744c78b2e131aa46c2bf2919292615e8a48a93f0c8ca4f4a57a99604bc52b49cb939629bab08c5e70bda495aac5d3032ace562a631c56f18c527764ee82b715ad562e8bb82ac93970af44e5548d937e0b0453744c78082131a523d58b057e0af45234a3394660af45b05037a60645da06bc3ab01ae02a40f35035a91a2702808c2b3057a28027dbd0111f6e092c801501184ae08fc81a4fb99f72095c11f90369f7340441258fb8ac1f092c76a4a09857e0acc15e8a08ac1b03540678416ac1740b47d9824b1fdd40b612b902cac131944aec56058c3604fa1fed40922b249148c783fcab431b74ace54d581a60ac2a67c68f299d521e83082e71ec12c5658a90048d771aec1c253eb8be6138420c53e7885a39029ebc0a5086210529d1c5790ae2174a209c4e108254ba6968842d22ca003c0088ccf07f14b8639883e8a583109c1f44f6585d20bec17f8f649edb3db417382f921593db67c582e11ed949be882848721e5497692e80ee8ea307b405b8750831f059c1c9818e837f14240df43038606463a8f2c56f0afe19ea8c0c25d290d402e15f82c113f1399e294844c9c8b12a400245df8b32177a6ddc1ad274536b614d8df69b5315fc2374d998f1657022a3c54725810b5e95d82d69adf11cc04894fe9aa715c430347e78582525a1b2c16706c907060aa868f231e0cc4112835c81eb09b45e582b081df03bc0e080f48c6f1c6c3d687af105a204431b869c8ed3051c3b4448ba486122c3f3880089b713ec204924325c2136a1b4c6ef06d134fe1758fd49a3b1c54937474380a6163c2028742872315b42bc867a86770e4419d4d058482090c72d48eb91d6406a674ce671c89332680593a699870d741974cb382be32460fa92e898fb17ac20c4c5f9a3a31f2623c701097d31162be85750ba52c5679b90b705ce3e5a4f1c5970b22435a2c9c58f0b251e261a68ab48bab15f42ba85d48f03160c2ba86068e6716042b986068c5b15dc2b785d285031c7c0a491812a15088696781b0843f1ccc11040eb8042004409a40598b521732002cd05000a0e9c1d580591a7e17b4146802119860e9c1d482ce80b334141c3827d052e02bc66440059aa6) (ReplayFast.packedGroup 6 0x152444081f30fa625f47fe8917056e185c4d6843b136a25ac92f80770f621d3c3da47d381ce1a7430b89ac8d3b039c2a488811152153c31589a3003e005c1e283c70a5213044cb896b011201dc1f08e971d291526073869d135a152430bd141286915260738549136a1a744d68617122e49243ad454981ce1a744d68617122e22a40fb854f0b0a00a42a482bf11e24504a1783870eb60a14907933d28351d6e073838912911a76073854f0c56268c1e183c5078e14a4220843d09824b244b5897d132e10241f09107125e447407f84231e35185e073854f0c56268c39286170ffe1f4c2a482b9136a10fc95f897c8a931c9430b828f90161ecc8a091ac82bb05a427f884881cf153c301828f078a0f242a493a701ce057421583c507924e9c38e83c30c2e200c41685890cc212ac093869d11222294a5c88948d3b07f41e283c9274e1c74a1d8141028e12fc484867f1799162634c869b0d0624222bdc1f728750a3e96483c5079215249d380e702ba153c2c485850052007c2b9857b09ee14bc9fa844d2c363ff4a29823b05a605040eb869d03ae3ff40129433051e392413a936d11ba22c234ec58500520b4c30493f51ffa13dc00f801700e2023409f86e30e7e47e421588a515ce52422a4c4cb01cf153c30185810af6039c2a785730b0a14a4260889d12b218ac4c789952592170c34e801f0786005c1e38089087a03fc4b98409225a1524887469d8a9e14a42608959259218ac4c783c3078e1a7421e8973081224bc74f8401221d1a761e3887321fa01dc74f415d81ce153c1e283c9223e264c9d3892b11420d0c30192cd1352243c3f788cd02ba1d6c419869d0b86257a0aec8a103d60f141e493a71256051c094815c8fdf24ac315899d0a7a447c2c2802905a64ccc4a086ab058e1bdc3cd94b28ea707f41a48b108e7b1c7465a462b8a4648b20f2c1ff0182537a073c0e70d02153c44a8603114a170c8a0941f0c1a182c4478ffd112d039e2a7860303ea1c7c0a4834b0d0214fc256854f07860f2426592c90e524d1c294855b01ce1984255812724a6331c140838707121d4c3ab86e50f5a1a8435983b70ee218ac4a240e78e3e0d2cac181f502921a0429f83c3078a0f1c0f2934f1bde52144198829106a049c03887ef0f66481c1db83b3070e0e2407388d12ab6232420195630802134488740e7836a05940b8873d01ce238c4314837878a0f24340961c8a9f214c4dd88ad069651b42c285730cea00a41e183c90e3e551c0fa88d90a9e12ac0939253198e0e1c1c48757129a1eb40b883b72bee221416082b7057a26e448d88f52c0a2eec14288370e020ab416991492541153e0fa834b28da13dc29589b12862153c4018757105a057417e8c82859b0b347b94853a28216142b9867510a622a438c924090a716142b986750e26199c1cb88c50d022b649a78d0110a620d43d9913911424c162208732918b16142b985810af6231444e84c129d62282462c3970cce1c4c1e183c91a02551c0fa86ef118a57cc98284f70956049c28294d6a4834cec3d687b10eae201caa388d52a9e4c144d689a309fa4902aa3c0290786005c1e48181101a04d4aa3554f88e60f0c1e495fd0956130409389970292331aa3ec1f72a9d23767fe843f11b94c16292875ea23f0f141e486810d064c1274bc3c507923a642688e96a1fb16142b98581078615ec1e283c9113a265c4398995131e01dc2e190fd2ac524be1e183c5078e447a490c3c5079224849d38972909307c4921880b0a760f141e488490ed20524a3e892ea8db0f141e48149028e51b2641c71d078a0f2434c8c832c3b1a0ca364909925a170c48f48f7878a0f2447b93a7121123161e283c90d021a0c46254d7878a0f246f794d729e7263c9d389268f4353cc3d047e78c161f9ab0dc3c5078e5866221844d2c1f035421c49778e3203ca487c60b0c1a25dc7fe890eac1710ec30355fd931614ac46a53c1883e43fa990c39927824c82658c0b719610a0e04b85e5050556e685f8ef7083e42da0eec1dd0e1d534e0b8837c88bb14fc29e845c8acb00e42b254c181a60a14410933d0555527e2cb8214a9371834305897d1ffa245a151c5ab054551f69d38996a8db24cc9d38998a03f3edc80f541183fe00a400b94110a5e030409d8b54a8230e840b895f69173236419d88b8a68f147c916533d844a0b4a7b6c2d326653d967b28f6ca60b24ac9d38992a60310244b852cda59a26b439089b4a59b1c6c38e89a8a55f0cec49548c591724e9c4625247878e0f2498284ed03b21c0c8b94e399c723caa82fd05f21360ba47e8522d878e0f249fd51c1852245ca42bc857117d45c67958eab01d2426a0c7c0b7031d44061e183c92202440c23a90f4a24314843af50fd89a23a927fec625078a0f1c06f84389f570f0c1e490d521ca11ec8754f9983ae073c0da4e2587860f2471291111f2711fc7c94e25878a0f2471283ff224211f47cc4e25a26211f47d5489fa1d2101473d48898a1614044ce48579112007c1e1801710ae022444f4981885200a400f83c3002e110444c8857117e02244448137113f01dc44f89811d2211f4713498188f211d470f489f87860f247128ea309063a3a44cc441003e005c044875f088210ec3b583cd113221dc44f86030e99227e1e18e9100ee227a44cc3cd07860f1c2808e91221a)) (q (ReplayFast.packedGroup 6 0x446420f95c5052a0e348a24453878a0f249d38163051e039c06385310e6610ec229898f08822b6443b44538a2e1994389845312e64a543f9883b2a11114e28b86a92bf210ae3f9883b0d89102e0f99258862b1aa40fe8a0682c7031c1e283c902c64e9c4cc816111b20a3c073898d03220c544d2882f08a21fdc3f6936711590c5606380e7131a058446c8191078a0f240b193a713320a3c89089b10e3a1534401882d115a07f438e83510ed9064627b875f0e99058e0b080c711b2039c4c6829d136244843a680c702c2236414e89b12242269414780e702c624cc18a897f03220e1c41b840b137215544c0440b8e361fd218ac53d106e3ff421d891b137210ac38d86f70eba22b421e946d068625bc9918884853b152c28d4191818e24cc0b088d9051e0644890875f136213dc38e854d10161ecc18a4191818e24cc0b088d901ce263414789a5053a26c428089a50e3e064448d840b0857184c306897f087626e2205c53d02c61e920c8c8371ffa25fc1a081910f520ecc0fc888508821fd44dc429d818e2694499828f01ce263427c829d0ffe1e749894315868244e214ec71d0a99058e1e383c90d421aac9f789a482c30a741c986a9018e060407381610a6e06342c285730ce60a3c012801702c6260c18a835b0772031465584410eca26244218d1c87730f1c3998f1f08764c021adc0b70e6611044374315853a0e4c147871301ce15444c341638e260f0c1e383c90cca44bc89991190d92107c23e816310850a76063818101ce058429b80e7131a060401483c3002e04dc45694a912dd063628e851913190586063838b02c206340128017030203142c2857301ce19cc147858107860f1c2ee85df0e3e0c5405b829d248e0a447858f07083a3c2218ac18110de219c28c869c853b0f0c05b9285177252dc482418d8aaa146a0b0c51b260a031e06393470a35031e414851b018e141c0b0818d043e111c7fe92c90a0e0a3c073831506b621bc482829d13110d6e00f801702b90c564b388ff10ce0a7638d8750843f0a3c07383c3087a4b244a7897b12e2170c1e69572831b058441480c70a0e146c073842708124b241e183c5078e1554886911d225a0ffc3b5895282c3031c414851b004a005c0c08441018a10ec28380e707860f241c58161031a087c435894f12e602dc1e684511e25087e2838409252a1fec3b3921d024e155421541618a0e05ac4b8927510dd031e41480e7018e13dc28084290746230a063c51b018e039c461852d074610a2063c28f0e3e20a40b586ab0a36007c00b83c507921e9c29680c7043e1fec41a8661252a20bc26c814110924e9c257829d0f5a1d5c0b0843d0876022496485890e2e11fc663889482c30a3c38f80e707860f143b5889712420f340fa81610c72509a14ec28f0e3e039c14e876b112e24840fa94b914b625ec1c38980853b0a3c38f801f002e0a7210fc28f0e3e039c00f8017078a0f243d984c910a64e9c0a084af043e0a767fe843d087621f404492c9076e1c5c0fa8894843f0a3c1e283c901ce13249d384af095a1d743d9879b0e3e14f41dc83c3078e1dac1e6854f221a444488490d5109e225c490840b08a60d6c0fa816122c21da418a823d076e015414e85ab043d214e3ae87b30f360a3c38f853d01ce0ee41e183c5078e0f2426484ad274e12fc257870708721dac1e6854f221a444488490d5109e225c490840b08a60d6c0fa8315028e1da411e83b70b56016c8b0829d043d031e414816b0a36077c06386618a3614b4147871f10520f141e487fb106a20bc42493a7097e12bc33f86990cc20d5c7d5484990922562063c52d0a7a031c14780e707860f141e484c9274e12bc42983cd06ae4352429c895123e07d43b44849851e039c1e183c9079a153c888845112e610ec91392c90b86445a3d3c8290a36039c3d34833879a22fa3d3c029002e04dc2aa842b0812230421e885688570f0c1e383c9221a44a423e8fa0831b0e2c0f7828f0e3e05ac1e283c9274e10ac1d987b10eca1e9c0c692950256225a3f7c28f01ce0f141e487ee8feb182c3fa48298c06268407389830a360d7c14783c307921554964895b10660f342e188292226445c149829508ee11e482891012236545c1b08d1b216920ce4d080e713060a3c1e183c72592256c1e685c3221e108488b48299342039c4c1828f07864b244ad83cd0b863c5a3f7c6810d06248a3e9c60b0c1a24847fe88f68eb70f141e486810d0653ca30bc3c7079213d49f984ec851f0a3c28dc0e709990a3e1478441051e10ec4be80e7131625ac28d91210c56268a28dc0e7131625ac44080250786005c46a80c5016e1554a5b428f81ce262c2c2857312d64b2430b867313760a3c4d1912111aa146c2aa869d80520f0c00b83c52aca04dc712428f81ce25ac4c5828f12fa18ae2aa854e8c2f4d1c4d1828f12fa15549a389a312d6039c4c5854f87860f1c2808409079a44322a4ce911d320ffc754428fa59225ac073898b003e005c21e850102bb02242aa871681cf039c2a488811152153c31589a30c2e1d6c34e89ad0e4a1f4c4be80cb26d20a3c48b879902ba23523e9c0e70d3a26b439288a90a9222040f98ffd122e154c147c0e70a92220415b869d051e26b234ec54f01ce22a42a4888103e61a744be86031ffa26d450591412936531230bc0e71152) (ReplayFast.packedGroup 6 0xb0439195870f5e204410788db29d218ca28dc3a306d113e61098211070e483c1c488f886d3030430a431386d20c4a214c17d0851136646d88ed11c222bc1c5927e89ab080429581b2895f1b3c37386cc892f12cc1f144898c7a190cae0447f97fa2bbc2848bf288a3165c2c78fd28857451c83c44298426084435e838487932a7430a43c7941254ca1e2c397072a2c0a1e1c1550d1e51c21d7ca3305820afc4f643a1937a0eba1b6d48d13950a762cc8606851f0a3c740840321e90a3e20083ff1d11087e20190ce83232c5424b8ce2831b07fc3ea41639e060ffc77e41618e4a3c720aece7507fe39f209ec401080a4372073c5550bb9031e68288ea80531c0c3724025880a414a00fc6a50d4615aa00bc16101ce00940b18025002e0584063828f01ce16142b983c70792007c33980290a62305430b8941129a1a8438e866508fd007e301801e80530f0c1e383c9221a44a423d912e804b005c0b080e70b0a15cc0c680290cf20092014c3c3078e0f242aa910d08f644a2012c3c70aaa44ba00bc01f02c2031c14780e70b0a15cc0128017078e0f2428d818d005230549a391210ce62534332815d08820312014c51b031a007c21d8161051e039c2c28573005219cc09e866502ba009400b855508822264062415d878615540ae413d934a10244bf4029818e007c28d843b027a1554014413d927a102449b4029803e11040c6816101ce00a401283c3002e2264062836d03221b7c09e815d08f63e4a0c8c01f0d661cac25786e4831b007c0b080c701ce13dc2808519031a2604916893d074223220b1c4f7111248b40c6415da232107c795401f82c2031c14780e7078a0f1c1e48163128a30544d0853d0a02007c96689a90322489c9d3892d0d0615343ff815d09aa1dc4304961a82bb05840b1801f07920f1c0638945182a039c0c89227134214040ae83c5274e087c2c28029078644347b685308323058c00f89a9259a05841e483c7018e251460a89a10a020a3c335854d10061fa4244815d879a259a00fc163053a25ec0c8816107920f1c0638945182a2684280801f002e259c964815c853b058c1e483c7018e251460a89a102c218ac4b3421f82c2058c073829d1352234401483c3002e04dc452952f12cd0646213816102c60f241e380c7128a30544d08501043d06360c68517032223621dcd0e11e010db61e183c7079244a4888841f1e49058e0b080c701ce16142b9816308521ccc1b6922d127a140433c84d886db13dc214816302c2031c14783c307921b747ad842b08a214b41b6894107720d046dc445181ce00a400b81368857039c01480170792151409b442982c610ac22887330dba1ccc228830707920f1c60a816101ce16141e18f5b085214cc8ab93328853039c0148017085111461e483c7182a058407385850ae61144339874d09b111460b080e70b0a15cc33c86b307920f1c60a84d911121ca41cf86e488570f241e38c1502c605842b98581085612bc30386b3073e11443728729111213661e183c92136425423d908088a30f0c0b083c91eb60f1c60a80e70052005c09e836d851e1a040b083c3078e0f2429681ab06da114483f908d083e3ba21b6c36d133912be07385850ae619e2215c0e70b0a15cc33c87330d661f4c1e483c7182a058c0b080e700520f0c00b83c51eb60e7c25793a7131e140439f842b132512be3e98029002e249c280873f125610ae39486e5085314b409b43b9878a0f2449d93a712390db61a4836c86b71c0437241638a361ccc063934702c624f40b080c7051e0f0c1e382b911f63ff49648935294224da0b1c163258e0a4c8c5416385720b040b1835b10ba3ff4223435ba68e10f40b0828f01ce0f0c1e385550ed64b241e685c3062b445c78b8421221d058e1cf86b30e52039c2c2857302c619e43724163873e0a4c9078025002e03140b0828f01ce161401483c3079236040b1941b027a0b4c18b834919d1058e15c80290786005c45a88ff026e54bc4474161818e0a3c07387ef127205844c6816313121c6c14e8987073e1acc2c28029062a0b0415f82b910de2394a608904862b0f241e38c1513060c54461850706b6182430692b512090d6e2aa853d078e0f24847909509aa206218ac3150f32241218ac3a1030210a4296898709ee15348e5941110dd058e07381610c0626320b0c163062a15540b0431582c6039c06389390d820f241e38c15130614140128017030214dc1ad83b9260a03120b1c0e7018e24e414787130d820f241e38c15130614144c3853102c21cf4400880f07321e320b0c5850ae6039c360867307920f1c0638939182a260c28295cd0855031e0b1831501ce058446184af2242260c28287ef051e1c4c35480c72b9a1b14420882d06921a62257c31501ce0a3c0b18713018e5734257445388a64b0a257c9870a221aa423fc6c508a74734421442b87860f1c89791190852107c14a95c4862b10ac2298163051e0c54957442b851e031c0b0816308a622e4890847f0a2e199438986a90d021a0c3ad816b085511fe28b87132a12210441684af2a35114e0b18517051e19940b085850ae6039c06386730786114c23f875f1066446223fc555078a0f249d380e7098510ae23f842b0dd511fe2b985810812582c490445382c6145c14786650b0a15cc07380c70ce60f0c1e38453225e))) (q (q (ReplayFast.packedGroup 6 0x5c967480d802e4a423ffc017209d1fee00b8bbc8fef005c96a47f5802e51ba3f9c01725a51fbe00b95908fd3005c56f461d802e18723f3c017215d1f4e00b92f88f4f005c9b947a5802e4de230fc0170c3d1e6e00b92ec8f33005c944476d802e48a23b5c01724151d9e00b88468ebf005c425475d802e207a3adc017237d1abe00b86ae8e9b005c8af4153802e054a33ec0170cf900ae00b802a8b17005c2c543138f5a1ea43cb879d062502060408ed68e7f34fc7e1473d837e15cc1d188ba83ab04240ea81e683bb076c0ee44538e32114a1e4c1f9079116162c296128e670e7c95a4717870e470a385c1091b311bae11f8d048d9f01046a246cd8b36547a1b1c3631c951b260388d2a8d331c7c34c44fd88c213f2362c041293d164e2cb85928d5712849db46a583fa2722351c1f92b691a7e00b829900fe489234ec1f124291a661a895828cc307d496d462b86922ab230bc71f297118561a5953c8c130d1c406439b873654a22c4c25d233513f62bc952286d30d44a35436384b250da19fc33f270d0a7e1a59454849b031c7d88fc5049a38ba0dfc4fd06d206fc10cc07f056e2ed403f41bf84220a5c0df807f041e40ec80e829f0b1221eca4b821903020d8a2c4c0af0b121c8c38f89b28b1301fc94281bf837e0da61b48218837f13f40df43c9856e0eda0dfc1bf04260844907807f071221844a182b703f21834a2791cf0692251a1bfc01d041e00543854337810e392210cc3c906fe0cdc10c437f879213641bf4337866e0f2403f84fd119e0ae41738fc68793084c10881bf241e0cdc1c488ba866f0cdc1e444d9804e005409a4337866e13f46224337866e13f40df82130422483c03f829909b2185410780ff04e90cde1ca84fd0b0a08f42ba820f0afa0cda2c2c2b300fd15ae30682b9292d13f630181be89f3533c265430d89f2145418644f9918e13f4465430d8a12266a0e5c7a90f1e1ec406481f923de0c340e5430b8e32561c9588854837f06fc185844b0afa4f52185c027002a0c2c27c88d7072a04d4455812906fd13e630a807f09f203044a5888307120adc2b5853720f10c2e1cb86150616060438c83330ad6161435486c7108a1ecc1b191c88b0b185406084f9015e01fc94288608ad7086403f8213041e08442b5430b86660e5c1858219042201fc109820f081215ae8a382e91f820a6c7da44098e3221321bfc07f041e08447a98f4b05363d12185c39700fe161c2ba820f042219d418588d286c707e40fa88510182221a185c66720f240cc14d904c843301fc109820f0422410482d829b204906fe0df807f0b06083c10c82b30616185406094010bbe5452185c2190f02083c1bf4219837e01fc14c8213041e084447988e104321c642b5950510b240746a8903b20b603240fc8409053e0d8c3d887a903964e240a0830b0cfe0cc446f456b8c2a02bc38c80c1115e07bc9b1437f8116190472443378bae545210cc8f3071a23820dfc1bf11e615ac498821304220df40b888d700fe0864159820f072a40720dfc39700fe0dfc19b8219037d0dfe109821106fa05c41bf86a10ad610a403f892511be22dc15981ef0a124a9a19bc20f0ad606fc19b8353205106fe109821106fa05c421488e7115e1c640f781be8ad7084c107821106fe0df438094b48a9f175472440238046160c20b84fb0a2614444cf88cf24ca26da2a6c21304224ff228dc60b29c1142e0fc87e688130e34ac3407f80fe0d8634f820f260608448be84468317008c2c1801508764e7420b85dc80ff084403f88b303de0d840c589190e320e6414b81bf015e242c214936311f106fe1088297015e06fa1b0c07f0316246445983a50a9e10a4485418b8c06062a03fc18b00fe0d84486843b120223f420483a31232145c28d89030f5a13043f68915111a52c448344098b06062c1b0890d004601fc27b843b082e180c48c85170a0a240c48581732bf6124c277436180fe062c2888603123101fe27c88f900fe0e1c1d189190d52146c3d5880f23d2245203fc4f911f2062c1b4885b03f201fc48687252486200440786032586246203fc0170b0e15d42c1857d002a0d84295852d0a42240c8b38919121601fc1c688fd079a43c421d840912010d8647e80e3042600741088015111a022403b8e531d0e0d84736418b83161e042b988f90ad622cc1d1854d0a1615341c485850a5a50c44864585842616068828ff705d242aa285c18b0f0215ac45983a30a16240c27b89110b0e009c2ba80150b0a24343948581098248840939165261116163c0856b11660e8c27b891103fa13ec48581732bee56cc42d45818982245444688fd120e170c140450b8a161404486890b0e5248822b5c56b025222322b5c7810ae615ac47c4573842608441cf920e8ad70e540f789110e4615341d987b10eca4874289890d072a07bc48887230a9a0ecc3d88765243a059ca968181004e15d40118583002a02dc211842110b610f420b9165026a3e3a2a8c6b10dc9153e0b48509264222322a6c3471119062e0c585378b0e15d433a451ba676223227cc21304220e74a69418b8dbe146c45982130422483c47c8167122213e43918297015e22340f78129031646e43d593388a37244427c87230746146c42d82c12b0e1ec43d7874f102214dc160820f04220a5c0578633299203ba29bc91110b6) (ReplayFast.packedGroup 6 0xe948f844f38e0a13ca45ac2ff290d22ce9ba8d0c91630adc51148af8236079a456c9ff056627a2455cf9f05fe4032454c86905a513a627481dc914f1ad4279417f8d6205fa452c2f905f63d82451cec71fda061479948a18b324ec244ec14d0249226e010817b230e13d244cd1a3235e3b12427cf65109e3cd2287c12d068e1c941ca850e9113222412a82571d5901a6034806503cd225e2c69162912b0dd40f34893a8e634eca044891832a079a447c04510a92236446888f1f5212047c8488f88ea11dc7cb488da3be3eb2445c0a703cd22267ea909d04ba39a2443c417082a17cc27848858eba0a723c5c1e710322152035c78b00d516d63c585b490af1e2c42b44898f161222441c78b26f9035e3c580d6813b1e2c04e45e78f16179a440c78b242d21fe3c58ed890fb1e2c804487b8f164bba16bc78b05ad21e63c5960290ef1e2cae548758f163332439c78b2b5919663c5865890e31e2c7ed486f8f164e12436c78b261521a63c592ba90cb1e2c99b411d8f1604723cdc78b0f3521863c591c490bf1e2c8fe483f8f1620fa3afc78b0ebd21663c591a890ab1e2c8bc48518f1645d2387c78b0e1d079e3c581e690930ccc69393f920611ed638995068f1b3a7474684231c111e0e3c5865928591dc63c5819522f11d4e3c5806b07f119562bc86550662539c936473d8af215c42eb46838eea1cd49f446138496101462588268bab12742984583801e4bfa2bdc49f26c115d61a294dc8ae7011409a454f8b66175a20dce57083515362e185c7159508660fa82188a8705242bd453796fa199c5bd43eb88de194435686e486ff0e9c2a187290d6616d219bc3d707aa003c8c842b58a2236e20e5c4e12c2907161a58a0281170d243338408804f1c6428e80b70cc1008e139808e803b00743208026803b007404580270046083c724843b11d200741078e4910b206fc1c382b524b5021e03f8213041e0fac043829b1f6640bc1749022803b07141ab801d002a0dfa0e2c20f0426533c19b81bf070e007400a808904ea17040e2889312d248244aa41c5839606fc1c381c510fe21449048870838b06fc1c381c500ee229c44d81f92405071603f82b703890cde00e801506660dfa186c2ff1ec508660a49252810f084c108903f1f7e0ba48254027803a083c00a8027061a21642ea8336804f021c45389b3043201fc06481cb068e1c8c1f5835d047a009c07944d3a99e0d5a043c30d0432072c1ae808706960faa043c01d041e0054043854f111510a67618edf05d23bba013c1bf0426009c2ba801508523f547e182eb1e5e04d40d481ad1d863f4426984231f91134e0df8583074630ca214c0770852521c09d8473098e128c842442980ee0ba417f8f4f027611cc263916520b9071610981c487d7084c1d0d06f1f8a0ba482c437f81125502186c5750afa174c1bf430b8a1221220e5c1bf0b0e475a0e2ce2f263a39620c7c1ed0a3a063a0b4c5131961008e03f8169038a008a0b4c169004606fc42a81cb0746220a0e5c629043201fc306944f267621420e2c2bb0c1a06fc1c3958883173d847a782e91e5d05a601181bf070e49fc03f4023837e0e1c03f818b038a008c0b481cb127e232c214857303da266c4d786a7056e0c3495341cb839606fc1c3807f056e48120e5c1bf070e01fc45d873d0852235c18682b7242505a601181c50316215443c8861085221d427f8169037e0e1c2b988830e4a50c48c982f72059008e1af81c5037e0e943018022838b07140c581bf070e072c92d8878839706fc0e5830b074626ba0e5c1cb074206fc1c3851124250e860df838700fe084c107897512521c64a67958713221ec43eb928f07c225720e5c1bf070e01fc18589750e32150430995870f621ea43d587d7101e4af41d0893f0a9a10a4350899b0ee21e3426981ca87434e2434189aa86174a7c0df41c5831601fc15b81bf0426083c43c839d0746218444186a9038a217ca67887110fe199c3a941c5837e0e1c03f8335058e071489c40238316269c0df83870432008c909418b831614dc1d08219136e233c0df8387074a10a438c830b133e1eac353850923f50e8629b89790316233c0df839f128608640b3887b119e07b403f8613037e0e1c45183470742348c3d8874f0fae0fac3da928f0292051c03a80770f0514de301818b0a6d0ad603f8299056a541229bc5870aea19d4109801d0aea15f400a84d9153a45941fc8b1519da155429b8ce307fe21944b688bd0a3a02dc71c45378b06177a0c5c07f053206fc00e85750b06083c2be8015074614dc223886f10d245941fc886510da06b40d485df03164c6472482752a0921b61098b1519da0f341f0886d098221c2437c07f037e0adc14a937f031521ae0df83a30f01219e2cf954480d701ac6994863816e46d242ec7150cce0d2436392a51c21216e0be92aa90af1e6c0d94853903206ca427cffb05d63f62426c0dd0055212e06180bd02a521260b4921118e251da037c57d0b6616c4037802a908f0dcc1d2437b8d6a0dec0bf484586063904a2f4843874606e23c1c783054521062d9826d0bad16d62da95ae8f9316ac02d829b07da1f2413f430f86920c3a00bc017260d20ee00b95d0906f005c9b84835802e57aa35ac0170d6920ce00b8c16905f005caf24221802e0882414c0172b31207e00b95ba9033)) (q (ReplayFast.packedGroup 6 0xe9c0438297020603ec31e864312920dd484f40878c020d5c3439249271a0e9c1ce843f020603ec31e86432726252404389ad12b20dcc0ba817d03ba15cc29a891492b318041d381e712b223f42df891c935b0e9c03189ac934b2af4a528b468d0f0d5c34380c1134a0cf44d98c03166d269607f86878bf61a1c1ab89b3134a0e1c57482972b360794067828c8d0f0cf434349a5867a50d459b46878c020d5c4d283a50d0e487c8ff857905a219d484f4687934a0e940df8687002247c24d2cc71271a269403091ff24aa47d42bc85bb189531c61ab921f203e2cdc99f94a323e1312e14886431296502a612d469295d1a1e9c6863d011a132c266806313521ffc343846128c9305e4d7891b0d421e7a52fc335068e297a601cae928692fee28c851d18492cde5948b7d16f60cec59b4be182ea1e6246ed51311b92b7656e8af297a30e5c3cf48dd97fa11fc3cf478d88421e32271c8dd09c607723cfc71925450dae5fe8aef0f3e0daa5e6c7f5150d2f1638c8e2323910dae577836b17a12f0e38986670d2d243e4878bfc977f1ad432f4bbd841e392447444e389c614d25ddc65909d923fe5749430905f20bc015853511fd0476042867d02a6047425f4add95c22bd419d8adc950f029c146491f950e247c90d888c97730ddc14b4bb5823a21fa5c2c0051ba231da3b6c225243d151e2ff87270eda1abc2a34b158d0e11840f084be9623227c86a4b0b87fe43a256fc10301f6079a4c3c727042e042410789869237246c38741fd83fa28fa39fc1270e7d2b560fa8a3f872e28fa562c5cd25721b12556c0c71f8a38cc1248fb28dd733ec45782f9051d031e06386eb04aa094c7234a9d9a9a08fc67e4a998996133424993a6950b0dc443a494b82e6252a541c1472939295e0f783b69297076c0ee817112950ec638f83b09467085c11a8a238212217a504c7190d8e4a9499d4a07883e41d2501c4ad099527fe0df81b70372011440c49cb905e13ba279c1db09e527267fb8e8704ba440a4ddc4fb0a262b124d7c511135d05ee0e593c482f305ec0bc86be93730ea43a6802b03ce047c19849b7905e57721cdcabd14c62d341cd8b46936b2dc42838ac6936721249ae49b19b3219ca4d7c51d158d26b64848373118d26ae343885893531a2c2df49a782920da24d2c61b212d268e9fb85dc93431b8c2ee499f9f924214174905c92a70e9c0f3486f809221ba1e1c3c309950dd61d3837512a5168e2d19164933b0064119499ba4b62df2463c06b118e079a4ccc35d11d522561d48894932f0d24538489582aa22548c74995a0ee3974202907093273f1c83b825d1cb926468c79154931f42648358695213526360028c57080a358a4c3c22d130d262e7a982ff20f12626320827a86832f0c54b83411505261e2fc85ff0d5e24d223fd34908fd260e19d8a8493031e9ca02497f8d1a0cb24bec5e90d7d25ee4e88077157925e64fb8077169525d6992917a92e7121474849718d1a0cc2486cd99121925a64b4827092df2e1429a496d923a0e124b5c0a1087106f66768b15037a510c6768b15080206f24b4c5b310e1259e152827090b30e9c38786b790b21ada4afc4cb28be45524aecde9083a375a4adc58326312566387810311fa079a4aac5230271254e0f3894f823622a24a6c6bd28c1252e2f386be8cf7167c244867a92933664997433993ca0ce44df41578032055a4a3c5931629251632c91f6921f2f444878bbe83c7074c0f181049287532c52b8aa292834d24585493fa6922b5428e8bb6927b01a4119493b83fe06ca49cc85f10e124de08080f903cd24d6346870e92671c041b8832c92633fc47eb82eb1e65248e4918e07080a2f82497c5390a6a123460a492d8ab21c3a495c6430e1d24a65668a73170654e45be492783e207b44f949258e1e217c3468238922f245c76549239e223c5c2018e049243120c446491f911a121c543491d8bd21ade35b858a92332ff448c8c029237151c345858a92332a6414f8bc4922f3b341ff8ed4922b133425584b509952446a1a8a44921f0cec5fd44bd8992156c25e81e6921b196425544678d6a119a485c11d23ed24262da83f8915f22bc7ca8e2908023e6a457c8af080a0ffc71048af9c3e100c7c6468d8d1a1a242c545f38be61c3a3f4c7e9115d04962318124920f3fa47f783ff1fd5241658a81bd080a338a481c5ed0b15055e0108156920304b40af48ff823a12aa47ec4bd099523ee25e870e91f31b5436d870e91ef196c35f48cf9e1a233c78348f5a31e132a479ce71218a100486348f19c023bec2008efc91d7517c26548e787ee501c25d91a103cd239633e87a70159009672788e5004a3942472c3ff0802395246ac46323090a3e14788d521dd2386a4a8f0291bf1b94380875b8b7e1aba35cc6b9180906960d2875a864b085c0848869064a179c2c548dd8a6a14e435a94f491b74124822841d208d236610b810903ce1d3443848d783b207440da419b834a066c0f34449a48a1122366c7030d9a1b9246ad0f9080a3a0a469d0cd05fe3dba468c1171151233e2028e02919b095c12a8e8891931b5c6cc48c789760fda462c3172791230e17b8ffa9183217c11d48b5822e00aa39fc8b50e7d22fe3058cc4917b0bcc17b8fd4917702a40f344f1905e13c2276c6b509d91fa605387e891730cbc2d785d2916f) (q (ReplayFast.packedGroup 6 0x298452646758c3a10e2157c08f06ba4cfc157843d0aaa0ee61a293f7059b43841dc88ff083a3bfa157c3590f2a023c1ae84cb112a0d1460b85db0886255448382af0cea4e347db94d9059a0be40948cb107462ae2166c2cd1ef519d69229303214a47fc2fb868b2696148ca9884be855f0d7460b85db06b21e541a2808f12aa241c22184cb112a01c439682af271a3edc59482f915050abe98190a5055e47fc41f856d0af219d40e54895820603ec1d4918f02aa4e9c44a865d15be51e414b4955982e110c1a284cb020603ec1ac87951736491498190a504fa0a1444a85f723fe4d2c34584bf03ae381c4aa836a9c0f149449d4895912a0c0a530ca61272229ca69dcf3b20260bac7ef4cf184ae131a1acd33f06b24dac1ae8573011e040c022808d068a35347708861033241ac211939f20c92ed62748bb489c7138c56f45f38732496a267c87d0bb90d661ac92eb06b2023c266843d27ee33c21acc4cf1a6e133c69d936b2b520d641a285f29a77133c24e808f1a7617724d6d5a90ca6254e08f811b12a60b42267d39f099e0d6445ec8bd1359133e0478d3b099e2fec17f8d1c9a77333c63e8d3b27ed17be2f784189c0b3f1c263907099e30d741a28b36990751446788c828be73f147a882e720b117be2f785f29c073d5c84582fd20e537be23984c69b73318cace48bd917a3cbc17a8f609b030bf47ea4d638dbe56724cbc1ff16a90abe8ff82af107e0a148e8492992524e9a39fc73f1fa50d161a28347132d354e9bb82969a8b0a6c2b2498b93163f1a39fcf5f05fe42720c5c73f031523fe8708efa887f4c0c9fa436b91fe10fc1b54d3f8a262bd22ebc5d7053933c6a288cf1090644da69dc43d29c5333e2168ccf280d34ce9a58138926b0ea449a4d1d9d863f2420f8fcc95af562c68e4ab995ae0afc55c4cc5808233123c4d415069e1e222ebc5770ade175a47fc8ff06d534aea778f7697f305845fc4d2782e22a1a691c0632a6934762fb95e91a19346e2aa83c2965323bc392923529b1119623284ec950750d45948b7d150629b2682c2b9164934062d084a307b533b6599838d16c933a62f6959c8b0b0d842c24ce38f3e30f2587c5ed05392b8e571838d160517263f093968a9b153458785c91591333630f82b0998b00ec7614cb58d6647c2658d0c721960ffc8624caba48a110a56bcab905662b5a641d11b090a445a638d1d114450abe9c78061271a034c1574c4b8d1a1e9261fc57f1aa5305e043808e98070c5c434898297f74214849841f1ddd2ef65de8bfb200210847654bfb883a107c7694bbd9d9e3ffc211900e966f41a4770841f20c92ace0e781b0844306fc1104a8b84de0d72480c34b120122162f488848cab197432a4017a706005a140c35105011d9e3918a8a872714741c9437386c21d9a120c24106e52ac6020935e9447085c5114aa58e364d6a54ec1f524a52a5e04392709517171c925439387264bea3fbc2130fed26b67a88fc505fe41ba4c1c601010e00743ff876b0b7d25fe5fd8517161924ae9a08bfb15f924a68c782312a21248617c82fb1ef9245607081e6915b404445648f5a10a3f2417f8f54915b27b415b8b1a88830af445640878882021a44dc2fb05ca3f8221fc5130a222bd208ec32d2a4a1d32043c43f023a021c1ae88f4905320a43b6484592fe083c194463f8e5e1edc1e945d188f2248488a44fd96c60d44533443f887e021c05d8213017e1d3430085fb0d1a0ea4321863d126e5804387443f887e18fc27e8601010e084c2fd868d0c0604741d486430c7a21a438787ff129e2114a19832f04621742422d36b052e0ddc43a4829869a53923b6cb7b06a229b231fc4fd0c02021c10985fb0d1a180c1d4863f074a0b2c1b8876b125518fe1ce88448ba32ee48ad86bf113647c227ec35d023b10fc08e44e38cba52248ad411d8c02021c08e81bf0bf61a3427e91891b66180c05d80bf018220a41d484cd122a4524709876d04ea174431d863f0ffe138c486476d81fa03dc04189b889fb24a40428083105209a4043876d0996533c109811d052e1fdc8f88021087e13f416a411d905224a413480870996533c10981550c060ea408e8ade925320a4320892912b3452413a494fa7ee1cec01091869253021c21f89158996533c107822d045613f43ff485f8e2657ca27ec4cb09fa1332422c845099520a604386410896203411687ff0752190c31e886911e9203632082728f4b549440646bd86920d1c5524687868e2a5a043c603010d05e686a90db080239ea043c641010d04763f987f50749021e04383570896180408e92550c36034c14387a504f60214414843f247e132a08ec08706ae1a1c043835704f6021c265835701f6040c321863d087e020c2fd844b04e6085c9e4823b021215e42dd885f12920474010817905a6079c0a0909f22aa021403883870522239439d86bd286a24547ee8369187d24565588a8b13062aca343c0ff04f5021e3018086848f047c0f34241821209041238cf686e72a7408440878c820dcc343808706ae18f432183a71292427c1d3894f11520dd60ba893686e70a54043c33d010e0dcc0df94a317790dce1ab86430c7a18042fd8687074e0dcc14b8949074e132c48d8377213d0dce04383571366190c31e86010bf61a1c1d38387073a132c4948a55182d021e19e83570d0e) (ReplayFast.packedGroup 6 0x1e044c083a526ea11fc7e88eed098e42025fcc297070e0ccc1d18e9317332fe40b08b989d27491448ac0d3152d1abe034831d12290dce9228e4106e655c4155465f906e1abc32f4843844a09d2297c52f1085318e14b86d50bfa18141ae835704ea1a3411683171d252a4e631894192e20d5a46ec1d903a206c226bc21702110c2e52a943117fa0c2c5778bf31526237426b9320927f24fc93f89409e13075c1b78330930304c409989809e0f4f3c11b4effa79e21c2779c4c71fa13bb67e8909904ba3992774c0a527ed3b7e690813b0e9a045c1984ed986320c6c744c37903ba079a71acc0107322bc2032d40904663eec032843897332e6493f8aee87370e6c4aa8e3483473fe47798e89083e068c17490a8987b213421c47d18fa22edc3068c3c8c4f189c387484d81b2213276ac5e7249e1c3a767c1bf2bee04cc40c4ae187122b82741c61d1d8100a637e80288b0316045de89bb05c20bec7418423216d3a0e741841d05f63c8a4ddce29119d0b5e12382d6936b26ec4da435b8df60d6a766d19f0e753b1675484c89d830fbc4d44b198c1a182c58c4ead944620da754c59f299e4e9c32893b5106e17f42db878a9d4f157c17d8cfa9d3b183493b4e9ba17e107c77b41a3a7823c3a0ccc1a30332079a690c0111a41189e51186269d3316bc43e4e9792361a4270acaeb17d22e4c70a8a209d27197c41b4e918b521762747c1bf0c0a1abc3724e899fe6429c17490f68eb706fc302875a86f3079c1bc8b288eb71b94381875a9d0f18dc6c04e839e0e0bec78c4e818b2616542c8911a8fa305843e84c7198e208da73ec2e105f639bc12e90c29cef3a1c8798405220539d6aa49206939327247fb84c721e539c69a98b809cab44d472a4e578a32145c5664e55a22611dc88d4b098a2e14642808b089ca744dc88b847b2261391e7538e8f08ee3a4a714c421084643c2612d22107d52b169378f8692bb07d430694c492a7445c794841f2259226e0b984ee8fa3531461e458191361602212c7d1084903be05b80ee927b3adc20f8f8291b719bc36885b5106d226e44d901705c2430244fc7010e0e1c2448d488b92a60b4a2dccdfb04ca3b520bfc23514461acc10b8109046a08cc49e8a230032006c0bf455f9d36449c8858403223513d635a84f4888b418c73880e91df10fd625293aa87a33a040748f06879f028c445421f822e21d2033c64104f2019a0aec3f507ee15dc8d94067868a1904222843b00ce057447085550ab60b349fb80a9014a087c0eac423113d057603384450c7a10ec3208279010e155416695c90882026683280739dc2108c83540678c823094222863d087609e4301872b010e0a4c6d98ac522fa520472385550ab6236c03388ad079a39cc8158e5321a23fa4039829b0132157a033c13d1b6611cc26083f525660fdc2bc85a50b72019c527894b043e01ac0ea895d079e0f443098c5c827b395409e815c843f001486b8e73118e087a440c4b5110137f60748e9097131c7c9424aad872e2df22fac3770be925ae48693088d0f0d24343495f9dda10146fe444592be111238ec09b12d51116043864104f2309438e9481088a132c981945f1712238455680e91ce639f41ff8e29085a39d2556c4cb28be2ab25c4c087015e2e2472b471d8c8209e46128603010e27a45318b4716962d3438e947d10161ecc222930307922c5a562c0870c520a4c562917d08812ab60438aad04e2395e4fb89bf13e60a7c4f24e2981d239cc20f8e76958b419480d906d1f8a11442d48ac49c4b27cc4e889f92722279a56bc0ab15ad330ea1a89f2971338a47128b891985395686b821f1ce50bae17590a09ca739cc029902a903f074440f81b29ca3127c29c4b2d82620654035802a9357021c00e8d0d13562cb2727c66f0ce2162a723ce29137d11062208e4689fb547427e4e4b88620382723cec113d138a615b8a5c9c4b0adc5914e2380da1e92710c00f07f5385639187508a1727a459f850b169117d62fa86be9c0f39047034e01848e0b4a60bc08708892ed65da8e0095c7450c5718c1720f12ed6781825d1d8d09365da81e6818f093455680c725253846436858a9c131a341974e07a8be0fd495985b9065d1a4638785b50d2137568c791589b0307d48e74cb199821c3a61dc06924d5306616f8fc291a7234c7f34c1785ea3f1a594c24705a92b8e8a190629567127429c4a83a39e0edc38f8c3a94fb21840704a61969a26661c68b2e92ab0e5c1ca8af4911b22341fd430b95de2fcc1858bfc923f2b8c1cc838b17b90a26144868c909f213c80048ff983200aa427d11905d242ca38bc717109d22368e885b48f171b5c3688934834f075c559419d834e06740f3408d811e03fc04645d18752091c98b45738ada48c21dccd811e5d0acea6c82bf056629f2123c11b048d0abe107831d0f150236157808d26d63852046c08f055e0114046843d267e4dac2b9813b0a560d741dc408d855e0114046936b02750236157936b0ae6023c07d8103008a023402f88651baa0d74252849309962664a32930f0e12427c0cb8ade855f4e7c15744e3923e223424285d086b3108ca9042af855e0d4c47f8555011e4cfc21e83b8855f023c15783590f2a0d7427184c891ff0abc26644e389c6463a44ac70b194d138e1d4815509c64e9a345c68b14d920fe0b98e068d17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176a4eacfa5083e3afa04dc00d013605469d489cc8137285404d806f0e5200342cc85d3052a16c42aa80f904d6080c372870502a2091c428871682a306fc3cc815106ad026e50a8209052a0a4c006826b047a01bc2cc85d3179615e42d882ad13aa273455782090e52111c2aa86e50d624f1421c809b250653fc70a84c126112856006806f0e52166450a820303c63c6408280cf143a1b544394a1d8b3247c43598872942b003403787290bfa166400e8a150daa2f2c50cc93506ad28560068297142a1b744e680051aea374462f4a15801a09ac03785990ba62f2c2d88a119e223a5a3f7c7ef137101be006806f139d277e0cf8b2c93ab02bc0028c7705b237bc01b450b8a0e30da14fc29f0a16290a4e7c62d05391a4e0748e8483c303e49a1406f80de176c006406f889a003434981e1073e166414980bb017e47b40eb81d902ea01bc2e941e18d260e7c006844d052e110c06a81e1179656dc2d88439138717dc9a593748d2707844e18692939b16644e2c6d10dae21ca4e1c443089a03e405f80bb001a2f2cadb85b108724f14699817783ae05dc0374693801a09ac22681e308862f2cadb85b10b5e23e405141e1801a11342cc86d30db2270c05f80bb015e08f407c85992b6e21cc2d885af03c2001463b82d900de046426384bf0d25270e0f1887281474c0c14b91f10146268681b8d0c8147028c21c48719e72062a285c9df14964e4450e429f8a1621c414f89d508b2285234fc69f055526067138f5c8a2b2e0c5bd8515159525761b994088eb717f40df86050996227ca38875a928f45dc14b4871948a284419d8a188a17270c4e689c50676273a185c87d0eb505a60b48b22846b0a544d041bd8aaa138a068d1f923e100367628235001a30fc8eb400d846a0a54762878106160ccc0068f19037a034477141bd887a080c08280cf27ee2e349e7955703c6038c1c3823d04ea21c418f83170aaa156438786a1128e11cc0de89810a15251ea8089471dde3bcc84249478416251c5048a90928f145c4a3450b81222ef423984c719be213c18a91810f1a37fa105cc0105722e7a006c235070e0ccc00682751c922574981850a801b0d7410b81091d8a08d414882950f020c2c11e8e39155e439c75e839d040211240c58429133e06b40cb83bb198a01a4779950108e6130409993150926131c1e983e300563ef47178fc31f9e3f2c3df80930416044402a800c9de7108c84d4ebd955e45240c58429133e498c6b784231de538e699482349c4f389c0748ebc81af4fdc0ab80d6940f56742f68296846b08d41998a07052609d47248e392836257277fc4871ea5281e11a830b0666281c71c8f191dc538e65038235066638e4771ce4912b938e611a932a940f08d413a442b9dc6281c8384235846a3b146dc42359e2e3b14199842b279e08d418b8e3881a3080c08280d11e0d10ae78b8ec5061610ac77f80c1187e080c10b810901f2318c38b83171c013c7615c95b09dff0a5c21e940d10e215548bb83172bee25540d148718406085c0848efe88573c5c10b81091d8a0c2c78e82011e3e0a4c9e78aaf0856112418b817110e110aea69958508553c7e1858f1d04023c5c14b85ed150f15545434f1d847a3c5c7628aaf12aa3f1c83c8e0505fe11cc0488f529dff503477f4f1b84022a1e0db91eb150d3c6610194de9e2f51ec1ae4f1381221c5a762cec506b93c4698194d5088d38e64ae8b9b1c7124de49b82bd057e28a24aecb9b14c62d244ae8b169e1b49142fb90a49d8b0c2c39485fd0c0a3b1414a86e30daa523c13a82170212083c1ab831f126a189c09f836a9d8b0c2c13a81bf0e5217f43028f0d0da20d5c8a48a23126a393ca238ec49e1b0c2c2aa82750e523a3c785c22d06ad3bb676685dc9d5313249988ea89d2f0a5c39485550ab61b9401486b323e234340518439020a111a72ed2452836111a1b5c42f0bb90c2e1ae830b089a133472e836b04220a441498e7d08e608f419989552b26381273ed40d1302502a1b5c27d06660794142836a9cbb0c2c13a821108c138e62158e7d1f860b947ea4ce388c209d2655c1992275313e1608bc097f302f4061802a87371e2c74b430b86160e6c060844c926f27a41608b4888930c5c9ed439b86160a541998bf9089209d41cd444997f230fc9e7830b052a085c0848db918c6112438b83172766313c00d811f04760e0c3819256905f03e4080882f126d11264aa93cf149e112411b8aaf047a579c7024c63aa4e2b3e56791e097f30ccc5fc830b052a06fc230c35d08c213325fcc2751c9226925dbcfd115cf0bec2639084959f0454089893688c317f4302835709964524346822d106e393c230865e95773f1c83b8e5d20e637b402a93d294ab0e2455d4959959e2b9a185c44d281a0a5c18586df23aa475c33b91db094a24ec1d249479c72213c20f912e8617133414b844d281a2fe452a8bb71dda0e1c19983a5061625346558959173506f64a381bc976f29545fc8297089a078c30285fd0dc61b5436d84ab088649145cd8275041e288c2c5813f0cb129565fc8297070e1134199849f0926318c3c08981074a4dd4185c47f061524fe52a956b127e1e7c671927f176d318e2498e93173609d41078c6297f30a5c1c3844d281a0ccc5fc8cab17323bb6a02893b01aa4fd25fcc473052e113424f849317f2) (ReplayFast.packedGroup 6 0x18141af437591920e6a1b9c879036105de0bb800d06ea1c1c04682690fde010c14a81bf10d602ec07e80f701060dca435c295037e003438685fd0c0a08745ef805f00ba066c0148447107718847278ea906ad1fbe006808d04d20dd437e870702ee1fbc042808306ae1d6c10187e9027e10f4a9f8a7b04061c3438380fb0aaa26e4010883b0dbe0e7c1d18b29026a062a41dc297285617723adc4cd099605549d394cf19761d6c1cf915a8fdf0dd422687ef155e111c2aa836a8fdf51241ba47e981a60d8413480850106506c1ab828713710dd600683750e5205dc36686df0746118410984d9046a062a366c08d04d21ca40df830a88c317f430286d514310dd60bb800d099a132c046826913521134006808d04d2535419980a3037e21ac11a83871731028e0518b15106d028e006844301fe040c07d80a2846b01fc15c8962814710e40468083010a09a42fe8605136e287405182970d660a2c1c087e90cf9078600e8209107505de00681e102ee023411a800d00c609a49d49535010a5354230435f8dc6316c0ba4235801a018c5ef8447085a039a0bbc00d02ee02320bac6e3037e05d20bbc44d001a0784221842d046a05da0f0c00d0f2a09a40f0835f06ea133e04294d527521186394806308c21b5421e890888c3080c031843d01fe03ec473829686eb3c44557437393720d5a1afc79524024c0c09f43558dae236a0f0c00d0f2a09a40318333089a54d4a6a8177070e564a0bbc26900c654d4a6a80ff0bfa06fc14b8bcd27522b7c25d84ca82eb1b4c36c891b0b6a4ee2006c00d139e0d540bb8203001a16644a5872902ea0d7c2aa86cd29aa0dcc05d80bf01f216644a58c450ba616bc0f085da86e7078c4e68e9682ef00344e7800d02ee00342cc835528660d7c22180d502ea174c5e584cb0b5e10e425f829701564d2c63e417594220032012c95f1dc90036012800d1cc20d540ba843d1c8220ba0bac025001a39841aa84cb09760dcc14a80c1037e265422183f10f3205d457483a706e90dce012800d1cc2132c25c835506e6118473087ef099d20be13a835c8fdf4fd406a842d280a24bc1d24461804a003473084cb09720dcc1aa8e61132a06fc2668e7d08c2133e221842d0bb9118626584b327ea14d42168c1515d10dce1aa81e3004a003473085fd06e6110c927842d099d05d61ae8295037e338a012c02502ea4f0c1afc3550b320a540f182838daa1b6c4394175804a273c1aa81bf004a16644a585db0ba616c42d78175017602fc08080f903c31fbc1ab417786aa03e42cc80bf0176174c2d88bcb03c24f140bb93a90b32174c2d78bcb10fa34ca0bacbcb29aa16642e985b103c6273474b85990ba616bc5e581e310fa0a5ca0685b10886035421c8d330bed00961ae800d02ea0a44417829506aa118411e827506ae4524112813f1246009404a8cfb1b4a038c6dc855f1d0208543b9877b0f0e1d2405c8181074a0d7c4a6828305d223649eb856f2172100485848d983022a5c21c8c7d0022008409a8904905f0d740ba829100de0d5414a81e3070e1184199827522921604720831f087a035439694051daa0e94350894d286a24fa2c0c06f279105d61ae83550b0203e408080bf017611849e780c1165a06fc0068275042e236408481d70ee20d5c6dc822b0f3205d4574828f1c8210f441784cc8b030d742308581001a0a3c67d8a0705f6157a2c0c29708c22cb41ab8355281a078c00683330bda4efc13a8e41118a0c7c24b843d01aa1cb4a02959d1daa1a842c08cc124562412660ce7709de4d2449f458195d224bc2c04b2da91e0d72230c35508c20a540f1835d06ae09d418f8225027e23e2230c35d037e17f4302948f027e0d5c1d4868d0f1621f413a8461045a156474743738c0a0d54069837305262a5c51dcf17260528462d895b686ab0d5431685df06aa16645088bcb0c5a007450ec6d50db628624a5c26b0a9d15be74a8e9f07fe3a321aac00d06aa30fc508856f1cc228748eb855f108f282c3338a0c8adf0d7451d8447086a113450e856f249e0d54508827527924f2c18e831f0ab615640f3870f1296211a525c1e7108e1c3a51dc35d06aa181c2268a1d04ea4f249e5831f0ab2179a50ed32914210d565088291001a18142fe86d50db6111c922801d06aa39841e3813f14310d569278a4b126a09d41aa4a11943a176c50889cf1439285687b90fb08023a2a508c447089a1ca42fe8a1d04d6166400e85d3179615e42d885af147628542aa8a110dca082435986b105aa4f1421c81df1c2d28ee3c58356943b28741ae4a0d9476283250eca1d165a36e40068ea7051d2876596844d143a156c2ac8cc1129709d472093c92796511c21a9355063e30fc4a581e6998311345968a1d0ab209d446293cb288e0f8c4a484c11e252cb6006844d143a1ca4596430b86ae17f430283a90d1a1e2c1854b2d8bfa181400e8275042e0424525828f1cc23a9c3688a23106e04fc4644a4ba49e4f24660893480df49140374a1d943a0d72521c285264d036eacb80db01be0fda50ec44728f64c0a0a8c4ab2431026eab6909880df0dcc720856d28e9003600689cf00de00342cc872901360e8c29695510d9a174c2d885af02a2284450a80c1088d28561d181bf040214b4394922114224f14061843903b221340da81311dbe0d5a04dc00d0136)) (q (ReplayFast.packedGroup 6 0x1eda177c42907360bbc4618f3485df0bc41778f408853234c4908ff105fa3cca1dfc6fb113d0dc68a690c886bf0dc41af439b85e60bb417a8f8a870b391c8e9437186e23d84177907886e30bc417b8f5286df282c1a589c086d308a4747435fa0c641bc17e8f508643091c16743198a3a142a185cf871fee0bfc88240ad82de02b2135c57909e62eea062c09f22e6235c0624065a2b242940324235846a176c11a862d053a00342d0916500222f2c1ea918904d600742268f110a521ca4230839a846b08d41ae42d58d0205241df84b0846b08d49d0800c846b00342d0821702120d5c18f822d046a181c34f85e6846b0d5c18f8317046a007400685a1054f123c32f4235a4d20032110d00b14922e0210dc50d091507a611387d283231f4c11d415ba2de0032051c029142500360068a8b0145054647c93ce8147003404680a31b7200340a880ff054e09a425d80a3032207a41ce835702b6088410d929684430ea456f87810fe5086e0a6843e82b70ea41c380ff00e20ccc09381ad032e2b7c0a0832102aa0c640ad84cb087a2e3434f870f0d42086c54e83692b01086e10d8a9f14fe3c7455a421b843655342148423133d086e38f86fd0436199c415934e843729e415c8aa882b701c4265843d0436056c1b4957c82b7086c0fa919702b5086e53a8a951e3a2a3a0f4c191001a054407d810301fe020c04289ff044207a4010857a83d306fc366867c832300340a880fb020603fc04284bb014607a410d83a5074e08d416a830b03210b5611a80a304360e941d3800d02a2021407f810301f607a425d82d5032108d6051821b074a0e9c0a8800d06ae08d4185c31906de2b7a11ac21b06ae028c1d283a7052200340a8808501fe040c07d81e904d2062c11a835f0fea0e1456f86f9029a0dc216acc3f1c01086e051800d02a203fc15381bf052e17b45e6808501fe040c07d81e904360a5c0df871705aa008462d824685ab19f414582ce84370ea456f83190e2d07a609a811310aa567c01087090dfe0dd462d4151886e0034a07883b03d2086c00e82a704d212ec05183570752054439f8295073a10fc16a84cd09920804a4194cf28f2215a16ad2970956456c32a94cf099611c40b984d482a30d5c1d48437001a20ec0f4821b054e12ec0518071066604fc4238a0d1382282c0c8831b05aa0e1c1ce875510ea456c480872d0aae054216ac3a910760b540b8830b0e5a155c2ae81b4886f003410d82a709764c6402e805f1076011409d940f06ae0ea421b8493274e132c100886110ca1dc48f841e9854e2abc10d800d014620ec1ab83a903d20e7421b82d5031510de98c83778342065c43041e986ae0ea41538aaf001a20ec10d80a303d2062c18c831b0d3e0b540b8830b086e111a185c1710e1e0ddc2268297040221845ef41e98752503c41d8333155e007411e8045263204ec3a6805d08e606647028bb72b0a2b9c4328fd503d2080436181610fa1086e00682a704d21fa41858291074e00344ad80a31076503c1ab869f09b21c1c38195371e1254ac18c8437043629f461744d9874e13641b8c3a7299e253426584c90aaa25aa185c30b0fd200344ad82a704d212ec199835706e204fc39f4437886e21e40f34371843a0a5c0388371099613242aa84ab089e1d6c39fc73f1c060ffc47a4371874e1a3ca678377125a1132185c7e9001a256c1538269047a028c55788f503160c2c223837101460e9c1ab82cb06320c6c4358437185e21e62ad844c90d71c3c34fc5590e590c2e4aa8aaf0d3e0c2a3f4c00d054e028c1d287e9043a0a5a3f4c5ed281e0a3234fceff20f10a9e0068269054e0a4472e42a7801a09a4153804305261a7ca0d883a85ab30fc16a443f878614ac61f84c905aa533a153c43f001a0a5c142826926060d841d580a3187e3c443f48447054e004c00d8103165227fcacf8716887f0034134843e9077004ca3f47efa8ca13223f4c6250fd2111c143867c8b273a042c990050b1a400a3f4d41b2891093625b84b504991d6e4e08a0b148207d48cc92668dfb2a0415c8ab68d9b316c42844d986360dc438744cf95ae0a5a25dc00d1a46003426c80a3097610f49e794068977003405184d9099e12ec25c800d011a018c9e78c3f07f20354134810306ae1cb41d48e89066119e61d382ce89b300340318089008a2f7ca07808d04d2028c9e7844d1e223ee49dd83fb0aaa13049d284e324321772269c2870d3d133e9e793b885c30bec17095b886eb0e941d38a4a86172abc4aa8e0482ef2fa42e28bea81470dd4185800d011a0214134860501461bf4383817706ae1d6c101835f0fd203fc07d843d0aaa54fc267867909223bb2267c70d00520e7c1d18b292b3e06421bac30b001a0234041953501450d7e38387e9027d05d69e28296814705d40518729001a05dc36686df0746118410984d9032105d618580a3001a023413484ce81470c2c006808d04d2133426581751352028c10984d282eb0c2c9d4800d099612ec25984b9099a023404180850bfa18140ba88f9037e0d542558ecf06ae384ca73430b8616003400e8d2306be111c2fe860510750d7e006830b089a023422385550c4a10bc014813f052a1772185c44d0e5200340468269003a11841858729281e00742fe860500c62f7c1af8c5b1e220e6c3688374873732d4372435f8bfa) (ReplayFast.packedGroup 6 0x14b4aef81b682271ca429683a3037e05bc0608049017a180c223811302621294286884d00520fce74783f30871044e1d181bf02de02f430280490bfa2a3c0898c4b0526180c0608447248a156c394852d09b21c1437284ff04e60cf41e38d4c89b301244768851099210d41df84d882270e8c30285fd02de06fc394821711ae10dc084801b0232044c3fa416f874618142fe916f0a5a454c54781bf02de3824435416f874618142fe92650a5a156c0db816d14fa076c8a981bf0e5205bc00781330feb13241df84bf2a6a32c20b7d16f074614b42ad81b702da076c8a79153151e04ec25287f506b61ab41bc816e953b09cc0464a8fa2de276a542c1e302b505be0b782cd023a4552540ce07274d29f6394852d092645746124a7b847a02344d94a79a81a1fcc04647279db2222a31dc7270b361b442fc863b11923842525d1a526ea4c6a524c2c101e5110e60b84428c6f0b0431b86a2876f0afc1a683b6943b05249914a0d83ea1a041a88c4290e70d4474340f383e601dc38f8351287203ca419c8330e423f8a419cb790e362dea3c1d39f0019157678290d9083e438a07acc450c5a1664adb8833251902ae0438c45274618b407a808d04da0214137823d275e03fc07d8103088615742cc95b71796181c2d785b12c1e02ac14888f9021200146a68d3d1916361c67e805b0082508a2aec08d04da021c07a8443020603ec07f808504de021c62293a30c5a1664adb8bcb0c0e16bc2d8960f01564f7447c40ab899e0a5c0558c4b111503d6043843d27ea18b42cc86070e524ebc07d80ff011a09bc101826d01ea1324a2f87830aba00123c1c4c9010e18b42cc860717960934766886a81eb021c21e93f5275e03fc046826f01ea00141d4855da2aa4f9207ac4c1010e10f49fa862d0b32181c39495b70b5e023407d80f5179631149d780ff0406020c042887311f21b4435886b30aba1e0c8f880eb0955282e2f682911d1e181a365c7190d951fbe3f78088941315ccadb4a078072085241cc033107127fe2aa8c1727e9276e301800c81c3017407049a9896626a2458c8b117290e4e5978abd13d20e4c5a6499d85062bd249cca75056e271a460d0a5087207640e881df188e24e23e9cf0d133a10623b1c7d30d691356751810d1c15056e068808702b50c7e387831f11810a0e28e850515d9034606884d528660a0c04389db001a4f542d785b125f91356068808724720032141c4d501a2021c2cc828289ab4f0c06842a78a0a307c57d41518b420032068c151010e003413a82a706ae45244219189273a503400880d0854f021c00685a1279e30fc3b1923b052d05461488275041e0a54a068087001a3a4c0a8822d0b420c5c4b6831f09aa200493481ff054e0e920a8c087001a05444f0c00f27390546aa9823b0b76054226ac4d513b7080c043800d23124e7493494df052e00442f6828d1866189e35987f489ab10f41018087052a0034a0694df04ea49a426a820f010e00342d0829106ae4524116831f12da0e9436d86d50bfa189a19bc337098231d247dc55911f527362aa94fe921712dc48545f590d217d438746978dde1a5a4a9c5b507f520161ca8ae089ff4e8c9d544eb89fe2b2a18ac953100a0c520eec439015213ac0ee45c58a9a2af457985c515e126c62e1869a82ef55a4a2e8176933f33248c7496992d209ea348c6d10dae1a424cbc20f00da00aa275c4eb083126561df84be92ff036c786441b827a33ec17a855e87370e6c41341218242106a400c0871001106e05484e7083525be8748e7b0806436a4b5cab90a2623ba4b1d0bb200e0ba489246378b8618da400d56102091096212880092bf1e6408244718f0653442384331803a1d343578330882b139c20a445188a23f242c890829153089498146798cf222a24a5d5c90bd64f1c20b4887910e13ba4a3c59f136124fe2f38626927b4364497c2e9214124b671f8eab05d239b2490c53b0a7e150460646fd8cce1bf2482cd21082d240e30186df046924064ed851113c123d63be87f891db012409d48e7944608ea2a8d14f0aa123961c48b3c8c27163c30948d9935e2364566431986324d245868505160d236e8db89468d2724ac9a0897e87a30f4420f86928b7f1c3c2df86b491b3144c5be48d7826210da469c53512de2efa461d0c508463be245ac22d0649136609d939509b110a61d385e306fa07643c143719caa394a178c37108520bc41769016913f1b749d2489799a648cc43cc13918f921ae8aa82cc90cb24f47bf485d8cde1b4436b8eac90af0bbc679909e8eab076c3aa4613806a184a053c211014d211e99a82ee8917093c24541e1949e078218cc51306311fd63948b8a8fd30d84666473f8df21cfa3e9c6211d811f46253950c8ee303044cb4213842622d23b1c21112051d7e00e808711d912f625e84cc8eb70214472432584260c923aac1cd0ee1184e2d4861286f70e5c42e40a7814e0dea39fc70315091bf61cb8a0889ff2dd427f8b7a8d9b0bbc8ab909e8cab13cc0c481871d6915ee6fe8f148abb20640db4551815a14320b7cd2102de1f52286c133026200aa285c2ff1d9113ce7b790c9030a3be226cc113097d12ee8a590d889631ca428f855085c3068c1708bbc89171a5444b44618c3e45ca21fc763045e1c1c3d24437842e04243af44299fee0bd4882439ba5c2))) (q (q (ReplayFast.packedGroup 6 0x1dd439a877b0e8a164420285cf00f601640db871b081521fe16d800089bb10b46d9446f8bd613749f68adb004211bc43f85710db2190c9d847598eb24fbc21c87012bc5238e471851d0a222bba471cd3f17f91d8e3b1891a917716645e585d31d324f3a448cbdf043a017402f819a90f307640e881b28fdf143426641758bee05d226bd18f064a517a25dc4a5099a0244050867682a7054c4ca42418e064b5c8de4137826e12ec8754137826e439423d90d4826f452c23b90d281ef4ea414a80f7074e0ea442340fd801a365a07bc0f7075204dc19e80f727c203f46c98cfd021231746a682c31c8904de07b808c81fb03dc38286ff07561fd48b482410bb503de084821701fa4ea409b80fd094a4ea42cd8109042e1c24024827101ee1fbc26680a1276904de055827081fb4ea407e40f7809204dc41d80ab01ed03f6a7c810881ef03f407b886f09ae2a7242dcbdf00c22a7231dc59f0c762712410c83b17be133401b805f00ba080444844fb89f614145be4743904238cc7f78fe90e863eca410c9e3098e39cc41e902a8f33124c07588788f1739fc1748e6a8e4f056c13d457790d21c9a2b9c5770ada1e2c2b94791841e091c19188ff16510c8e1078247064622ec0154777825253f2348d2d91041197e21e84cc8bb30d1430282d9037e38242ec80eb012247c48fc8e1322ae0134a9d841924560b322ecc2970c06197c2fb8d0d0bb2216a32fc3450c0a180c32f91650022004c8f891f92b520bba32fc2cd0bb35684177458184aa4672233c0e30f3201448ce41a5892611b2036c5db241a019a000d0610002409c03681a505360a4c82141a58002409c2c08e6f00a6119c32085991fca069485b80410b2e08fc2ec85a50ba516062338fe50002409c0d290b70d9e1dcc3bf878700da08fc1499043053609fc40a90bd2c0e42fa233cfe50002409c0d290b70d9e1dcc3bf806d047e430c1618e6f0d220a4c13990430f2a0a6c13f90bc858716a436787750e6a1dcc3bf8597047e10146fb9403107906968c4806d9dee00048138fe5047e069485b85970d9e3a6c211806d0eea430407187350aaa27fc226842d0c52190485e8527218506967f28ef700720004813823f0b424e7c75091651cde49a4860801100a6123c21090bf18fa4dd44d09423208501b677b80011d36108c86084cf1fca000481386cf0eee1e443b9877f0bd608fc371829120860a6c13f82c3217a18a496886068003418403682c1000101b645290c31fca1644830825708ce42dc36287750e6a149c85e806d0d220f8c8c793e70b020a4c74d406d914a430c7f2859120c2095c23390b70d8a1dd439a8527217a01b42de877b0f7a00041078d7f1cde03a44138ef708e639041fd93e7086a42fc20e90c10cbe00344ed843b0a72030c05e81a490c350243b0c29300dd197e13d8dd488cf0004830939f1cde03a43b04001800239bc030939f216e119c86084230cbd119e0008e6f00c2119c32fcde51ded119e7f29061114a430c12b80011cde4e7c85b86c50ee61cc40578e9b27ce27fc2aa90bd084e169c1ff8a0307c9000645290c30002101443090b7217e46242d08ef71d42108486040019afe01c432f88a504f6056c7f290c320c2460485e8ded0eee1e443bd874504ae000413d806d0b7a0fec10788e3053208ec09f868f155e28ac3ff89870c02119c5168a250a0a53b2471c2c30c5208d232fcfe5114a430c8309181217a01b42de83fb1bda1ddc3c8807104ae50248ac9473053201bc34782c30c5217b432f88e313d1197e2de88a52186083c20290b70b4230cc24b865e91c73f9483088a52186095c0f2927d05222ecc85648a58b664f52435c05508024a2a430c405080642dc97490bc8d07164412e8ded08061a0a41cc5910d0600f23fac0ab011d1d56320800c8d231d540478f691fca09a4861869120c2409c40b877d0d9e36c485b8761a3123bda3aac0870f051a4634890270d4709a40464691a0c216a412b85910d22173431487828d234e7c85b83ff217a018c5ef940f1f723a6a33ac58300ba003c3aa819f10c1193e21384468a8b246c4a943b9931622941dc452d80d2570a1cdd0991cca0e6c84343f383761c3a1ebc4a526c10e8e160925d0d450d561a4834714fd069e0df884b034d0b661d181bf0142180c16c8355089a03043f995f70592502a1aac08d05b3180c050844d014207fc06088008487028412181ff018202ac40042438c060284226424187524ea45198066836f014c121883882df0cdc72080668227167490640a387aa0f5c2b68e2081430e8c29680a10146238c30184468147044c93280a10ab61ca4296843b087a00741d181b91f3206d48c481d903b605b430289db0bfa030c40c80a302de0d54337867482df00741f5816f08721c1ca0e416f80da10cc1f88e091b321a42051c60501460fca089c0a10ab614b42f59151074606d2050c11302de17ac050843d1209028608985eb22a2156c29680a11b661d82050c1130bd645442ad87290a5a02842bc83a3036e3a3c32793c48143044c217842d084e00742f5915122de05bc2ad87290a5a0e8c5478605106e06dc2d280af278a028402485450d6212c408c846d126a246cad4802b095a0424002824105b2014436287730e621dfc1f682231b0e0c246b944d99216079a0b7c113092615149e283a30ab6) (ReplayFast.packedGroup 6 0x550a158c1fd010e0b6456882132aea0d44abf82b10f5a550a158c1fd010e0b6456882132aea0d44abf80e30f2620b434d8129072a5464a4c8305028a1622152c1fd010e0b6428c8ad0851707f404382d915a255fc304821284a31fcca064231810e063414b421394ea0ae454a41fd955e07f410982b70515084e557825103fb07f45468231042628848ee86151271084e15b821317262e5c281866d0d4e32f449c423184624772109c2b7173a0adc557828b155e1104b02834903f20adc395821327162e3c3d691a7105a19fca25423183fa2a3426088b10d020c3c0fa893883fb47740fe82a5145a152c11842a58c062aba0fecaaf056e07f4145c603173d09463018a2c846347745468397287e24e2109c38d0d521b048ee81f9056e0d24333885f0a2e2e4c2608b90842302ac54e418d851609442f6818d04060844148829329be1e0c61f829d011a531c3664211831a1ca4101828b04a20a4414994df0f061554055808d06d22a720c6c28b0b520a2c15282130526503411883cf052218141d5818d04a217b410883bf10fa0d7426682b105de1e641a282cc856345bc17742318bda30cc006821305260a2ca6f8285052217b4619818d04a22ba41588809046208948448a7b0d160bbc91583470a8d0ac61458285052209444234213851609442f680ab011a084c619800d298e0a442e7421381560a2c9cf82b1054a084a158c5ed04220ac430283be8563023414580d305621a8c11283ab11f20a2c12885cf850a211a1e7c3cf051516a69818442879f0eac128815b06b709ec178c2710b3255da145c5ed04a20634145829105e230cc00685551ca20bba178c3cf051617b4149835b18660bc41a285a9059a10f48bb45a993860b322a3c8c321910f3e14585ed05260d6c61982f11a1a0f3c19e82cc879f0a2c1ad85ed051a0064149808d2866078c1e7820305e21a7c4759409046613cea718c7086b70bc4148818d04a217b41ad82f10522063412883a709e603ec081888f05dd13ce14583db8bda0a7413d42f1851617b40a8860685170a4c128828b05e22a141ae42f185160f6c12882910c0a06342f682f10d660d6a178c6e50e5213cc571896b05e113ceabc827a85170a441ed818d04a217b410880ab011a4e7c5e6808501060034109828b06b70a3407582ee85170d6c10886b305160e0496586e500561fdc39493c911a9138e89f858b045a0b4a1f2c65509e63c040c18f7887b71b8c0c682510c0a48ac750800d05dd0efe1df84ca831b0a440c680d3075607fc10882932b360a1c046867d10a24d320c6c3db0bda349c149829103190f6e14981ff0bda13341488a8684a317b42cf86070b3e17b410886d707ca162c7278251042e1c2c32f85f084a309442cf82110bda0f9472783db0156084a1f2c6d70da209440558a23273e084a128c25104220f9414981e30c750f9658782518522167c2f6829303c6094413d83e519d21b7436886d705b20f540dd80910e1e50ac27186eb0866245492744e38aea0b321f2c25104f60a44149940d2866167c2f686070526167c2f682110cde21742ec80d30fd109462cf85ed04220034ace83d510ba20ba109c00d153906de0758212834f4624006419b804609e203dc42d13fd016602c8f97036e3ebc03d83ff1f3a066c0068f61080a38ac3ca827327ce3e9420f841d1d7e4f347d6407b836e3ebc0cd80591f2e3d040208597034e08543bd87bd0ee61cc4558807b1f3a169c12895e1095a0f94213844713fe03fc7d684231d7d09460d380591f2e3d040208597042a06dc7d7807b1f3a1dec3de8ab108e61dcc3988e2b1b824e6a03dc0591f2e3d040db8faf033600341288e2b04f601ec43093e713a9094602c8f971e8201042cb8f61034e08543bd87bd156206dc0cd800d0f2a09cc9f384971f4a138c20f93cd1d7d06de0db8e2b0b32066c02c8f9704a210047ce85b10ba509460db8e2b03363d8412880e301d2111c75f8293248a2072128c0591f2e3d040db8e2b0b32165c0cd883d2aee3d220d3cf411ec2095412b825081a310b4a0340598a8e01640d381b7247216741ea849b1f5a066c6758f61089a110ca069433297e4c0c4b580d104e1151e0d3859d033655da205d1b1106909b6071844c80b3069c2ce9165002248e475f819b19d63b9c7d685d32a3e16bc9e788f9096231f402c41a7834e4e7c71541a79ec2069c8c48ebe834f168413681a71f4909b67d780e925d23e748c08f40833719047a0826d033638aa136d39f1f2e021c1e5840b1f3a018c79b826d17be3afa136c087003a190c136440b9e823e5c0db8faf0c523d84151c0410b22095c6df92b90a4d09fe2c7826307d21f84293426d99d6108c20f8fad1f4a4b442f5842d082615120cdcfaf0c521a0c6f6807b1f3a1dec3de819b0b424ba48c48fa51d7e069e2108ea11f59066e2de863d1f5e021c00e8ceb1f2e209c23993e71c820f8c7d284350876151c20f841d1d7e3eb429c81af034e066a128ce2b036e3eba111c23d011906de0db93af1f2d06de32080ab0fea08f4136826f1e823d847a48f7d0d9e1dcc3bf81b71f3a09fc1518299060e40d20dbc0ab00c6581c5ef89d480f73d2403d8ebf006646247cb407b9e9200cc7cb85a1273a3a840088fad1ec203a48c08f9d1f7201662108fa4806709442d48053006636fc3b9877f0446)) (q (ReplayFast.packedGroup 6 0x495a172c2bf1a090b8e171800105fa3d9c70c84051ed50b8e17182e500b1142638086b6804300142a340178022008400b41e9802207a2281c5911d21134e06987832b35133e1ce810889170d4452d4425810e18942f88967015609ca1d5c5fb0c02186c1b0828524f645f40ec82290b16216432b896c87530e7c07ec0d306c203f2143c0d306c24bd411285d1050e535433e8966874f089497a82870f4907a601084d2802f07a400b4279800a21b4511827882bb10b40ae437d847a023472443098c9e0fa2169c48100b1092e20095a482eb17ac21e960d1b662a5a062c1751c3a4e7c7bf824b018a3e1c211841d1d6e3e0c07f93c503c257ec22640c582ea38749cf80c513b61b74177424f95b610bc28f84428497180c062c1751c3a4e7c7bf8f5304963e1c211841d1d6e3e0c02182930bd6137423580ff018a177c7c08f8907fe02ca125cf3502ea38749cf824b049e21942f585de849f00140ba8e1d01562242125c1751c3a3e241278629279e30fc9e68f5304ae05d470e939f1efe06fc43280d12bb23e0402c83ff0495093e7c481751c3a4e7c7bf8f5305463e04127807b10c9093e0ba8e1d049300142c04175849216841ea85a90492462414b85a102ea4ddc31485ed1e6a3adc2108f830bbe4ba47c486831f0105d61249189052e17b42d0916500263adc1ea81bf049e3e1c21081751f06393c20a866f2856133c2b982d2849f180c12491890462168473383d482eb180c124918904623adc2108f83089a12c40ba42499ea6093c12f824904c63dbc7a28f8902a256f2127cf7f1ea63cd436287730f0e0c241498f4b06fa021c1278f83102a0a64059840508023e245088f80849f3d4c6d984dd049d0e0e92280b286fb0a4c7a58f531e6a1b143b9873106fa3e04200805507063e0c6d993d1084e0fa49ea8f8887071e1c40a829901650df61498f5300de13747c1841d1f0e463432086011f12162405943099ea63dfc79a86c50ef61d1475b829710ca03a44359177085a3e02127cf81248a1004059424b800a3dfc263886508e611ec2378f8481fb0a148b982ab044e1c0c07e8be10705078e05b8513084a488a0edc5090d4e1eac40786ca83a7140c363410f83e649349914109850a0df40ec869081fb0a1414b40f79922331a002c0f7000a042410b83a9273e0d5c13840f7875603dc08783c703c603f400283a703a6076c301939d002247c424d8ef50749078e8c48004821f0234002918903c503f6934800481ef03dc65b8cf701fa359c69282e71a9103f667b80f705fe32da07bd16f000b092c9d48d4d000a043c6428d4901ee0b7465b4005800a00ec07e810904964ea46a6824f0b82085c67b8dbf0eea1cd454e824b2752353400280fd0b8204244c68c5709160bcc019424b8d5e1b34125818d0612092c1d383ab0522503c8f8430981fa04242e0821704ea4f82125d3a90dc203f4084824b0b82085c13983091a7a322c67e879505361592370c3330d9915962b2805b1b0d1b3607e85c10212085c54e830981fa17040848217075609e403381e3078d03f600283a7075603f43668309193a107c6eb8d0d052d0c263668309015e03dc0878ce505c635f2366c3090d9a1b8405780f7021e32dc1718d488dc31b340028c850e12108c9f18d5e8d9b1abc384830901fa00141d381d303b60eac0598641079a48643ea895886130c24357c0af0d5d0c2607e8da3000a1c24647842327c6367a07ec6cd01fa1b8463b80af0e12001420f810907520eac2cc87550dfe19044fd830927ca360c6c546ff98ee02bc384800508461bfc9f18b848dff166437f8d8f1af11bfe2f5870d0dfe0ea433c802118fa292c37185de8d9b03f437086cd18ed03f637080f701fa3214366c641000a108c20f8d5f1ab21b8c45040fd8c8203f407b8709256e00141d483ab13f6108c00681091a12322207ec6410d9a03dc384810907520eac4fd870b061203f417487051a251c2e95b87051af11c2605581e28e0b0e9c6dd46cd800a1f44366859b1ba21b7c32093b08dc3001438286e10846498c6f447059a2e33943828df31a4a0b9c6be47059a2e0bfc67246e18d5e3272366cc5f0d5f03dc63b469f8aaa50a234dc4b319591a5e3918a56819f02ac067808d089619f2345c0e9143519d602995fe8cd331444354655810e29ba31fc3bb00aa100431f464981d202e22ecc9e7010e2ce22e7ce71169905b60b684e71b5245422d4c49b1f0d1626202923b1efd0a8630682a08a071b9c34b41af8aaa06bc281458181fe22422a3cacf006d149e07f84bc8a071b8455944bd88c24c62232d2b711a1118607b86748883163c29343b783ea0eda20ac20f10b908362bc820c84171c1410543cf815210521bcc7050e7d05463008150831b021c0c64369847215e4107856d08c208ca18dc64915250c1618d8c02855f0ea4157430187521aba158d1ad15050a9638484bc851701244ef421989ee1e32109c881128908362b884648417196c1bc41fd81ee318a0a2c92928bd050e94e827a816707f404382130166082c56a957481670a2c0fe808717360b6456882132aea0d44abf823d01c60a94abd82b1060a1eb43d887570f26201c3b28129072a0864a8c94990cd22ebc0a281430b0200bc94583010e820834954955d098202cc4ab872e860b07f404382d915a2084caba83512afe) (q (ReplayFast.packedGroup 6 0x379413a950280b702f429081732bf6221c453826b034a046421b89a880af016c65282931a8e347c02d8ca51ad246246e1805718e6165c12a833f0d8a37343b984dd0f82575c6ef405b80b6347a058c4430826155c365405b80b6377c2f5805718e6081c1d78d47031a4efc2fb8dcd076e370c1a680b1230237d432085df089a0a4425843b780b6377c1d78d47277e373402b8c730b2e0f9a1d7c095040e016c6ef805718e60d346e184230b2e37c40028de7075e109402b8c7327ce3ee42168d39003247cc0198df4875f0eec02d8ddf00ae31cc017847d02160edc31f8053075e3732002c48d00090d3602d8ddf00ae31cc017916f24d24ba402c84731b9a0ef402a834d076f573c085873680b7107c6e1916f24d201642398d1f084237c4ae38de72b9e0be43ef8da70f9a0a441db40578a4e016c02b8df509de377c9cf8dc31a3e01041498d472bae35a447a87ce8a4f32942778ddf273e107c6e144ef80b60b4e7dc842d014a02a437f844280b7347c6e6939f1b86150429f82d31bea166432088411a72016c2d583ed0f8e1df43678d6885a737349cf8dc307fe4ef439887b715624e7c6e184d31be2108c16985271949134e23993ac884b37341f3c33f1ad10edeaeb8d46875f4f9c69c43a98a8214fc02a840107cd0dce12a8214869b123c6f342458b4e150429f824500b6085463d83ec867f01042a0853f04aa0154200821518f60f9a11fc5410a7e08fc3e4420b8e02082c1964287a74e1d52133d4452009094605580872312003417842278c8202ac2cc93b1089a1ca4a0795b718fa1ac42e8419389de10c444340fd80d60fda03fcd2b075e0a6407e4079975200845008b9314ee01e45248ba680f3180c5d48021140229dc0f98a3f17550086043807f004203f453b8ba71a560d346c087230f5a1e144168b930b8e01e41338cb317520bfc4d840fd8faa033c03f808d0042034c54b80af2b3603f415f81931522294c54d85c7072a22fa0c9c723069a0edc3d687b10f5e1d5c3b28811044e0e545d740fda502034cacd8091010e2a8c5f494cb069a01e44ed8e1a819f034c03f808d2b36008404380fd087a3c6405780cf15462bfc0c98c28819f0f1415f80cf0e460f141db87af1022089c0e982510a3a3022128c2bf24f1089e575876715ed074e391866081fb034c03f808d2b36024401085391256074c15f80fd1eba2a840948afc83a7021c5518aff185230841a694ba81fb24ac01082bf01fa2a9c2f98a5281fb00841a68c54804301fc0438b1b16c2299c0698723011a566c56081d316be3c64057802116ca14743304021811a034cacd8f19004202bc07e8ac1010e2d843918a670eee03141a3952d073e059c59941d381a60234acd80fd1582299c0fa808716c21c8c28991c710161ecc99c40fd872a2b02067ca5324f22a6a03fc0cf00fe074c0698287044a0d5c1c38231067e089c114838701fa094448f80872502201426687290aaa4f6474784ff0d7a04f219fc38701fe08c2128c0d303fe0794060825106e50c860c69256850f063415541d3819e034c043807f0d7a0c840ff84d301820944082828705b224ec27b94310752085c21281d315410c8603f80cf099a024419f8321084b19dc19f835701a6080c35e8087061a30fc44543a981a6535421282aa867f080c0698087050e0894a6a81e90e0e188c19f88432bea056a19fc083010a26e2190c2030752034c190835701221af4043818d0c0a45cca8f827b01fe08c436f830c83a72f1c19f8c22819f197c5d48087174e2e4c2e18a7710e604fc0e984430ab2080c53b8087174e2e4c2e1872306a22e843f58ba30c1650845c3808724d200347038a81027a267c23480cf0499074e53b834703a61f845d294a504862b4a3f0ca77068e17040438ba70e4610f40508ba115a6182caa194190f5d074e53b8bab26761eac40787ad105a0e5c1a385c1010e2e9c3918ba929f6074a082c659008a012408247d5831a49123dec3e900aa390a31dc6df037e18ea37fc55b0dfd1e9649a8678861b24c4186805905cf0b9c000430d85d20c32237c077168d0016002846e8ec700143b1479b800a52fa191c00506451e6600288208e4f00143934791800a1e4231dc0050c751e5600288908f27001445d4377800a0dda1f9c00507e5151600285448a5b0014296478d800a23ea0adc00502b51e1e00289528aef00142bb4783800a24fa3aac00511810c7e002831e8ea7001443745f5800a17d23a2c00512d10c86002832088e300142384741800a251a198c005066116fe00285be849b00141264373800a0dca145c00505151cfe0028caa833300140cc42d7800a0b5a109c00504251cbe0028ed4843f001410f470f800a30ea386c005111917be00285ee848f0014123419d800a0672182c00506091c2e00288f88e13001456f467b800a19ea382c00512351bfe00288c68dc3001448646cd800a2522365c00512111ade00288c880d3001403446af800a1d4a035c00500d516d600285b4891300142444691800a220a04ec0050139179e00285e68cfb001443e4659800a21ea32bc00510ed193e00288748c3f001432c45f1800a36622e8c00510d916a600288688b2300143cd4589800a21522c0c0050e1d079e00281e68ae7001449244d9800a1362169c48305a5159617a80588a8f077c620451f8c3e) (ReplayFast.packedGroup 6 0x4ed2054c0050b3e00f463c84a50152325c2f5812103861b4436b8ecd085e0fca0e1c0050b3e00f463c84a50cf64ec2090c0050b3e150429f853b113e155436e863d0c82190c4c28531180e084c60d40a9800a167c01e8c79094a150429f853b080e107464d889f0aaa1b749f8863d0c82190c4c28531180e306c2f48212807b02a42398005007a1ce4ae78491193100f63bc8c7f190e048464985970386325c2f5800501521b3c01e8c8104ae10542ef8c9e840f17ac31d85de838702a400281c3093a326a0e1c121083a324a090c0a909420012054c0050152327c31d86768153048464d80a9192a06946498483007d069635580048153048464d8005015211e42418c991926194425991e30b4502a60548c490242326c00281a50d56324a0d2c405034902a60908c9b000a4e646498483000a4e6464985410a76107464b8ccf085a029405486ff180d06962a08be3083a10b464b4121800a034636e8676807f0ffc178803e816b1a7c00240978a8214fc971407b8a8214fc61c406b896610b41fb89210242156c03540579b7a100c63040398846374a01bcdb11a0d001601b80050b424e4c01c939d24d2004463e849b091e015c043940d02724ec202bc057006e0694002803900f616849c985eb25d24e74934848f016a03a40088c7d09364dd49fb801522de14fc29d8097089a180c51c8995274e4a5c14f40b5821a31a204bc43b09824ec42588291248a290203dd16f00f500e60028057006e45bc01c807b98f20bfc63f4039800a015c8b7803919ae0bfc6874039800a015c0d29269273a16849c9842100720434634849518d500e621085a122de49a42398039091e3a846f04039812e150429e95d50fca1f7c3be87cd2bae10342b0803919520954503403985fa0bfc681829119e9001612281c301a200e410381a50846107c0028d9119fe36346ca8cf107fe01ec6c44005848a03440d2841f0846070c1038057016a37ac6ec8d1904a61dcc3ed95d5000a378a05ac24501a2069420f842300ae098434a80b505ea343c68a807b1a15091601c83bb00ad070e0688039040e069402b8641038636141d685990f26341c6db825308421dcc6d787db276257541cf8db505d2456c6b841c3834a034401c86410f26107c21186410b3236446e982270ba631ac2d883b71b8d034602b80370072323417a8c7e816b0ffc2e493bc8073081c0d2803700ae003431480870386190401c8c931936327c20e8c97016a312463f82a30bc2325205ac54104fe184c64a93e7190100e604385410a760ef46de8db70b1a10846d780b50072318407484031b5610b40ae8a31098228ba01cc58d1a0e00e412b8dbf0ee61f6caea8db50d460ebc69482451b5502d66de862907ce03a405a8c611a0e095c6df87730eea1cc439a93bd0b9a36ac2d280d087cf021c2a0853b144e10ec50f43bd8846107c6f58dd3069a33c468a434d87fe10146e385e118d5070e27b800d0bf6276c0a883330de614f40e1853b069a1904321863d010e155427b801d06661bcc0e1853f0a76110c1098bd11861084e382876309c21ad426f8212869b15545e88c36842716f41434207834a00dc02b82071926084c1de800d010e190400e8dbd07ce0a446838d4100721fe43b987c12bae36bc17f82e919960d346b843e780ae00dc0d282071b360bec68343bd834a015c01b82070775084e01b8057034a081c64984731b6e121423b8ccb1b6a04642108daf042600341ddcd8505ea341a1d6c3ad1b35094e2ca8253140d081e24084d31936120423d8de1040e0464239841f1ba60eec109c63d0c86084a1ddc41f1ba60ebc6e38119001a36441db936118d50ede12f80e90cd20ea21d7c4b302b90bc68ca93bc834b069401b8057190e33e41788d61084635542d083d905fe32e2178c01d190e3b9c6aa841f1ab617ac17f82f119710d36321863d02a217ac08b8465060a1e94216841285e30bec17a82e91aa2353c6a58151001a045c1bc863d0c861e920d2c037034a015a15fc2bf18a6099468c42bf84b6096463741a5810e321c1188cf9034a356c15f800d05ea353a15fc5eb2c1a021c071939f0b424ba43e28c59281a355c36d86e30daa46046b2916d0ba248bc0088015152e102c63e41a5883e10846aa8ee71ac100de01b8cf900ae0a540d24037806e0a4c15f9189001a111c92283c702860bc410e8243139d0afe01b82930a7603fc15f8727069a110c92288ee869b03fc15f872701820a5401b8293015e150429e81c30dda10f48c4800d27f22d4c55f85e309622cc49b18b5a857f00dc14985410a7a14ec1a683af18260afc1288b52875f14ec1498037069a0a5422184b104a2175a1a6d245087a094447742078902121c670403780ae00dc14a8cf9034b0bec6a8405b87fe4ef201bc293006e110c92291890c86190431e80870a7e14ec14a86010bf6180c02d85e3034a28e415b8bac834b021c00e87050ec61ad42de871d01660694061815308d2139461e41a595ca522c147405b810e14f429d8a3d056e2ec201bc0570a8214f429f843b0c0600dc35c8c0a806f180c2fd8601052a10ec6d986430c8218f4043801d052602bc02b854103861bb429f85e300b600dc57c8bd926c6303a01bc0870412293c32186410c7a007426087050d6a069410e8037040e3c2c13d420786ba0bba0d2c64106fa))))) (q (q (q (ReplayFast.packedGroup 6 0x88c0208491011e56fc04484cd099234b4028805d0ab615646ab824d027e0a642814121800600dc002807b1a1603fcadf8249097634b46e38cd11aae09143f186ce820f034408381118006319405a8c6b006e107426e8c66820f00dc07f885a8153000c054803681a3000c01b800501a234dc6ee8daa81a300dc002937b18c102a66e48ddd18dd025e23e87bb104d01ee6ee803680d7001429e853f104e1edc3bf87db08ae04440838cbf2b520c1c18b809680b7163c01a83d30f7e015e3be8dec807b046421b9282800700e401e81a5006e015c14980031aaa3504683823f00b634a2001c0050006124401e8ca300d60ffc6ec841d1bd501ae001803d00d601ec02bc05707fe10046374057834a015a03dc0050922336a035c003006e001424880ff03c205b423593c50bd636cc272829f08620a942c0405b806e03fc94d4003807a06940018db507fe00e46f1403d834a000c01b803d1b6a01ac6e782930072350c6f195d70f96016a035c037007a000c68881a51b6a35742cb833f18d203fca07801d00860f7c002853f0b3e17ac6d9829302a64914458403d807a0014025c49119a900f62cf8004800700dc001804b0b460012001c003000a00f466584a500d500f601e8003006e1504ae787dd0f8600e403d8dbd01fe0fa4630407b807201ec69480370a8236f41f48c612b7e216a01ec003006e0014239806b007a11e46db81af1b360be4683406b800600dc05481110fba1f0c03d8d2901a201ac63040d1800a150429f805527360fb46de85a527bd02a60938d71022e00fa04bd32d195d00fe01b88ed007b00dc00283dd1995000e001847508fa11cc01e81110fba1f0c01f403d807a0ea43e3877d012e02a46f68ca8815300dc02495d325ca35ea04bc037012e574c0028deb1af6166c9984097a75a338201ec0a9006e00f401b80ff1076025a054c037189a574c635403d84923382001c0030f6e1cc43ed95cf007d000e002853d0a7e00f4ae7845708aa000c08385630c8a0f4c1ff8401015231341fa8c6e8153025c01c8ce6812f0f5c002403d8fba1f0c01e803f80b601ec01b8005007e025c9a880ab195e12943cc4097806e339c69a806b81fe35da01fc3a9007231bc1ff8096807b1f743e183a9007e00f401c8c6e807b00fc3ee87c300f600dc07f80391a6a56fc68c82f31b2900e61038004806f03442aa803d006e108c0358039015200dc670812104a6371c01f82271bd5094e06885590072001421680632a6a184491e86cb0be2130460286b10ce504866358d1501523384129812105e63642129c0a919c201ac01c80370ee61cc43ed83a92b9e371c1d78de08243001401b8ded1bd6166cade8d610d9e34c2035c03704a6120c23e8de100d6371c0908deb07fe4ef43e3877d007a34546d88d60824300dc129848308fa3784090800484a702a401b803d08463382035c06b007104863288473275500e60908038840f19040c1c63b141104862aa80d1806e14f429d80d117e60f3429e853b01a2307429e853b01a22fcc01b803d0846048429e853b0a820344608842d006e001424e853d0a7614fc616800519762f246e383ff080237ac6358a8b186a2aac1a18d9082430344090803881a3060c06880050dba2aca0c1c0d1006e00f429d8183010e0bc4103825315dd0bc601e8087006e14ec5138253884600e41a686411bd5081e05b803c8307034401b80050a7e14ec2218183160a2bbc4658039079a103c21782070b3e2bf414f959d082a1d8a0c1c443030600dc01e8005084600e46d0840f1ac5060e054803d0306062467040d18152034400281b90dbe094c244932e84a71e042268a791275034600286dd0baa001429280d0824300dc002853d0a762fcc1e695ec81530bc4221812105e202a401c8005006e1b749f98539075a094c0d681bf0b3e328c27a83ef0eb10eb60548005075a129c01c43ad8a7a14ec1788c1d006e0f345f94039806e00f420f803885e302a401b803d083e108c2aa8dd284ff028404840a9800a129400285eb053e167c12b827f0ca211b48ae80a909ca139c0df8705085e1dacab38a1300220b6444b427f800a17ac13f829f8b3e1b5c321860684ff00dc002825705e210bc13f82530bd6167c14f86df0da206fc38242538a7e14ec1298bee853f00142f5859f053d0bc62f5859f1d9a0a7e33d860684ff17ac002859f0876567439486d107e5095e2aa82c884a714fc29d83cd183504862528004815312643288866806f00143558005006e36f42cd81210c8202a2090c03d016a04846db4037816a00f412982570ef200da130c02f0c91095e6db8739000a12942488ccb048a36d2129c0050b3e02d46db803d04a64e9436f86d70da210846d785eb07e610bc46d4253800a180c33d424588f2573a058c42d00c602c20e1c52102e608040d94121884236ba054c5eb2762568436886df0dae06fc2e896092bb23b3421786b6806f00dc6aa4097a77a025c637403d800a00f463c80a90952324a088c64b02221172054c005007a31e42528677015200142cf803d18f2129436e86d10dbe1b5c64d81bf083a11d464b8c990bd6582463687050c42105c16c8cd2815300142cf803d18f212942a0853b015231b432884b502421b7436886df0dae326c2c081bf083a187464b8ee9180e0f3c2ad84d8824300f463c8005094a) (ReplayFast.packedGroup 6 0x2b345be892703c50206386839d0631002e2d09165001e014c04a8015001600448b786ab097202041f7824a81030fe43ff86190b52041c69d8421010102569e7860707f612e42f340538b42459400792690063190c9e783fb09821cb2005c6ab22de002c02c8253049a16848b2939f0062091c12482911112042c1e08255021a06140298dbf0ee61dec2108749012a40f433a9020812b098404a92e920a9014e81c909d20ae014c6a242559112383c7968eef1dba3b6c029829b0a050926720824904f60a4492288c505cd002e17f800a84930a444ae400b849a45bc12a939f04a6092475c84d11bf21654018926908e63acc1b987730f821f6c125845b084e002c20685e505223ac2124c40704910956974824d04a6095435585a122ca0434323916f24d211cc2108f591b621dcc3bd877f0fb61d241488f4d012a36b41308f470a0e0f8c256845484ab091c8b792e908423e8a129d16f0d56095412f82530d5645bc12a825f018a0bfc787842125d243fa12fc27704be3b2421092e91fe909de76b842125d2404a12fc2fd1d5e10849748f3a84ab09547fb8f3d05fa405a12ac30b04a70be417d8058849b45bc05186ab049a44cc80a82ff1f4d093605186ab049a3c9c768916f05fe3aea126c42122de028c35592e9115644aa051c4b3091e028a125c337088509269748eb8848f16742d891d8848b0bd443f423f852a5032113c59904f502c60ec881e80e301c49cf8e7e80e33fc4177803b1dce43ac05890ed24723c14038842121c501c687592391e0a0614038916d002241bc320829127ee1f1492282430daa1b6cadb8279157102c677390eb0076097405890df080637b441c91810ee618a40718731061102c697490e323121084782403b844600ec7738f7080773d447998597044e3ad40588e1b01d200ec20f824b1eea0b4c7b9422781620f2c79982271ef608fc31480671ea209ec15182930c0225747b9423f9e6602c470d82271ef609742028597052a06fc7a8827b05863d0c149893701c6040407c84670496091c1fe8f72844f190411184f72a42113412885da8447088c75a8f79044e3ccc1118eb51ea209147bd8db10ee61cc47bc939d0022108411f8f74848b3d441118eb51ef202c42cc8641048a4e74934801108423dd42f593f70f8a1064218852f2b6e1ac42bc85b30ba21fa4138872912d509161118eb5044e3de211fc0b11c364ba49fb92c11ee5089e2118f70844746247b88f790162386c7a8841d1eea13746d98f7308020a4c1c141e18dae1602058d39f1ee207847bd8223011a03fc11e8eb50846107c7bc8f7501623dcc1ff8f33098e11cca9084cc8447023c11181e1273e11347b8814306b23ad2111d39f1ee200740f086010bf6503c04781431d6a108c20f8f791eea190c31e93f727d610ec1df8580841707a4ac541e1a73e3dc40558641089a5484113841d1ee907761ca8f6e808307640ee403b84aa097c7994035807600d40208dfa825f04b40978a50835f1f4c03240e1868a0ccc07086430c0218f48aa945f045a135a070c641068a0ccc13d863d0bf618041998345010e19040a184cb08760804395801d281e4554a63868d1a5e24d407093190416155494b41a5869e0d44539416d80ba017c39f41538c8209d2091d3a319e5041604881ff0209048600c8e22822f14445b8411180ba10e2083c5810d6a17ba072c6e10999013e061804e81a345c44c082ff1da603a47e840b59202144c28e8a44815312fc21a8546814b0bcc2b2409d844a030c05e801d04561d3440c809c80d3065c0d080690fdd025e16089d281130e5452a407d9c5a1d0a03dc34914b101ae139827b00c2239a001c0030ed1016e00180e480af000c37b405184e635dc13d4043808601a413a4043a94e4d540f380a51c9500fe02f93188073062c18b88bc806f45940334009894a19ea002c59b0be2162a001c039000600dc0028009007e4dec6d5403f800600246858dc9008600dc202805119a20124ae98dc71dd600fa028c0030012342c6e48043000a025c6e2849105f219dc36f8d9c807f371423a805a8013015c01f8051008601c40028541016a01ac0048deb1b2a378c15f82f308ea339c252841d1bb210b49f38277169d002603580b500ae00fc028804300e200dc2a0840504ba0224004829304f6358444982c31a61002612e8405006a150429e853f00f611d441387b70f7e1ee43e087db0e8e1cd422b8455001600242b4856700fa10348f3834b1b19022621693e704ee2cfa03dc41d1b9d01ae05a8057007e010c01b80050a8214f429f8d191a223454202809708ea32a402484a517c625445f28be707e210b44e54057807e014402180710a7e015c68c8cff0966125c202826500d5015e021807100a2015c24b836280af00fc028804300e214fc02b8d950966125c202806b84ee2d0a02bc00500ae124434d40578232048c17982db197d00fe0d28d0700a236141798ccb007e045c16d8d70807f00140d28ccb094a00fa028c043000a01ac0d28dbd1a0e02d425d8db7199601446da824500ae1f92035c0b500d637ac01b841d09ba3762035c005097602d4021805100f6025c670847500d501ee021840519ba34446f0848319e23572028c0510009010e06880a9020e044403d804280a3124425984c88087048401b8043000600146858dc501fe)) (q (ReplayFast.packedGroup 6 0xd741ab864102a6529c1168137032e0684180843b00d100260268025001a276c0a88091001201340248011093e00b421d89a2805b127c2498473001201140268049002a004426584430c82109c01685dd11c63ee41cd9080805b026c73083191f720fbc2764025808a0134012815500d90096008802d009201340228009020a00cc0128e611f7205640cc907d0d3e0bd48424199809a002402280111cc23ee402480250332107c7314199809a011400480111cc23ee40248405212105667e48e2f080a3f4a019c011005a01240268045001204144d98009009a012401985dd1a3a0bd41768bfb0fa210aa019c04d00120114024802d002a004c00881271f7217ac9fb8c7d084e10bc0198ec31f92108c12b8fd08067114417a82db042a0bb43b98abb0e6200cc7348e590b3e0a7c8c387a4806700cc83d83e9210500ce26384730066427436f829f0e8100ce1f4803321161b7c14f8894820b26cc72d8fc520da36fc3b98b370e623ee49fb92c120cd02261d0824518323f52004c089008a0414004814582a60d72004c105011219040228b2d0112002418e8015020a17ec0a8868d0c8618f402689db010e01240088145045a1ffc42c861f23e20e940cb81a10602079c21d80a9099505161ae8088820b0224026800c81130554022804d009200441a2806d27f202243008105028a04f44708fb9245643820a2c93701663c644d24089808a01340aa806d27f20d140048049002a003c0ac81050122022409e89370166584478c8145099502261a28e072a6a10d40cc945f28122574190927b0522022422284c11985066606d84cb087a0f1a0acc06d068a019c321863d0c0617ec2b986a102b204f470383e307de135a0acca63169a1bf45a5406d8b3201b20aac04502a90026022800906ae055613888a504f5048e56e890f049a093a004c353001e0134022812300ce08e42bc915722b2570c19e804527f2021c301804d009204f44f48009048d048e026800d008a003c091893702aa08e4154856d0af216ec2db81e11ad505560918937078e01340068045018e055403782ad0b5a297c09e415582460f1c026800d020a0a14148917f108d048e007812301a606341b482aa82470d4c19e80450166041402681230bb604f2091c0111f720244024804d093e0b32082c045009a012400a8011001e143416c8123054a08c4a19940d020a07943cd81ff035a02cc0068745067a01fc2eb813d07ee555c25982e6826f0a5c8f885ed02e2247427183808247048c022804d001a0d6a091c2d9002a0044007850d008a01340248123046250cca0681e50f3607fc1ce80b3001a381c09b841b0e1e166445c4137802a004c00791e51c7608dc6534123809a003400a8011001e143403f82d9044219b41b68937008a0134091813707224f7c1a3813c826f0114026841b1e42099c39e82ed048a569c50a4123802a0044007850d00fe0b64110866d126e0db41e38045009a004c0938e0700de036c06f8625050a05548c781991c76087c0918cf30cba0dc409b83850e221564202882902b2086a152c2d9002a0044007850d008a01341528353126e0cf41e3822100fe19b4161806f057e0a1433b8846857f0a941e3804d008a0054008800f0a1a0d4c49b833d00fe0b64110866d0586036c25981ad032e068415f93030d5e0b9e1c88136858704f427f8f20857f0d4c8ac82be854b0a9416c8045009a012414b800d07b50a96026800d05220a9215fc937067a14b409e42a9ab86456420d42a5801e011413d82710b664c9c11d4107885e041a01ac0351b4a38dc0178eca853702cc23f905e850702440ff865884f3021c006824884ef0bac86c425f94ba4a3c53242378af215c411b897084ab13045b742538e2a199c12a88310c5e1bbc12942558cce1bd4378882b1785094e40d86c6849f2a245eb845917a909362a593911231092e0b393108223018c088416d893e05b20f0c6d103c109260eb83450da61b6410781d705b21b8c0df86dd0bfa1814124867d24564554a63813f06bd0926346915483af1b8c0eb81bf0c0a17f436e93ad0a52127c1df867d049202cc1af42498c4a110a117ca2b05822ffa0ebc6d90da6075c107c59903c5075e30286030dc606fc4ff8ea10aaa1134107818d0e0e093c219861d099651c409e814f03ae4f343ad808c841f19f422684cd099623f4291849b097204f4b0c95df0e1105361548707041e08bc19681cf0299045e08b95b6829b05344af4247848e27f40748ef105d23b1a123c78b1c65088e0cb81a103cd078e2e891d8822f563c2ed4071844601c445140d18c8203443168c3280e30bfc052807081a316748b2801501461f9c1ea86410306004491c88370b6616bc788870b046247c4313844c814719049d14095862e2272040c4fb022e2dda029d61716fa145c5af40318062141c4ce403185062fda005d1891dce16849349165001e094c02980310b42459400786ab22de4e7c00a82530016014c04a8247049610ec05184d50996014c04a843b0972179c04a8087070e0fbc30c87ff0a8a16a435080d101020ccc352810b8f3e2442040c87104f60c348c78338801716848b2800f04a6002c029c6db0daa1e1c25c95350e15002e2d09165001e094c9cf824701460f2c0298095010e002c1f183f706fa09d421d92e901024dd444d8e25135e) (ReplayFast.packedGroup 6 0x1a60438b7911d205cc0ff80c1107e4c544148069038e079458f40cf810e04e4067817d0a2e05da0bec0870b9d033e0878139010e05f428b80cf16c2299c03f84fd0c1a18c20bec13909ee01c45b281a50a022ddc0b98b4d03fe021c1e685db1bb6513209cc08700e2043c09c8b8114e6173c439815583920b9209cc071021e13dc043850502722b540aa4139821e04e40e28a6a8273043c04384c102e6057409c834504a6195209cc71304720d4409c87ad0f5e4d645b5415d870e57da09cc68103ea0d441408e3101df049c1c395fa80e301c428e8a4d01a707d451f810e80e301c446c80ef01a6021c5668b8114e61c8c0f58255021e1a040d285cf1c62061c6e540d381a603be0388e57158214745b240d380e223640698a4d033e27440878351157a25ec0d540d380e2236428e8a7302ba0952038c4f70352034c28c8071136a2d7c1ca8a6d027227cc3018b79058249843d8874f08de03ba09cca6d03d606340438b790e4629b40878829027205f498f83b30f5a1ebc4168811168e170c9ab413982724db40fb931f287907de227845f26ce2da2038c0d30a0e146427b8071011a021c0fb8b7316c205d411f41f78c0a0634046843d010e043c0fb807f02ea130410685c3047e29ac5a98b6706a2515a11fd3fb24a2124411f84b0841b2d14059820d048907de0fb82578aea146c59f41f7821e170c31988250f660d1434b407181a61464301807113da02dc5b08b4114ce01dc1a383a280e3034c3018071098229a408781550d0218aa038c0d3098201c45a1815d8d32043a038c0d309ee141c30181f7011e043c2ed835106ba130403884b10d56124409e815d27f501c636f829504ae128c0384257827a057416641f7968a27c40fb860316e507de5358a49021d034e55e81f703522b1c5268ac1079a043c069808f12f62b043bb80910cd601643558e1e81a7043c560808704062b242ed85c5011a21cc55c8f1901a646243a987772a2d07de0d48ac7149a043c55e81f7010e13041a88ac90b8a10f4561871b0fd62afa0d5c1f3021e06aca5e8ac908762afa0fbc10f157a274452683510c6e180c56441ab8e3618a40f980770a9a460a0d4c5130c0629340fb8ac9157a52b4564810f0a9a0d44552419f89822b0a0cac963109e100449640a9916617da024c0a900921322054c1a9037e06ac0ca819f094a4b1406080bd11ae16440a282348093095c02484c125ca067c0ca81a9037e212c05481e684af02f40d481bf099a0a2c54c835681530d5c775835d0d1e533c11680a8849f0a3c67d82ed0279092e1c7824a849b003c21f42478df21422122c3610a3d05b62be816c80c3161c0304121801e0482067c0cf00f108e60fa848a841b161c10642378af2234a10dc791111500a601488de823b0cc408e42199cee272210ac61f08e107c60df8550808f011c26a41dd848a24f20e3c2b91d3905b62b68e8280c315c41354045815e086201fc1b7003a34040228eeb12b64c6401f940f00c605b4230837700c217ec30080e1132a132c9738c7d0599018604681b726320184139895b05b24c641bb84610b32354a0dbcd010d464c6402f806300ba05b425e80451dd6160c1bb801d001a054414b85fb22f6265478d84ca82d30b7c17b8f308003016400082dd06190586449837c806f17ac01b841902d2019c005843b0c821864043801d02c105a6043880d011d05861df86430b7d00de0438011281e00da0acc6431445047e2f895d8821f047c5bd816916fe1c8c0878a47057208541018b231596058404694df015e06dc1cf8b3b068a05640b3952c836f05a45bf810f05722c8c523811f16f6080c04694df042a2b2c1a2835d02b207f40ee410f838e06dc08741c7823e2dec08780a1072a2b2a087cb83072e043a0dbc16916fe047c5bd80a1159649843d8874f14e206dc4fb897901dd06de0b48b7f023e2dec0508acb087a49e45ac410f969605a45bf8723023e2dec0b08a7103ea0ed43d78811292e18cc305810f16b210f44fb4169823e2dec0b48acb01422e0c538808713ee07e40db80e1011a47243d68757169625e450e8b6d09822d8c93483cd03330d7473941698302180c0cc8a70823f047c0e3816913ee021c0b0416994e2047c5c181c723762b2a08fc1c71596152c301821b073e047c523816925be13ac1ca921282d3180c08f8b7f13ee071c0b48aca823f086c1cf860316fe071c565834503e20ae40468b23021232840ac835d023e50341ca95271edd07c630181c7159607c42a5834505621ec440392a884372cec0e38acb02ce152c30188330716144c0ac869c838f0b645c181c714e20d1c15a41c7838e08565bf8a4705722c8c0e4c08d03c9071e16c8b83036e0384aa541b7872e2e0a0ccc16117062b2c043802713ed05865388b8315961c640b085150c1105865c1816113ee10f40b089f716fe0e6493f8b2301a6147438c808d152e02bc3304161838e2dfa087c5c302c2055405085cf01c6291c1a3807712ee072408741618b862dec0aa80e3148e0d1c0b0415582aa29ba0acca7102522b2a0aaca710b86298a09bc583001206da082ca6f13ea01dc5a4409b96120a9c5814069a67e1642026c679299900ce0168db9046900b60438db90e4d00961a38a58802b1aec4a6841880130094022804d009200540098011001e00340a880870012))) (q (q (ReplayFast.packedGroup 6 0x4e7c9ce8153001e0044009831f02821c04773848f001605742658041050e02a400a804d0245027e00684430c86180c31e86cd002e17ec0a88087003a0d7432083bf0996027c3ff802d06ad027e2c0865b046e1b8204dc42915d100ce1149302802f005c00686030cf618f43219269010e00741ae86412bce06f430f87ff0136027c26484b3135209a4019409b825e540402c4017801a180c04383330136005c5f68aeb2a02102204dca3713b228d45e78408802f00343218603078a19ec31e92690bf605441ae8641010e049c27b8693013610ec0b4816b056e01e41d580172b920e940a280c51c52522c285416b803a062c5258935230e253c10485dc82d30034301869308760f14934816900f20adc83c908508460a547774169801a180c1ae83ab2b920e9487f841d21ed049e00686430c060f141ae833302da05ac0bb80b702e6049c03c840902d105de58184af03f257c20b9c3c5016e2e220b6c00d0c060d745808c2b03da02dc38c9273250a2f6c1d5807882d70034301835d0cce2c0c38f80b7250a049c03c816982ce0eac5ee409f8aaa027a0adc1bb03c100ce641855f115e121c24286390abe25cc457402d8af208b40b6400d82a200b40d38231046a081c1ae802d034e00341189269273e0a5c13a8235082a4dda016c35d001a4e7c068803302b61b7c0164033801a4e7c1ae80d1120600ca0b2c1e10d99057e031878682bb132c005944082730234730409f8c86110c67785330bfe17e4030c213098500c60a2843b0e56018431e80310d9a02cc83c899328b63812030c63d08761cac2fd8087037e0a5c46d8ff904fa10ac46680b3050a0e4c0a9822910861ffc3488489034500c630d95c9010e082409c809f0d9a4a0c4ff8031158a0862018c03100c20bbc9d98716828b10ec1478e41028a05ba0aac0b3169a2d1c06f927b1332552a0a0c6f906f22ee43274139852645f2099c153009e265a095c64101a90416199929881ab1664a8f80ab011a00fc0c1826f1c9a033c14e870b05dd009e06a802716c229bc095933b0f5a1d5c1a3812d020a057a095cb8105b22b24013809114de2d84095834706ba00ea093c71f06924b72013c02701aa1132013c053004e03540828126804f14ac2948026824f02340934027804e2b22093c78906ba39ea013cb8101aa27d40138a6e81ab19540938b6101aa2b2409984c1021e1a645b5413396f2014c06a8ac90e4a182432a40d585b204e459c875f024e2d8406a81ff01824c54046940d2b3606cc09987a681ab2e043548719024e2d8432a81f50a5614945bc8b7302d6136c5ab80d5011a566a09cc12716c204e424f8770827305c41ce95f6824f19540938b79021e04e40508615170104e632a810f0e3e2b240298608824f19541a386550a1e53c456482d9170104860fa8e750d09025e04b89dc81e71c1c09f83a722a901ae37d87010e0e1a3c190806a81db4bdc14492f4819b15fc165828c819749a404385db14f6023402991891e32021c2ed849b00160d140654003810e063403783df01e629bc59081f501da10f41018e0716ae2cac066928f0fb21ecc00181650d5e4f3c08782d906fe244c11c40ed810e063403780f314de0234a04955f16f21c948b588030fda014c0909467165603b40058b8104922c42090c08714de0f7ca2f8b6b240e043a079c18d00de049c1ef818d00de03cc0fa808d2812021c2c282b90272381ca2f80d5087a2c744778149227a19fc19781210656073c08d895e82730ae41ef818d00de03cc0438b13027223bc9548803105a185c0874139887a2c64a87810e824f0f7c07981f5024e10f458c8e07067a5312093c0f3024e07d458f860d10525312093c899021d03ce0438a5d0566183431a8823100e1f5c12f843d14da014ca5540ed80a6021c53780e308a652ec15a92370bb22ae409387708137307c04d40d38446160a067c5af27a9032e4b780b320d502c69cf872680ff16e412d82591c1901de28e886280d3075c3724001861a000417a816880a701c416c807109ee01a40408053040202c40b9807f0a2e27e453980cb044202340708ddb169a0f3403b8198819729cc4fc81730402376c5a6808f079a032a03fc08100d2299c4f6810f00fe03cc5a0407f810201c40298069016213f44f68a6716ca01fc456808d25e610ec934861b19da2d045a7807727fe572402240cb80ee397a058c08101622d942808b768163145c2828b5c810301a40408511016227cc0fc80cf0dde032a067c081016201a42888aad13e607e429b876d1789032e187810e8163020403480b1068a043c06580d3137e0db40fc837b0de25312065c10f13ea130456c8b6a816301c40408069098255bc070843b0982043c389801d016226fc4f589ef03ea52c41f087f105aa1ecc36183b2816301c4260810f0a0a02c456c8a68816313dc21d84c1021e1c4c0f9807701622d444d386c3140902c603b84c1021e1c4c10080cb29b62d9c0b980f3056e2c749798b35071a3f740768141015e02c40f3408180d227e40408a73021e06940678b81098210ec5a68b6f29b62d6a067c10f14e629245a6408180d201c404089f916fa033c1a38a72819f07ec392855310161ecca1a83c9164a4bcc472406980e213dc067808102e601a40438b8102ba05544cd4069819e0204029807109ee1444034817302b9) (ReplayFast.packedGroup 6 0x436c15190e8806f00fc16685eb281e106421d8643085e0074300803701ca1ffc0ac85bb099a05940e540358b9610c421790d5089a156c2ac940f0bd61064046801d1df6419401f803b0386061404b820b298e4bc411482d7023e09da017c2cd1df639cc0178043006a019c31e906527ce03a409e80412b9202ca021cefb1ce600bc16685eb01c6583454b80419ce6435c213842d219e04f43de826320c900d673990d7088e00d43e3877d1bda3fa201ac427085a0fa486740319dce00d49cf9189001a0344934939d091e011c0208031021a3a9471e825b1cf101060688042806b49a40688035273e45bc006849b008a3fb43648040808b003402482f7202e011480c4049801a3cfc79e804584ca010201ac0d1001a1b2401a92688073003413d4035a73e003401a805301a209ea01ac49b006a003401c80d121d100e68b780a4806b45bc006804524d2126c01a8038808b09742e0939f00870034020c27b00a500e687582f300b100d617f82f5007500c603f8bb4805b0a144a6402580f60d2c012402b8012162200fc54f018d00662b5807880231d5c3f6882d0242499c02a8010802f005c6148aa315aa309a00bcaa3068e003416c80158122250c01d401382ce0d1c0f78395028e0b1c18983b30dce1ba43d0824a80231c64a859207141a1a042c693e90b4e198c40987350e621dbc00f87fd0c1e015a007c83b294d00361ae800d0c82003c008939f294d0046006864306ba003c1d5863d0bf6054400c821f00220d5a007c00f001a0054221820113fe021c0c0801d06ba19040098019009200240db84bb002e20640a983571c82164c11e83010086024c01580b30bb900ae01a8e61124633ec503877b0e9202e4130856f008a107c2bd4019801e003400a8443040227fc31e80870c8617ec0a8801d06ba006414a8f99036a0d5c0b88cd9013a25c200cc00f001a0054221820113fe18f404386430bf6054400e835d002e4a5c43c88530aee013c13489408027003c0068015088608043209189273e45bc00992690942002c5aa844906ae53340598038802b003421d84cd001a005430c8087001e0b6432186cd009202f48c485fb02a200741ae8019005605ec50c402b81ba006c30c8111026610e200cc00d002a1864043800f05b2190c3668049018646241ae843b003a2fe440c801908c612aa00cc087091a1e540a9809506ad005651d800d0c8600541ae8641087618642fd8151010e007414b802b099a0efc26583570b0200b40ae86b513560062015c015052e00343218619001e0b64366801706ba190421d8151010e0ee41ec800926320b2477594a70152177200cc00d06ba190400c80b3260609a4596401980560054006800f0bf60544321843b0c32005c16c8087003a006498c829703720efc2fa849d0e2d006600a800d001e17ec0a886430c8210ec30c801705b2021c199801900620034043800f05b2005c30c843b0c8605442fd80150056007425d849f077e07c42fa82e08063003430c835d0c86003c00a85fb02a2005c043801d11ba10e42a28031048e16f40a94031801a190c30c801702a2021c00e85fb002a003c46e84390a8a00ac0dc849d0c820b6447b82e28033007414785450d421a9400c402b802a003400785fb02a2190c320843b0c320b64043801d0cf600ac0dc915300123bac69092e5098a26547dc82e0803326ec00c402b80c214c200ac00d087613341ae800d001e190c1ce843b0c32021c00a82691076193c27c8356802b003430c801705224914321835d02a6003c1ce844902a217ec018864108760b64043801d002a2064015835726aa049200ac00d002e0a44321835d001e17ec018843b002a013a015c31f22ca213401580ad27ce104435f91d10dc20f0c11d4031a48a0e7421d861905b2021c00e8009263206b40cb81a102a60c7c01881310a1a213405682af082247440c84031827634849ca8659032610d435f814f0995005e00b83568033233c1e8810a802f003400b835d0456054a00bc019001e0b640068087003a0d74320826900ba017c031917b13c20d5c0a885fb06361a344b88983019a1974a41829701a60674ac6400f801a180c0a8800f07b2005c0048087040a162422180df086a04d408c8115012203ac709895b0976127c0c9829b0632065200bc35d001a05442fd800f001210ec043801d0ab6384c075813506ae045434680110239003e00685fb02a20d7432080170c8618f401884c1001e036c1ab8305002100c600b809f002b05741ab4013801a0d749cf81528023021c00e868d044a25d2007c00d0c82003c21d863d0c86005c04384c10ab600442bb81d929a203f418286788023003431e86430bf60544043801d1432003c2ad801709821554006843b0c86180c31e86cd010e1c04008800b01fa12ac274821480231c0400b800f0aaa0044006863d0c860d74320898302a64e7c3704011801e156c00b84c10aaa003432186030c7a1b341ae864104d200448c48295052612ac04d80308023003c2aa800d0c86180c31e86cd002e0054255801100264e7200ac35d001a190c31e8087003a187c78587fe80230d741348701001e156c00b8555001a190421d86430c0618f43668151010e12ac9ce80112ab20d5c180822d26aa0dd40538296801f003432186030c7a1b3400b85fb06ba1904221809f2312)) (q (ReplayFast.packedGroup 6 0xb404680d100cd00de301800e805b003c0168603003500b6007804d005a170401b82bd021e07145314037945607144e3402d8d82003c0268575005a023c059861b088626cc0aa402d801e01340478575005a044c036402d8c5210ec0b78555006229ec029804121a9006e007804d169a0af45164013858e0cd41c483672715003e02a80b3126e004c112800f058208bc00d8c01005a533c56c8bf0805b08bc1a4800f03f20b0400d8c010cce013c1c486a910be13dc52d87a90f3a02cc49b8013044a07a445482c522b6015c8d594f715e22fd413e889b04820ab200dc00f009e08bc1a4957f05b2011401b8167025254b407494988027003c16081f9045e0d2449b823d01660a645e08055009e0e24163833b14b630043d687a905b200343cb879d008a4e040a583650036530c13e806f2145003e11783492afe02cc0238013008628b41cb800f099e00b40228a2503b6550a007c00d045e011c05989370692004c0218a2d001e504c1ce808b0089003e504800f2b51010e0068ca1073e1acc0e681d902124ab44d68068802708bc023834900860b640094047926e02cc112800d04e20354a63401b858a0b049868bc12afe08bc059801d234a0e54aa180550f5a013c16882cf0f2e059c0a585790afe15c400d811b008e2fc41fc899480af0b141c5816726de1e8c3b2818e80ab290c059401380260112023d303248a085c13e93650621004e01b8013009e011c0a38c4e809f0b045e94013941e004c50b404d8166186c3208603001a531c1a0804f00860134395843b0d9a57240a1805500ae14ac01882cc80af56141a083a529262b7202ac00d2a0249a42ae404d816600343208603298e013c026890e809f02cc32183aa809b0d04ac29434809300342fd8601108a22d4704404782520e3c02d4043941e28ac50b833b145900de54a82c1138d00d600681168043255406289552bde15d4a184003801a00840018599010e56aa001c00d006a008401b80c104f629ec00180491349000e01b80bf052a0084006827b14f6030407c81010b1200c42ba80030dd500de0238345031a00840218e93006d010e0238049008611cc00680310042038c03e4037808e01240068035010e00dc026802714c62d1ca3187210076150c00485831c262d0c8c78232809b003453d4049831a00340188021027a058400680310042000c09e4047801a008413d4043806a133201bc1ff006a00844004035804200d40068043006e50cc0438559041e033c44281048087008401c80870bb600340658049008600d421e8021010e1e240268175008d01362e185c7021d01260068035087a032c026403781a200da021c043016600c401a802102ea039a018c6ab0061010e01a82030042537a01ac00d006a10f401080c10092013c53d80550006010a02ac087004e095c55e404f8092021c0c1829515c501268c48035004201b401a8a7b00921d8400180b2809300d453d8053010e009c0609189015e0084024813d157a074c5314049806a0cf414a80bf0176462407c82030042012412780b280930634190941b049a1fec0a64043a312398201ac00d0042094413d4021801a0234055844b009200d40c680430106021407f80fb0206021c11882730daa1b6c05882790c0a17f4511858b00421a2497a893506d61e0a024c08d006a015402180ff0d46021c041810301f6021461f821b0111008611d8299248a110c024802105062732024c04901cd00d6055800d153a023407f8085031a010c05580b1009e04fc0418087046200d411d93cf0b761c2a01ac08d01fe021402b83e3031a010c05580b1009e003407f80871a3600d202bc08d01fe02140c68043015602c4027813f001a020c07d8103010e0154118806b0e164f3c61f823b0436463a02ac0ab001a2a7201ad5950069013e0068321248a03cc026c9ff0069012626080d6808f27fc18a4043810e36e407f86df046100fe096836f001a00ea01bc6410f2600be16685eb005600d401b802f0c82177c121844d088e1ca4217842d2b6e23c40bc85af0ba2108c38586b11ce623cc0c48f0d0d160262017c037005600bc0ea88e0806f00dc01a801d00560b342f58099044e00fc22684470c0e10bc2188729016645cc1058229023e282a01fc02b131200de01a802b059a026401b802f126e18a403393e7008500de3208936806b026416685eb2c1a0634043802b152e05d47499405084e10b405988f1027a05e42cc842312d6174c8679045047a16cc81584cb095a1f22015c2cd0bd600d4043818d020603ec055808d0896020c04289b70e1200dc217843d085a491404c80b3008e00fc30383bf05b2078426684cb00564d1201fc56d0b3e4364139890704760c8c4974037806a0b342f5808d010602ac2258085136e1c2408182d3007e02ac83284430e764fdc2f5808d0106112c04289b70e1203ec0818087006e04fc02486b12b3a4f3c7f4827312960c8c0ee40498ab21e342c08157064e084201bc73b031a00da01fc73b089606340398047016600de19092f50e06035c25b84f0806b0b342e582cd085a00dc06a8035007e011e0b184231616436a01fc037059a035401a8431085e00fc03991c1016500fe16685eb281e106401b80d5006a11349738073007e0f94022caf10582275a021c04108463b1c7708efd05463c0a020d06b1fda) (q (ReplayFast.packedGroup 6 0xa421c81d1000a267c26440058e52001400480a102fe49a40069155007d000e000801300860024934800d000a1ca405086e50006288c2da800680270044004800124d200340028729014215e435680a31d1e19342f88651009e13244cf84bf2b46003400340118002005430286b1096200442179555006d004600084b1001218140ad400784e6009c09c837d000e2af400e80210ea22c5a002c001001200142588605002a18940ad40058e5200142fe8605002a1894981897f008e1ccc0154005801a17f40008729002a00cc3128e8f000a0042000c00924d21b7c1c380a1002600e402580011ade006400b4001800200f2009c00904fd003e2648009802a00340188009040e007c01a86710cde00dc8aa801306aa003c01d82bb01920284025801b01e21d2c3c78050806b00240068031003e081c294803e80631aac004c5290142003401884c1003e00d413983e3001a0024022804d00361a1c0528916806b04ac01a4009801200d4024401f8a52007c1a2835d005d0146a7c82a08007166c0f140018002000a00bc001002d00ee000941680430004abf401f80160004050800d2312181404695ab003e07f4000808d001a0d14010803b2902518a01ec001007900d600080348037006c00740398522491400a4003800600e2024c00d0091013e000872e808f45640d74041800203d2015c00d28be463c18185bd288e0c92012c00b0082000400a93cf27aa36e4012800d22aa22a4aca802a808300049e793d5006215540208024808b00c4020c00d007f01240174025800230fc6dc8015007e189406f800d22e649ec012403f801600042ed803f021e003401385551b72014c4c7403f8002003411e808d0bb626ca015c04d11790046008827a803f0004006801f1365009e0008040802b000400a40258522215a010c045004e0104087835d068a1c6c1608ad5008e0b6401081292a321a6401d8147005604dc0e080248007000c01f4013802603b2026c00300a1001600980048097000c4de40498006050a023c003044100a60098028808b000c1b64043802620da020c003078d00f600192188073000c4e0403780261872016c003041100ae00189ee804b000c4f240218006274200ec00313d1005600184468027000c00e40118b3e012c103800d153a00042aa85590006007400895db088e567436893fb144610bc08f4011840e003454e800310b600042aa85591a6e503c00e8c7d002213249d286d114460b3400688370ca62642008c001082a36e2007c0031ad9002e001800108990026001821c800f0004004800d000e1a1c00a400997fe2a541a88bff05b230041cb8007002e199454a800f076207d462187ab0dde203c28b87b4800f001c001844c800f2ffc0038af1152a130434c8bf0800f2a540038bf5014230043538bff0a0a199c65e40078016001c60080a115e22a542608bf10d322ffa003c00b09822fc40048007152a2ffc3898149001e0d4400880ef01ed001e0038a9480232ffc3898a9503e625844b2800f0d0e561c4d387ad0f6601d4008400b84da00260018a28800f003c57881f50e321b0471a83b50f62000c03b8a288003180c00586190002001c21c81df0876021c00e86010bf60efc009800911aa2132009c00b010e003430c8001000e10e4009801d0c86077c024843b0bf618041df8021006251c4011d155005d004e00586190c86021c00e843b0bf618041df8581006200340008007087203740ef90a5011a019c0328013126613ca009c00700160034018808d00ce01940008d1b0042002c30c8001000e10e40e881d903620234018843b0c82021c0118139002602d415e80708047003c2ee4021801600c4321800d0c320004003843901ba03640ef843b0c82021c00e8bdf099a132c0338657050e00f424684b52696118c2c0897d136609ec03280811266004c5fc8020803702dc0124007804600344c4800d0c82190c005843b010e00742f58023281e106430c8601077e050c8d381070066006c0058031004617ac21d86430c8218642138001010e0074314800d0c02001c09e940f02860efc01793eb0b01001e11e800f20ca41b483384411026205c398877d000e36fc7e24023811a000432080230062003409e80e1000219040118031001600344d980530026180409e85eb0876190c30c8087003a14d427089350679008e0078641000218a400685751cb641b483386831f89004e2a49123080a18e2005c00b0026003c0008629001a19044c489b300a627fc7e88e6521321a0c8434013806200340058989000218a4320844319f604f4424855500a6152489184050d064422005c641273e021c0068013001627fc2e5885b0bb9004e4ff885b0055002e320800d010e216c320808d0c060034139800b00264a1c00dc087281e038445b40138c860eac15b83548017021c6b64001810e00340008e410016019ca128022800318640098643005a006c04685bd28b2021c0319319003a003430080490ffe091c34885f1000100b62c084b902bd006e009808d0c82021c006819a8027004c32080388027003400994090062019a009c619001a036c98183ef22b2190c30084d6801f000c006800f009a00b4020837d13d207e4059917d04fa0a1401b839314c22cbc00d917b03be03848e487a90f3a53dc162832900262c9a020c00f009a) (ReplayFast.packedGroup 2 0x1600942aa8009002200049e29269001a00bc264801100020b4c0068009133e4552000c60500020054009803700220024934800d0e5202840018701000e10e400281df0eba0cbc264804107d600b40114007802a004c02183ef001d001600186d10c0a000400a8013006e004400680090e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32525 : (runProg 6 (evenMask 217) (s32525,get4 s32525 0) p32525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7253 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4806,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R Z5787 u100 100),Z1822,Z1822⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6719,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z167,(R Z4044 u124 124),(R Z7527 u88 88),Z167⟩,⟨(R Z1046 u22 22),(R Z4965 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2153,Z6039,Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6829,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4338,Z7720,(R u104 Z394 104)⟩,⟨(R u26 Z1309 26),(R Z5176 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u38 Z2353 38),(R Z6190 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3253 127),Z6978,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨Z1496,Z5311,Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6450,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,Z7119,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7319 u88 88),(R u65 Z28 65)⟩,⟨Z940,(R Z4861 u100 100),Z940,Z940⟩,⟨(R u38 Z1933 38),Z5847,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2849 127),Z6739,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4108 u76 76),Z7568,(R u65 Z227 65)⟩,⟨(R Z1154 u31 31),(R Z5038 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2176 108),Z6092,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3124,Z6862,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4440,Z7783,(R u65 Z450 65)⟩,⟨Z1377,Z5219,Z1377,Z1377⟩,⟨Z2378,Z6242,Z2378,Z2378⟩,⟨(R u63 Z3272 63),Z7013,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,Z4700,Z709,Z709⟩,⟨Z1536,Z5481,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6519,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3593,Z7148,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7412,(R u1 Z45 1)⟩,⟨Z972,Z4898,Z972,Z972⟩,⟨(R u104 Z2076 104),(R Z5872 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z6761 u82 82),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u86 Z287 86),Z4160,Z7629,(R u86 Z287 86)⟩,⟨(R u32 Z1202 32),Z5066,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2269 108),Z6120,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3177,(R Z6901 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨(R u32 Z1401 32),(R Z5270 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6311,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R Z7052 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R Z4736 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5614 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3642,(R Z7191 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R Z7500 u88 88),(R u65 Z117 65)⟩,⟨Z988,(R Z4925 u76 76),Z988,Z988⟩,⟨Z2112,Z5991,Z2112,Z2112⟩,⟨Z2965,(R Z6797 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z349,Z4206,Z7663,Z349⟩,⟨(R u26 Z1293 26),(R Z5128 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨Z3222,(R Z6947 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z590 u44 44),(R Z4577 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,Z5295,Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z6387 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z7094 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),Z4767,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,Z5704,Z1770,Z1770⟩,⟨(R u49 Z2713 49),Z6659,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3703,(R Z7223 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7262 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4810,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1873 38),Z5822,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z6723,Z2806,Z2806⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4052 u76 76),(R Z7536 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R (R Z4992 u76 76) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2157 u44 44),Z6050,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3057 127),Z6836,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,Z7737,(R u1 Z414 1)⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨Z2358,(R Z6198 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6984,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5439,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2539 113),Z6459,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3519,Z7125,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7332,(R u65 Z32 65)⟩,⟨Z950,(R Z4865 u100 100),Z950,Z950⟩,⟨(R Z2001 u40 40),Z5851,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4116 u76 76) u124 124),Z7580,(R u65 Z238 65)⟩,⟨Z1174,(R Z5044 u76 76),Z1174,Z1174⟩,⟨Z2182,(R Z6103 u82 82),Z2182,Z2182⟩,⟨(R u63 Z3128 63),Z6878,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4454,Z7804,(R u26 Z471 26)⟩,⟨Z1388,Z5243,Z1388,Z1388⟩,⟨Z2386,Z6255,Z2386,Z2386⟩,⟨(R u127 Z3293 127),Z7031,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,Z4712,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5492 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,Z7162,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7430,(R u65 Z66 65)⟩,⟨Z976,Z4902,Z976,Z976⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5955,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2921 49),Z6768,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4172,Z7639,(R u15 Z308 15)⟩,⟨Z1273,Z5070,Z1273,Z1273⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6130,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3200,(R Z6906 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R Z4508 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5274 u100 100),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7067,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),(R Z4747 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5643,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,Z6591,Z2667,Z2667⟩,⟨Z3661,(R (R Z7205 u82 82) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R Z7504 u88 88),(R u65 Z128 65)⟩,⟨Z1004,(R Z4931 u76 76),Z1004,Z1004⟩,⟨Z2122,Z6007,Z2122,Z2122⟩,⟨(R u26 Z2980 26),(R Z6805 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z365,Z4238,Z7682,Z365⟩,⟨(R u26 Z1297 26),Z5137,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2340,Z6160,Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z6953 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4582 u100 100) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1470 u31 31),Z5299,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2518 49),(R Z6399 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩,⟨⟨Z758,(R Z4774 u100 100),Z758,Z758⟩,⟨Z1788,(R Z5771 u100 100),Z1788,Z1788⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6690,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3710,(R Z7228 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7269 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4834,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5828,Z1912,Z1912⟩,⟨(R u63 Z2821 63),(R Z6731 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4072 u76 76),(R Z7543 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5014 u76 76) u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 Z2165 108),Z6062,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3068 u124 124),Z6844,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4358,Z7755,(R u1 Z426 1)⟩,⟨(R Z1363 u31 31),Z5191,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u38 Z2362 38),(R Z6211 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨Z696,Z4678,Z696,Z696⟩,⟨(R u26 Z1507 26),Z5451,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2545 49),Z6479,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,Z7131,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7350,(R u1 Z37 1)⟩,⟨Z961,Z4879,Z961,Z961⟩,⟨(R u104 Z2007 104),Z5859,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2881 u54 54),(R Z6751 u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u38 Z251 38),Z4124,Z7589,(R u38 Z251 38)⟩,⟨(R Z1180 u88 88),(R (R Z5052 u76 76) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),Z6108,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z6886,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,Z4466,Z7837,Z492⟩,⟨Z1393,Z5250,Z1393,Z1393⟩,⟨(R Z2395 u102 102),Z6279,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,(R Z7040 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z718,Z4720,Z718,Z718⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5499,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2623 113),Z6540,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3618,(R (R Z7174 u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),Z7450,Z88⟩,⟨Z980,(R (R Z4911 u76 76) u100 100),Z980,Z980⟩,⟨Z2084,(R Z5962 u82 82),Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6784,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4180,Z7644,(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z5092 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6135,Z2300,Z2300⟩,⟨(R u118 Z3208 118),(R Z6911 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4562 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1413 32),Z5286,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2478 u40 40),(R Z6359 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R Z7083 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),Z4751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1725 38),(R Z5668 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2680,Z6614,Z2680,Z2680⟩,⟨Z3672,(R (R Z7211 u82 82) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4026,(R Z7512 u88 88),Z141⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4935 u76 76) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2135,Z6026,Z2135,Z2135⟩,⟨Z3008,Z6818,Z3008,Z3008⟩⟩,⟨⟨(R Z377 u40 40),(R Z4248 u124 124),Z7689,(R Z377 u40 40)⟩,⟨(R u26 Z1301 26),(R Z5154 u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,(R Z6172 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6959,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4624,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,Z5303,Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6411,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),Z4779,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,(R Z5776 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z6699,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3724,(R Z7237 u82 82),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7291 u82 82),(R u65 Z24 65)⟩,⟨Z922,Z4845,Z922,Z922⟩,⟨(R Z1922 u102 102),(R Z5835 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4096 u76 76),(R Z7561 u88 88),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5020 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2172,Z6079,Z2172,Z2172⟩,⟨(R Z3094 u44 44),Z6852,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,Z7765,(R u65 Z441 65)⟩,⟨Z1370,Z5214,Z1370,Z1370⟩,⟨(R u38 Z2366 38),(R Z6223 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7000,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z704,Z4692,Z704,Z704⟩,⟨(R u32 Z1516 32),(R Z5469 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6494,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3578,Z7141,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7396,(R u1 Z41 1)⟩,⟨Z967,Z4890,Z967,Z967⟩,⟨Z2029,(R Z5866 u124 124),Z2029,Z2029⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6755 u82 82),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R Z268 u22 22),Z4140,Z7597,(R Z268 u22 22)⟩,⟨(R u32 Z1191 32),Z5058,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2223 108),(R Z6115 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),Z6893,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4488,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z5255,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2400 u102 102),Z6291,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3324,(R Z7044 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z722,Z4728,Z722,Z722⟩,⟨Z1659,(R Z5506 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6556,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7180 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R Z7489 u88 88),(R u1 Z102 1)⟩,⟨Z984,(R (R Z4919 u76 76) u124 124),Z984,Z984⟩,⟨Z2107,(R Z5975 u88 88),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6793 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,Z7651,(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),(R Z5100 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨(R u118 Z3217 118),Z6929,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z582,(R Z4568 u100 100),Z582,Z582⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5290 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6370 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3436,(R Z7087 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z748 79),Z4761,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5681,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6619,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3688,(R Z7216 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z161,Z4034,(R Z7521 u88 88),Z161⟩,⟨(R Z1021 u88 88),(R Z4960 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2143,Z6031,Z2143,Z2143⟩,⟨(R (R Z3015 u90 90) u124 124),Z6823,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u104 Z383 104),Z4322,Z7702,(R u104 Z383 104)⟩,⟨(R u26 Z1305 26),Z5166,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2349,(R (R Z6179 u82 82) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z6971,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,Z5307,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6434,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4783,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1814 u100 100),(R Z5783 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 Z2781 118),Z6713,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3739,(R Z7245 u82 82),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7254 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4807,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1828,(R (R Z5788 u100 100) u124 124),Z1828,Z1828⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6720,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z173,Z4046,(R Z7528 u88 88),Z173⟩,⟨(R Z1048 u22 22),(R (R Z4981 u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2154,Z6040,Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6830,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4342,Z7727,(R u104 Z397 104)⟩,⟨(R u26 Z1312 26),Z5177,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2354,(R Z6191 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z6979,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨Z1497,(R Z5312 u124 124),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6454,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7320,(R u65 Z29 65)⟩,⟨Z941,(R Z4862 u100 100),Z941,Z941⟩,⟨(R u38 Z1942 38),(R Z5848 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2850 127),Z6740,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4110 u76 76),Z7569,(R u65 Z232 65)⟩,⟨(R Z1155 u31 31),(R Z5039 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2177 108),Z6098,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3125 63),Z6870,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4444,Z7791,(R u65 Z452 65)⟩,⟨Z1381,(R Z5220 u124 124),Z1381,Z1381⟩,⟨Z2380,Z6244,Z2380,Z2380⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7015,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z710,(R Z4704 u124 124),Z710,Z710⟩,⟨(R u86 Z1546 86),Z5488,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2575 113),Z6522,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,Z7149,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7422,(R u65 Z62 65)⟩,⟨Z973,(R Z4899 u124 124),Z973,Z973⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5883,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6763 u82 82),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z4164,Z7631,(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),Z5067,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6122,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3196,(R (R Z6903 u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z513 15),Z4502,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R Z5271 u100 100),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6327,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4738 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5615 u100 100) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z6567,Z2664,Z2664⟩,⟨Z3644,(R (R Z7202 u82 82) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R Z7501 u88 88),(R u65 Z118 65)⟩,⟨Z989,(R (R Z4927 u76 76) u100 100),Z989,Z989⟩,⟨Z2113,Z5994,Z2113,Z2113⟩,⟨Z2966,(R Z6798 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z353,Z4208,Z7666,Z353⟩,⟨(R u26 Z1294 26),Z5131,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2331,Z6156,Z2331,Z2331⟩,⟨(R u118 Z3223 118),(R Z6948 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4578 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1464,(R Z5296 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R Z6390 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,Z7095,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),Z4769,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1785,(R Z5761 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2718 49),Z6663,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3704,(R Z7224 u82 82),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7264 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4811 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1880 38),Z5823,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2814 63),Z6727,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4054 u76 76),(R Z7538 u88 88),(R Z190 u100 100)⟩,⟨(R u86 Z1057 86),(R Z4998 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2162 u44 44),Z6054,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),Z6838,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4350,Z7740,(R u1 Z415 1)⟩,⟨Z1357,Z5187,Z1357,Z1357⟩,⟨(R u38 Z2359 38),(R Z6199 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3260 127),Z6988,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,(R Z4668 u124 124),Z692,Z692⟩,⟨(R u32 Z1503 32),Z5440,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2540 113),Z6462,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z7127,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7333,(R u65 Z34 65)⟩,⟨Z951,(R (R Z4866 u100 100) u124 124),Z951,Z951⟩,⟨(R Z2002 u40 40),(R Z5852 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2866,Z6747,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z239 65),(R Z4118 u76 76),Z7584,(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5047 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,(R Z6104 u82 82),Z2187,Z2187⟩,⟨(R u63 Z3140 63),Z6880,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4456,Z7807,Z472⟩,⟨Z1389,Z5244,Z1389,Z1389⟩,⟨Z2387,Z6256,Z2387,Z2387⟩,⟨(R u127 Z3298 127),Z7033,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z715,(R Z4714 u124 124),Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5493,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,Z7167,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7433,(R u65 Z68 65)⟩,⟨Z977,(R Z4903 u124 124),Z977,Z977⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5958,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2932 49),Z6776,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,Z7640,(R u15 Z309 15)⟩,⟨Z1274,(R Z5071 u124 124),Z1274,Z1274⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6131,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3201 u54 54),(R Z6907 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R (R Z5275 u100 100) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2454,(R Z6351 u88 88),Z2454,Z2454⟩,⟨Z3392,Z7071,Z3392,Z3392⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4748 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨Z2669,Z6598,Z2669,Z2669⟩,⟨Z3663,(R (R Z7206 u82 82) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R Z7508 u88 88),(R u65 Z129 65)⟩,⟨Z1005,(R Z4932 u76 76),Z1005,Z1005⟩,⟨Z2125,Z6015,Z2125,Z2125⟩,⟨(R u26 Z2981 26),Z6806,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z367,Z4240,Z7684,Z367⟩,⟨(R u26 Z1298 26),(R Z5150 u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2341,Z6166,Z2341,Z2341⟩,⟨(R u63 Z3234 63),(R Z6955 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4584 u100 100) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1471 u31 31),Z5300,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7104,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z759 15),Z4776,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R (R Z5772 u100 100) u124 124),Z1789,Z1789⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6691,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3716,(R Z7229 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7271 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4835,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5829,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z6732,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R (R Z4082 u76 76) u100 100),(R Z7545 u88 88),Z194⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5017 u76 76) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2166 108),Z6063,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3082,Z6847,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),Z4360,Z7756,(R u65 Z434 65)⟩,⟨(R Z1364 u31 31),Z5209,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2363 38),(R Z6218 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3265 63),Z6995,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z697,Z4680,Z697,Z697⟩,⟨Z1510,(R Z5466 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6482,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7352,(R u1 Z38 1)⟩,⟨Z964,Z4886,Z964,Z964⟩,⟨(R u104 Z2009 104),Z5863,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z6752 u82 82),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R u38 Z256 38),Z4130,Z7593,(R u38 Z256 38)⟩,⟨(R u32 Z1187 32),(R Z5053 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2217 108),Z6110,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),(R Z6887 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,Z4468,Z7839,Z503⟩,⟨Z1394,Z5251,Z1394,Z1394⟩,⟨(R Z2396 u102 102),Z6280,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3319,(R Z7041 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z719,(R Z4722 u124 124),Z719,Z719⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5503,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2624 113),Z6546,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3619,(R Z7176 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u76 76),Z7458,(R u1 Z91 1)⟩,⟨Z981,(R Z4914 u76 76),Z981,Z981⟩,⟨Z2090,(R Z5963 u82 82),Z2090,Z2090⟩,⟨(R u113 Z2947 113),Z6789,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4182 u124 124),Z7646,(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),Z5095,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨(R u118 Z3211 118),(R Z6913 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4564 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5287,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6362 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3432,(R Z7084 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),Z4753,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,(R Z5669 u100 100),Z1736,Z1736⟩,⟨(R (R Z2694 u100 100) u124 124),Z6615,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3680,(R (R Z7212 u82 82) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z156,Z4028,(R Z7513 u88 88),Z156⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4936 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2136,Z6027,Z2136,Z2136⟩,⟨(R Z3012 u124 124),Z6819,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z378 u40 40),Z4250,Z7693,(R Z378 u40 40)⟩,⟨(R u26 Z1302 26),(R (R Z5155 u100 100) u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,(R Z6174 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z6960,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,Z5304,Z1483,Z1483⟩,⟨(R u113 Z2528 113),Z6414,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),Z4780,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,(R Z5779 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2743 113),Z6706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,(R Z7238 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7308 u88 88),(R u65 Z25 65)⟩,⟨Z927,Z4846,Z927,Z927⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4098 u76 76),(R Z7563 u88 88),(R u65 Z221 65)⟩,⟨Z1130,(R Z5029 u76 76),Z1130,Z1130⟩,⟨(R u108 Z2173 108),Z6087,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3095 u44 44),Z6855,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4368,Z7767,(R u65 Z446 65)⟩,⟨Z1371,Z5215,Z1371,Z1371⟩,⟨Z2367,(R Z6224 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z7001,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,Z4694,Z706,Z706⟩,⟨(R u26 Z1519 26),(R Z5470 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2569 113),Z6495,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3579,Z7142,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7400 u88 88),(R u1 Z42 1)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨(R u104 Z2064 104),(R Z5869 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u118 Z2886 118),(R Z6756 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u86 Z276 86),Z4142,Z7601,(R u86 Z276 86)⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨(R u108 Z2224 108),(R Z6116 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),Z6895,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4492,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5256 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6292,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7045 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z723,(R Z4732 u124 124),Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6558,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R Z7185 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R Z7490 u88 88),(R u1 Z104 1)⟩,⟨Z985,(R Z4920 u76 76),Z985,Z985⟩,⟨Z2108,Z5978,Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4194,Z7656,(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z5101,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨(R u118 Z3218 118),Z6931,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z586,(R Z4572 u100 100),Z586,Z586⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5291,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6371 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3437,(R Z7089 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),Z4764,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u100 100),(R Z5691 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6620,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3697,(R Z7217 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z164,Z4038,(R Z7522 u88 88),Z164⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4962 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2144,Z6032,Z2144,Z2144⟩,⟨(R Z3016 u90 90),Z6825,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u104 Z386 104),Z4324,Z7704,(R u104 Z386 104)⟩,⟨(R u26 Z1306 26),Z5173,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2350 38),(R Z6182 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),Z6972,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R Z5308 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z6435,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),Z4800,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R (R Z5784 u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6714 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3741,(R Z7247 u82 82),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z7256 u82 82),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4808,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1834,Z5818,Z1834,Z1834⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6721,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z179,Z4048,(R Z7530 u88 88),Z179⟩,⟨(R u86 Z1051 86),(R Z4987 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2155,(R Z6046 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6831,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4344,Z7729,(R Z400 u88 88)⟩,⟨(R u26 Z1314 26),Z5179,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u38 Z2356 38),(R Z6194 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,Z4658,Z689,Z689⟩,⟨Z1499,(R Z5433 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6455,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,Z7122,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z7321,(R u65 Z30 65)⟩,⟨Z948,(R Z4863 u100 100),Z948,Z948⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z5849,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z2852 127),Z6742,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4112 u76 76),Z7577,(R u65 Z233 65)⟩,⟨Z1168,(R (R Z5040 u76 76) u124 124),Z1168,Z1168⟩,⟨(R u108 Z2178 108),Z6099,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3126 63),Z6871,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z4450,Z7793,Z455⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨Z2381,Z6246,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7023,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨(R (R Z1549 u90 90) u96 96),Z5490,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,Z6530,Z2594,Z2594⟩,⟨Z3596,Z7151,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7424,(R u65 Z63 65)⟩,⟨Z974,Z4900,Z974,Z974⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5915,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2912,(R Z6765 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4168,Z7633,(R Z295 u102 102)⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6126,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3198 u54 54),(R Z6904 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z517 15),Z4504,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5272 u100 100),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),(R Z4739 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5616 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6579,Z2665,Z2665⟩,⟨Z3649,(R (R Z7203 u82 82) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u100 100),(R Z7502 u88 88),(R u65 Z126 65)⟩,⟨Z990,(R Z4929 u76 76),Z990,Z990⟩,⟨Z2115,Z5995,Z2115,Z2115⟩,⟨Z2977,(R Z6802 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z356,Z4228,Z7674,Z356⟩,⟨(R u26 Z1295 26),Z5134,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2338,Z6158,Z2338,Z2338⟩,⟨Z3226,(R Z6949 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4579 u100 100),Z618,Z618⟩,⟨(R Z1468 u31 31),Z5297,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2514 49),(R Z6391 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),Z4771,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R Z5768 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R Z7226 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7266 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4812,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6728,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4062 u76 76),(R Z7540 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z4999 u76 76),Z1075,Z1075⟩,⟨(R u108 Z2163 108),Z6055,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z6840,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4354,Z7744,(R u1 Z421 1)⟩,⟨Z1361,Z5189,Z1361,Z1361⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3261 127),Z6989,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,Z4672,Z694,Z694⟩,⟨(R u32 Z1504 32),(R Z5441 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2543 49),Z6463,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,Z7128,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7340,Z35⟩,⟨Z952,(R Z4867 u100 100),Z952,Z952⟩,⟨(R u104 Z2004 104),Z5853,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2877,(R Z6748 u82 82),Z2877,Z2877⟩⟩,⟨⟨Z244,(R Z4120 u76 76),Z7587,Z244⟩,⟨(R Z1177 u88 88),(R Z5048 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6882,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4460,Z7812,(R u26 Z475 26)⟩,⟨Z1390,(R Z5245 u124 124),Z1390,Z1390⟩,⟨Z2390,Z6259,Z2390,Z2390⟩,⟨(R (R Z3316 u96 96) u124 124),Z7035,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z716,(R Z4716 u124 124),Z716,Z716⟩,⟨(R u32 Z1617 32),Z5495,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2621 113),Z6538,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,Z7169,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7443,(R u65 Z70 65)⟩,⟨Z978,(R Z4904 u76 76),Z978,Z978⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5959,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6778,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4176,Z7642,(R u15 Z320 15)⟩,⟨Z1277,Z5072,Z1277,Z1277⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6132,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3202 u54 54),(R Z6908 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),Z4512,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1411 32),(R Z5276 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6354 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3395,Z7074,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4749 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z5649,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2670,Z6599,Z2670,Z2670⟩,⟨Z3665,(R (R Z7207 u82 82) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R Z7509 u88 88),(R u65 Z130 65)⟩,⟨Z1006,(R Z4933 u76 76),Z1006,Z1006⟩,⟨Z2133,Z6018,Z2133,Z2133⟩,⟨(R u26 Z2984 26),Z6814,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z375 u40 40),Z4242,Z7686,(R Z375 u40 40)⟩,⟨(R u26 Z1299 26),(R Z5152 u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z6956 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4586 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5301 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,Z7106,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z760 15),Z4777,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,(R Z5773 u100 100),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6692,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3719,(R Z7234 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7279 u82 82),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z4837,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1919 u102 102),(R Z5830 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z6733,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4084 u76 76) u100 100),(R Z7553 u88 88),(R u1 Z200 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5018 u76 76) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2167,Z6067,Z2167,Z2167⟩,⟨Z3086,Z6848,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4362 u124 124),Z7758,(R u65 Z437 65)⟩,⟨(R Z1366 u31 31),Z5210,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2364,(R Z6219 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6997,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5467 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2550 49),Z6483,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7359,(R u1 Z39 1)⟩,⟨Z965,(R Z4887 u124 124),Z965,Z965⟩,⟨(R u104 Z2010 104),(R Z5864 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6753 u82 82),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u38 Z260 38),Z4132,Z7594,(R u38 Z260 38)⟩,⟨Z1188,(R (R Z5054 u76 76) u124 124),Z1188,Z1188⟩,⟨(R u108 Z2218 108),Z6112,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4476 u100 100),Z7841,(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5252,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2398 u102 102),Z6283,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z7042 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z720,(R Z4724 u124 124),Z720,Z720⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5504 u124 124),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7177 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,Z7467,(R u1 Z92 1)⟩,⟨Z982,(R Z4917 u76 76),Z982,Z982⟩,⟨Z2104,(R Z5964 u82 82),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6790,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4184 u124 124),Z7648,(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),Z5098,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,Z6138,Z2312,Z2312⟩,⟨(R u118 Z3212 118),(R Z6914 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4566 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5288,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6363 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3433,(R Z7085 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z746 79),Z4755,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5670 u100 100) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2695 u124 124),Z6616,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3684,(R (R Z7214 u82 82) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z158,Z4030,(R Z7514 u88 88),Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4956 u76 76) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2141,Z6028,Z2141,Z2141⟩,⟨(R (R Z3013 u90 90) u124 124),Z6820,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z379 u40 40),Z4252,Z7694,(R Z379 u40 40)⟩,⟨(R u26 Z1303 26),(R Z5156 u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,(R Z6175 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z6967,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5305 u124 124),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6418,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4781,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1812 u100 100),(R Z5780 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z6707,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,(R Z7240 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R Z7309 u88 88),(R u65 Z26 65)⟩,⟨Z938,(R Z4847 u124 124),Z938,Z938⟩,⟨(R u38 Z1929 38),Z5843,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4100 u76 76),(R Z7565 u88 88),(R u65 Z225 65)⟩,⟨Z1135,(R Z5033 u76 76),Z1135,Z1135⟩,⟨(R u108 Z2174 108),Z6090,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3096 u44 44),Z6859,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4424,Z7772,(R u65 Z447 65)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u38 Z2368 38),(R Z6230 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3270 63),Z7006,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z707,Z4696,Z707,Z707⟩,⟨(R u86 Z1534 86),(R (R Z5471 u100 100) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2570 113),Z6499,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3589,Z7144,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7410 u88 88),(R u1 Z43 1)⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨(R u104 Z2065 104),Z5870,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z6758 u82 82),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4150 u100 100),Z7604,(R u86 Z281 86)⟩,⟨(R u32 Z1199 32),(R Z5063 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2225 108),Z6118,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),Z6897,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4496,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1399 32),Z5257,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6302,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R Z7049 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R Z4733 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6559,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R (R Z7188 u82 82) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R Z7491 u88 88),(R u65 Z115 65)⟩,⟨Z986,(R Z4922 u76 76),Z986,Z986⟩,⟨Z2109,Z5982,Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4196,Z7657,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),(R Z5117 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨(R u118 Z3220 118),Z6945,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4574 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5293,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u104 Z2500 104),(R Z6379 u88 88),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3439,(R Z7091 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1763 u102 102),Z5692,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6626,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3699,(R Z7218 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z165,Z4040,(R Z7523 u88 88),Z165⟩,⟨Z1023,(R Z4963 u76 76),Z1023,Z1023⟩,⟨Z2145,(R Z6034 u82 82),Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u124 124),Z6826,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z390,(R Z4330 u100 100),Z7708,Z390⟩,⟨(R u26 Z1307 26),Z5174,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2351,(R Z6186 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z6973,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4644 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,Z5309,Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6438,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4801,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1817,(R Z5785 u100 100),Z1817,Z1817⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6717 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3756,(R Z7248 u82 82),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7261 u82 82),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4809,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6722,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4050 u76 76),(R Z7535 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R (R Z4989 u76 76) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2156,(R Z6047 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6835,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4346,Z7733,Z406⟩,⟨Z1341,Z5183,Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R Z6195 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4660,Z690,Z690⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6458,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z7124,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7331,(R u65 Z31 65)⟩,⟨Z949,(R Z4864 u100 100),Z949,Z949⟩,⟨Z1977,(R Z5850 u124 124),Z1977,Z1977⟩,⟨Z2855,Z6744,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4114 u76 76) u124 124),Z7578,(R u65 Z237 65)⟩,⟨Z1171,(R Z5041 u76 76),Z1171,Z1171⟩,⟨Z2181,(R Z6102 u82 82),Z2181,Z2181⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4452,Z7795,Z459⟩,⟨Z1387,(R Z5237 u100 100),Z1387,Z1387⟩,⟨Z2384,Z6252,Z2384,Z2384⟩,⟨(R u127 Z3292 127),Z7026,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z713,Z4710,Z713,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6531,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7426,(R u65 Z65 65)⟩,⟨Z975,(R Z4901 u124 124),Z975,Z975⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5954,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6767,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4170,Z7634,Z300⟩,⟨(R u26 Z1236 26),Z5069,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6128,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z3199 u54 54),(R Z6905 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4506 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5273 u100 100),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6347,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4741 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5634,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,Z6587,Z2666,Z2666⟩,⟨Z3651,(R (R Z7204 u82 82) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u100 100),(R Z7503 u88 88),(R u65 Z127 65)⟩,⟨Z996,(R Z4930 u76 76),Z996,Z996⟩,⟨Z2121,Z5999,Z2121,Z2121⟩,⟨(R u26 Z2978 26),(R Z6803 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z359,Z4234,Z7677,Z359⟩,⟨(R u26 Z1296 26),Z5135,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z6951 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4580 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1469 u31 31),Z5298,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2515 49),(R Z6398 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),Z4772,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,(R Z5769 u100 100),Z1787,Z1787⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6671,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3708,(R Z7227 u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7268 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4828 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6730,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4064 u76 76),(R Z7542 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R (R Z5013 u76 76) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2164 108),Z6058,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),Z6842,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4356,Z7745,(R u1 Z424 1)⟩,⟨(R Z1362 u31 31),(R Z5190 u124 124),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2361,(R Z6203 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3263 127),Z6991,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R u26 Z1506 26),(R Z5444 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),Z6478,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7342,(R u1 Z36 1)⟩,⟨Z960,Z4876,Z960,Z960⟩,⟨(R u104 Z2006 104),Z5857,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6750 u82 82) u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z247,Z4122,Z7588,Z247⟩,⟨(R Z1179 u88 88),(R Z5051 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),Z6107,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6884 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4464 u124 124),Z7814,(R u26 Z478 26)⟩,⟨Z1392,(R Z5248 u100 100),Z1392,Z1392⟩,⟨Z2393,Z6264,Z2393,Z2393⟩,⟨Z3317,(R (R Z7039 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z717,Z4718,Z717,Z717⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5496,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6539,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,Z7171,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3942,Z7444,(R Z87 u82 82)⟩,⟨Z979,(R Z4906 u76 76),Z979,Z979⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6783,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4178,Z7643,(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),Z5090,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨(R Z3203 u54 54),(R Z6909 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4560 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1412 32),Z5285,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2477 u44 44),(R Z6355 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R Z7082 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1724 38),Z5651,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2671,Z6607,Z2671,Z2671⟩,⟨Z3670,(R (R Z7209 u82 82) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,Z4024,(R Z7511 u88 88),Z139⟩,⟨Z1016,(R Z4934 u76 76),Z1016,Z1016⟩,⟨Z2134,Z6019,Z2134,Z2134⟩,⟨Z2997,Z6817,Z2997,Z2997⟩⟩,⟨⟨(R Z376 u40 40),Z4244,Z7688,(R Z376 u40 40)⟩,⟨(R u26 Z1300 26),(R Z5153 u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,(R Z6170 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z6958 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4588 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,Z5302,Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4778,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1808,(R Z5775 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6698,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R Z7235 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z7289 u82 82),(R u65 Z23 65)⟩,⟨Z917,(R Z4839 u100 100),Z917,Z917⟩,⟨(R Z1920 u102 102),Z5831,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6734 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4092 u76 76),(R Z7556 u88 88),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5019 u76 76) u100 100) u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2169,Z6071,Z2169,Z2169⟩,⟨Z3093,Z6850,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u124 124),Z7763,(R u65 Z440 65)⟩,⟨Z1369,(R Z5212 u100 100),Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R Z6222 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),Z6998,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z703,(R Z4688 u124 124),Z703,Z703⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5468 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2551 49),Z6490,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7374,(R u1 Z40 1)⟩,⟨Z966,Z4888,Z966,Z966⟩,⟨(R u104 Z2013 104),Z5865,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2884 u40 40),(R Z6754 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z4138,Z7596,(R u38 Z262 38)⟩,⟨(R u32 Z1190 32),(R Z5055 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2219 108),(R Z6114 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),Z6890,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4484,Z7850,(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),Z5254,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2399 u102 102),Z6290,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3323,(R Z7043 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5505,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7178 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3980,Z7487,(R u1 Z100 1)⟩,⟨Z983,(R Z4918 u76 76),Z983,Z983⟩,⟨Z2105,(R Z5974 u88 88),Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6792,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4186,Z7649,(R u79 Z340 79)⟩,⟨Z1287,Z5099,Z1287,Z1287⟩,⟨Z2314,Z6139,Z2314,Z2314⟩,⟨(R u118 Z3214 118),(R Z6916 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4567 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z5289,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u104 Z2494 104),(R Z6367 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3434,(R Z7086 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5671 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2696 u100 100),Z6618,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3686,(R Z7215 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z159,Z4032,(R Z7519 u88 88),Z159⟩,⟨(R Z1020 u82 82),(R Z4959 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2142,Z6030,Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u124 124),Z6821,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z380,Z4320,Z7696,Z380⟩,⟨(R u26 Z1304 26),Z5165,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R (R Z6178 u82 82) u88 88),Z2348,Z2348⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6970,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,Z5306,Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z765 15),(R Z4782 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),(R Z5782 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z6708,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3737,(R Z7244 u82 82),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7317 u88 88),(R u65 Z27 65)⟩,⟨Z939,(R Z4860 u100 100),Z939,Z939⟩,⟨(R u38 Z1931 38),Z5846,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4104 u76 76),Z7567,(R u65 Z226 65)⟩,⟨Z1142,(R (R Z5034 u76 76) u124 124),Z1142,Z1142⟩,⟨(R u108 Z2175 108),Z6091,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3097 u44 44),Z6860,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4432 u100 100),Z7773,(R u65 Z449 65)⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨Z2377,(R Z6231 u82 82),Z2377,Z2377⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7012,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z708,Z4698,Z708,Z708⟩,⟨(R u86 Z1535 86),(R Z5472 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6518,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7411,(R u1 Z44 1)⟩,⟨Z971,Z4895,Z971,Z971⟩,⟨(R u104 Z2066 104),(R Z5871 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u118 Z2896 118),(R Z6760 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4152 u100 100),Z7611,(R u86 Z285 86)⟩,⟨(R u32 Z1200 32),Z5065,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2241,Z6119,Z2241,Z2241⟩,⟨Z3175,Z6900,Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4498,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1400 32),(R Z5269 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6310,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3335,(R Z7050 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z727 15),(R Z4734 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5613 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z6560,Z2645,Z2645⟩,⟨Z3641,(R Z7190 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R Z7497 u88 88),(R u65 Z116 65)⟩,⟨Z987,(R Z4924 u76 76),Z987,Z987⟩,⟨Z2110,Z5990,Z2110,Z2110⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z4202,Z7659,(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5124,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨(R u118 Z3221 118),(R Z6946 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4576 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6386 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7092 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨Z2700,Z6627,Z2700,Z2700⟩,⟨Z3701,(R Z7219 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z166,(R Z4042 u124 124),(R Z7525 u88 88),Z166⟩,⟨(R Z1044 u22 22),(R (R Z4964 u76 76) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2146,(R Z6035 u82 82),Z2146,Z2146⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),(R Z4332 u100 100),Z7711,(R u104 Z392 104)⟩,⟨(R u26 Z1308 26),Z5175,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,(R Z6187 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6974,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1495,(R Z5310 u124 124),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6446,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),(R Z4803 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,(R (R Z5786 u100 100) u124 124),Z1821,Z1821⟩,⟨(R u118 Z2790 118),Z6718,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3758,(R Z7249 u82 82),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32525 ok32525)
