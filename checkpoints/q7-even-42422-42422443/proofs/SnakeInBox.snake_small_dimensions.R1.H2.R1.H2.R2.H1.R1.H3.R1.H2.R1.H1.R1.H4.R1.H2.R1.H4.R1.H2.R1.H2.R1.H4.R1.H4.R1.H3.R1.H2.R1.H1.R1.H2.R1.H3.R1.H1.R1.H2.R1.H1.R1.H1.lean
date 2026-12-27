import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667980976156) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 909817291058266148) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241820755) (lf 120957285662756) (lf 6241820755) (lf 6241820755)) (lf 16577781975)) (node (node (lf 10403029131) (lf 136351119769646) (lf 10403029131) (lf 10403029131)) (node (lf 12685041829) (lf 1004410481391730744) (lf 12685041829) (lf 12685041829)) (node (lf 53332555816989) (lf 134153036005436) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 14161436819) (lf 123159664394326) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 1099000919389798492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852564517) (lf 3326247)) (node (node (lf 1319067) (lf 990866691188293640) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442438) (lf 108861046964236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040943791) (lf 3195235))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601226) (lf 1004410480183771174) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 64327672045589) (lf 120957419880486) (lf 64327672045589) (lf 64327672045589)) (lf 141303956185273)) (node (node (lf 85771571798154) (lf 9150449853951027707962) (lf 85771571798154) (lf 85771571798154)) (node (lf 101717107859607) (lf 909834883244310596) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218709) (lf 134154512400466) (lf 139103322218709) (lf 139103322218709)) (lf 8658067553)) (node (node (lf 12416376969) (lf 119860995244116) (lf 12416376969) (lf 12416376969)) (node (lf 139100906021021) (lf 7231862342004387381256) (lf 139100906021021) (lf 139100906021021)) (lf 15638257831) (lf 3359035)) (node (node (lf 4362346525) (lf 1004400582834143244) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139599) (lf 8560172032700990390284) (lf 44535523139599) (lf 44535523139599)) (lf 132507124957392) (lf 3195253))) (node (node (node (lf 1006706695) (lf 102265856147496) (lf 1006706695) (lf 1006706695)) (node (lf 4093943821) (lf 13289119814) (lf 4093943821) (lf 4093943821)) (node (lf 135804116164807) (lf 107763548586026) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 7600842263877932630150) (lf 117660629778496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526455) (lf 1004418178912763974) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 8560280139982768406578) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 14698127515) (lf 138553498501216) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 6936777487219280986120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 132506789404841) (lf 3162439)) (node (node (lf 1315106069458231300) (lf 122606686879764) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 53331750412305) (lf 14093533204) (lf 53331750412305) (lf 53331750412305)) (lf 16846315731) (lf 85771570872336))) (node (node (node (lf 9740061023700435124228) (lf 117659019165736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1826924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 134152364916786) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719037)) (node (node (lf 114909770817673) (lf 1835104) (lf 114909770817673) (lf 114909770817673)) (node (lf 1531963) (lf 1004418179583852624) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 3195157)) (node (node (lf 121508719730843) (lf 122609640030271) (lf 121508719730843) (lf 121508719730843)) (node (lf 15302557893) (lf 7231862344203410636812) (lf 15302557893) (lf 15302557893)) (lf 16040943787) (lf 3178841)) (node (node (lf 1035927981531652230) (lf 120952655151124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 127550597431316) (lf 1728595) (lf 1728595)) (lf 16980582645) (lf 123154966773776)))) (node (node (node (node (lf 155659) (lf 9150404801462079504412) (lf 155659) (lf 155659)) (node (lf 101716168319113) (lf 945846088077295652) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995624981) (lf 7231952429390097743908) (lf 51132995624981) (lf 51132995624981)) (lf 2039929)) (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (node (lf 16443220153) (lf 1004417078461595704) (lf 16443220153) (lf 16443220153)) (node (lf 53332555767837) (lf 13154222148) (lf 53332555767837) (lf 53332555767837)) (lf 2105535)) (node (node (lf 1243039678052057092) (lf 136354072559706) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 134155384815724) (lf 68723839311931) (lf 68723839311931)) (lf 15638241445) (lf 3162411)) (node (node (lf 1826977) (lf 74774039224328) (lf 1826977) (lf 1826977)) (node (lf 1486246156383641610) (lf 120955675049996) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8855513644349823500462) (lf 3211625))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022219) (lf 1004400584847409194) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470319301) (lf 6936777503711955402790) (lf 134704470319301) (lf 134704470319301)) (lf 1121531563521933496)) (node (node (lf 3154255887) (lf 123157785346106) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 990899676537126980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520916) (lf 15570141288) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658034753)) (node (node (lf 12349341846) (lf 138552693194836) (lf 12349341846) (lf 12349341846)) (node (lf 16980091037) (lf 93467615510536) (lf 16980091037) (lf 16980091037)) (lf 16577781927) (lf 3408193)) (node (node (lf 6510092321) (lf 1004411577950584844) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 1044925280483049492) (lf 114912858300559) (lf 114912858300559)) (lf 1990771) (lf 3252619))) (node (node (node (lf 4765048839) (lf 7822284270745919422504) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865924620) (lf 13556768842) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 999917328870719638) (lf 127554758180906) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298289549712696230074)) (node (node (lf 44531361882121) (lf 136352327729216) (lf 44531361882121) (lf 44531361882121)) (node (lf 136902151184567) (lf 108858899685446) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 8560172056890246201400) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3187075)) (node (node (lf 14698111115) (lf 8043735292514105196622) (lf 14698111115) (lf 14698111115)) (node (lf 141300197728441) (lf 9002857859474782650376) (lf 141300197728441) (lf 141300197728441)) (lf 136904835899561) (lf 3342663)) (node (node (lf 1368103) (lf 97862910623764) (lf 1368103) (lf 1368103)) (node (lf 1513271052884099088) (lf 16375513108) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727597867123) (lf 9150341744470226436112))) (node (node (node (lf 1188972292932182022) (lf 138549740404776) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1378164161762451474) (lf 1004406082942500914) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003542139091) (lf 111063023042616) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975676)) (node (node (lf 936836693155233928) (lf 116562057658446) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550600218) (lf 1099000918584492112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990887) (lf 3391773)) (node (node (lf 121508719730829) (lf 738665112055087112) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554259588) (lf 91268860657676) (lf 125358554259588) (lf 125358554259588)) (lf 1126030764498567338) (lf 3391835)) (node (node (lf 57727112241189) (lf 134155384815636) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512453668838203410) (lf 91270471270436) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104664461525) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 1044925280483532836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241820741) (lf 1044925280752042020) (lf 6241820741) (lf 6241820741)) (lf 66528306077753)) (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036562610) (lf 122607895412792) (lf 134153036562610) (lf 134153036562610)) (node (lf 12839366271999406669852) (lf 13556875338) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056383)) (node (node (lf 1237127) (lf 136355548954736) (lf 1237127) (lf 1237127)) (node (lf 4362575901) (lf 6567671468958578475016) (lf 4362575901) (lf 4362575901)) (lf 1099005867796758692) (lf 3506479)) (node (node (lf 1826971) (lf 122604941901836) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 7231925394598193938444) (lf 129206509461643) (lf 129206509461643)) (lf 13577312605488510992464) (lf 3244397))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 128655344099466) (lf 1099000916034355242) (lf 128655344099466) (lf 128655344099466)) (node (lf 134155184283858) (lf 828753598149492774) (lf 134155184283858) (lf 134155184283858)) (lf 8389615707)) (node (node (lf 9731956871) (lf 138550948364346) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 107759388057668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 7305757427780161077298) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050873)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 97865662087176) (lf 516151) (lf 516151)) (lf 66527500738601) (lf 3522881)) (node (node (lf 15100813469) (lf 1004418175020449804) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 91266713174036) (lf 113813078204559) (lf 113813078204559)) (lf 7852679219) (lf 3219847))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 14094426194) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 8560090984400371990570) (lf 6510272597) (lf 6510272597)) (lf 68727329235005)) (node (node (lf 10035389081661512728584) (lf 136352327729216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953526441) (lf 1004417079669555274) (lf 12953526441) (lf 12953526441)) (node (lf 1013431976714698912) (lf 945863681135755332) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178761)) (node (node (lf 51129237069845) (lf 9298113889528636407886) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231119008) (lf 738667307118788620) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1080992019110461608) (lf 3260747)) (node (node (lf 96218610196615) (lf 122608700391444) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595473) (lf 1098981670956531732) (lf 132505178595473) (lf 132505178595473)) (lf 13724936103172250681428) (lf 102264245534736))) (node (node (node (lf 9731907717) (lf 1425454) (lf 9731907717) (lf 9731907717)) (node (lf 16308953267) (lf 1004413779524010034) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 134152767569976) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609204125884)) (node (node (lf 1812111379) (lf 138552290541646) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 1044950569250971730) (lf 102816351084699) (lf 102816351084699)) (lf 7315726437) (lf 3473695)) (node (node (lf 990895282651873420) (lf 882780300131205128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468229559387742214) (lf 8560036924712169029644) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7584211023) (lf 3277149)) (node (node (lf 31338833158153) (lf 12819136548) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 97867541135396) (lf 120410819158163) (lf 120410819158163)) (lf 9298276040563618513108) (lf 8265096187314162008080)))) (node (node (node (node (lf 80273610948740) (lf 113260167282716) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044936279962468488) (lf 1098983323445657636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5704818709) (lf 101166210285606) (lf 5704818709) (lf 5704818709)) (lf 136905775554793)) (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 990895278490615868) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 13959528528) (lf 123709890977949) (lf 123709890977949)) (lf 1958111)) (node (node (lf 14429642899) (lf 119860592590926) (lf 14429642899) (lf 14429642899)) (node (lf 12953559227) (lf 738665108095533064) (lf 12953559227) (lf 12953559227)) (lf 6912794663) (lf 3178809)) (node (node (lf 1564815) (lf 765688908842614796) (lf 1564815) (lf 1564815)) (node (lf 128657491845258) (lf 8560090967907697573900) (lf 128657491845258) (lf 128657491845258)) (lf 132507192074449) (lf 3457393))) (node (node (node (lf 13221601413) (lf 95668786282536) (lf 13221601413) (lf 13221601413)) (node (lf 7315218469) (lf 12819333180) (lf 7315218469) (lf 7315218469)) (node (lf 1761367) (lf 1044926380263669798) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 13892706443) (lf 9298276008120105762874) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 909835982755938374) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 8117450195821876772914) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 6107389979) (lf 136354072559706) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 114358336749576) (lf 1564855) (lf 1564855)) (lf 13282160193960349040680) (lf 3227973)) (node (node (lf 12953329809) (lf 1099000914021089292) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125265038) (lf 12616957972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662547) (lf 3359103))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 15570108511) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248956272724) (lf 114361155321906) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139105067245789)) (node (node (lf 114908697059465) (lf 1687630) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 111063493083210) (lf 16711622825) (lf 16711622825)) (node (lf 942181) (lf 9003056064037875679324) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 51131384569869) (lf 9150666041026793046100) (lf 51131384569869) (lf 51131384569869)) (node (lf 178127595151364) (lf 1044912086343385100) (lf 178127595151364) (lf 178127595151364)) (lf 7315742795) (lf 3195219)) (node (node (lf 819750800968704134) (lf 122609505796116) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131955422773392) (lf 107759387836436) (lf 131955422773392) (lf 131955422773392)) (lf 16712114419) (lf 9150449830861283524624))) (node (node (node (lf 5033271307) (lf 119858445107246) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322962) (lf 990889780932476978) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956382669815962) (lf 115461338054716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007727)) (node (node (lf 12013723795) (lf 131955623329876) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 1098993770618060882) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7852630117) (lf 3260709)) (node (node (lf 778273) (lf 909801897895477256) (lf 778273) (lf 778273)) (node (lf 126458200178887) (lf 97865930522636) (lf 126458200178887) (lf 126458200178887)) (lf 16175194343) (lf 3473761)) (node (node (lf 10920940896786378440740) (lf 891817740586237988) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1089988771796639890) (lf 108862657576996) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16712130775) (lf 7084306414808068325404))))) (node (node (node (node (node (lf 155653) (lf 95667980976156) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 1004413778584485924) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933445) (lf 127554355527716) (lf 5704933445) (lf 5704933445)) (lf 16577781943)) (node (node (lf 11476770955) (lf 9150539919346505515054) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 891813887665029176) (lf 16443220147) (lf 16443220147)) (node (lf 51133398294557) (lf 114362363281476) (lf 51133398294557) (lf 51133398294557)) (lf 2105591)) (node (node (lf 945853788618670227) (lf 131955757547606) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1548349) (lf 127556167499880) (lf 1548349) (lf 1548349)) (lf 6778560549) (lf 3375401)) (node (node (lf 1319063) (lf 1044940126038065160) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 111060070252556) (lf 1663051) (lf 1663051)) (lf 16040911055) (lf 3309923))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 1004411579695415334) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 127554489745446) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284712)) (node (node (lf 85771370446980) (lf 1523770) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 936856481008582724) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890928797) (lf 127558113624156) (lf 123709890928797) (lf 123709890928797)) (lf 8658067521)) (node (node (lf 12416458889) (lf 123159530176596) (lf 12416458889) (lf 12416458889)) (node (lf 12953559197) (lf 7305649318299359805448) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 3391803)) (node (node (lf 6509830173) (lf 1004403881369075724) (lf 6509830173) (lf 6509830173)) (node (lf 61028331806791) (lf 1044912086612508684) (lf 61028331806791) (lf 61028331806791)) (lf 140753663541456) (lf 3277173))) (node (node (node (lf 1543577607) (lf 9297996775047603634216) (lf 1543577607) (lf 1543577607)) (node (lf 7315365925) (lf 13288333382) (lf 7315365925) (lf 7315365925)) (node (lf 118211661586583) (lf 108863060230186) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 990900776048754758) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 990889781804892210) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 12550627475) (lf 136355548954736) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 801715507710803976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835915945) (lf 3211591)) (node (node (lf 11342749829) (lf 1564692) (lf 11342749829) (lf 11342749829)) (node (lf 62127843434513) (lf 14764703764) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699) (lf 6715371526736136437776))) (node (node (node (lf 1188959098322862084) (lf 123156577386536) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 16376127604) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 103366441533496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224522429)) (node (node (lf 720655664502898824) (lf 1966192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 990906273606893648) (lf 33539064487979) (lf 33539064487979)) (lf 1925349) (lf 3277077)) (node (node (lf 103914654638221) (lf 630578720997998600) (lf 103914654638221) (lf 103914654638221)) (node (lf 14228693124) (lf 8560027917512914272268) (lf 14228693124) (lf 14228693124)) (lf 16846250187) (lf 3211609)) (node (node (lf 1384489) (lf 127550328922132) (lf 1384489) (lf 1384489)) (node (lf 12470512453668972429395) (lf 1099005860212703252) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 136905641205973) (lf 131951059927056)))) (node (node (node (node (lf 1161938600137375748) (lf 102265050841116) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521160357) (lf 1004418176631062564) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135158341) (lf 828752498637864996) (lf 64327135158341) (lf 64327135158341)) (lf 66528440295481)) (node (node (lf 11476885643) (lf 7822284278442500816950) (lf 11476885643) (lf 11476885643)) (node (lf 16443187365) (lf 1004418177973239864) (lf 16443187365) (lf 16443187365)) (node (lf 68725987057693) (lf 134153572876356) (lf 68725987057693) (lf 68725987057693)) (lf 2056439)) (node (node (lf 10182981046450943836164) (lf 131956428636256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124061) (lf 630578715964833800) (lf 4094124061) (lf 4094124061)) (lf 16443547845) (lf 3391789)) (node (node (lf 1269911) (lf 1098983321566609416) (lf 1269911) (lf 1269911)) (node (lf 1486246157188947978) (lf 127552744914956) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 1974385) (lf 3260777))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (node (lf 102266259726474) (lf 1004403883382341674) (lf 102266259726474) (lf 102266259726474)) (node (lf 134705007206597) (lf 801732000385220646) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315186360)) (node (node (lf 5301739535) (lf 136351925076026) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1044942878508122180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 134155988795496) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8657969249)) (node (node (lf 12349259912) (lf 119861129461846) (lf 12349259912) (lf 12349259912)) (node (lf 1135012671898730652) (lf 6789167505832317108232) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15503777959) (lf 3440961)) (node (node (lf 1319069) (lf 909804096918732812) (lf 1319069) (lf 1319069)) (node (lf 131405666967751) (lf 1098968476816801812) (lf 131405666967751) (lf 131405666967751)) (lf 7986913395) (lf 3449251))) (node (node (node (lf 9597689991) (lf 9298023796645367906344) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 14966931530) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 11409391658) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 10035172900632860393480) (lf 138551351017536) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639145) (lf 1098987173548294214) (lf 12416639145) (lf 12416639145)) (node (lf 141302345474257) (lf 1044936275868319800) (lf 141302345474257) (lf 141302345474257)) (lf 3219847)) (node (node (lf 14698373275) (lf 8265096221399022469198) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 882780301003620360) (lf 869299194305118368) (lf 869299194305118368)) (lf 136905372803241) (lf 3162443)) (node (node (lf 30239724216359) (lf 122607492284436) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890756624) (lf 882806686598234132) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 68727597867109) (lf 95667175669776))) (node (node (node (lf 1188972292932182020) (lf 9150539916047970631720) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1378164162030886930) (lf 1004410480989077554) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 121510733439131) (lf 114361557975096) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513900345000124)) (node (node (lf 936836693155217544) (lf 117661569302606) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648939) (lf 990907373118521426) (lf 103916399648939) (lf 103916399648939)) (lf 1990891) (lf 3490077)) (node (node (lf 846764701413228684) (lf 860280996443275272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468229559387799623) (lf 6567788564747913576460) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8389533805) (lf 3490139)) (node (node (lf 31338833174537) (lf 860280998322323492) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 7231871364596804927524) (lf 120410953392339) (lf 120410953392339)) (lf 16980549861) (lf 123154966773776)))) (node (node (node (node (lf 1138823) (lf 8855301932278463594524) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 105014367191076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7852499029) (lf 93469628776486) (lf 7852499029) (lf 7852499029)) (lf 8121131065)) (node (node (lf 1155085) (lf 119858981978166) (lf 1155085) (lf 1155085)) (node (lf 134152768077988) (lf 882808887433527356) (lf 134152768077988) (lf 134152768077988)) (node (lf 105181121531399715726983196) (lf 115462680232016) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2023663)) (node (node (lf 1499287) (lf 138555109113976) (lf 1499287) (lf 1499287)) (node (lf 8389140541) (lf 7231754255613330292744) (lf 8389140541) (lf 8389140541)) (lf 1892455) (lf 3162419)) (node (node (lf 1237135) (lf 738667311078342668) (lf 1237135) (lf 1237135)) (node (lf 128657491869899) (lf 7305712370893166362636) (lf 128657491869899) (lf 128657491869899)) (lf 13577380161132323242064) (lf 3285391))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064422538) (lf 12819251250) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134154714497220) (lf 8560172046994641551398) (lf 134154714497220) (lf 134154714497220)) (lf 8389615675)) (node (node (lf 11745239183) (lf 9150539925943575281722) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 122608700719172) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8117414167024857743410) (lf 1826911) (lf 1826911)) (lf 17249050865)) (node (node (lf 1946378251) (lf 138552827412566) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 101164197019656) (lf 516143) (lf 516143)) (lf 66528037642281) (lf 3547567)) (node (node (lf 1319057) (lf 990868890211549196) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125297862) (lf 11408850964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7718199347) (lf 3375485))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 14966997074) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120885333) (lf 101167015591986) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672658419804)) (node (node (lf 10035389081661512712200) (lf 9150539929242110165056) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1581241) (lf 1004418179181199434) (lf 1581241) (lf 1581241)) (node (lf 1153045214564941984) (lf 8560280149878373056580) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211529)) (node (node (lf 33537050976269) (lf 9150566961834990714964) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 747674506507747340) (lf 1613893) (lf 1613893)) (lf 1117020816129425576) (lf 3211601)) (node (node (lf 127005338443943) (lf 108858027065364) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353681) (lf 945863679390810132) (lf 132506252353681) (lf 132506252353681)) (lf 13724918087124272316500) (lf 105562780467216))) (node (node (node (lf 11342520453) (lf 113261375242286) (lf 11342520453) (lf 11342520453)) (node (lf 12550824083) (lf 936846585403932722) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 107764756545596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056891)) (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 115461539594322) (lf 138001260109995) (lf 138001260109995)) (lf 7852597349) (lf 3490079)) (node (node (lf 990895282853224588) (lf 891817738707189768) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027736550504854511622) (lf 747674511205515276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584210991) (lf 3293533)) (node (node (lf 57728185999397) (lf 1004400584444756004) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 101166076067876) (lf 120410953375891) (lf 120410953375891)) (lf 2023543) (lf 8855391997673941401616)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 1099000915631702052) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7852433429) (lf 103365233573926) (lf 7852433429) (lf 7852433429)) (lf 136905775456441)) (node (node (lf 702640716170477700) (lf 9150539923744552026166) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 1044940129527726140) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 134154378182736) (lf 139103053766869) (lf 139103053766869)) (lf 1958079)) (node (node (lf 12282159239) (lf 131955220676686) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187741) (lf 9126969352) (lf 106115557187741) (lf 106115557187741)) (lf 16040927463) (lf 3211577)) (node (node (lf 1826959) (lf 9395757068) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212746) (lf 801717706734059532) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 141303419314385) (lf 3482023))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (node (lf 4093992973) (lf 13154902084) (lf 4093992973) (lf 4093992973)) (node (lf 5839151175) (lf 97867943788586) (lf 5839151175) (lf 5839151175)) (lf 16980599003)) (node (node (lf 11745222791) (lf 1572928) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 1004417079401119814) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 8560172053591711318066) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 10537361555) (lf 138553095848026) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 127552476479496) (lf 1564847) (lf 1564847)) (lf 13282196222757368004648) (lf 3260741)) (node (node (lf 15100813457) (lf 105014366601236) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 13153894420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515) (lf 3383707))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 15571083368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189122443133012) (lf 115460666966066) (lf 189122443133012) (lf 189122443133012)) (lf 139105067245757)) (node (node (lf 88520417976457) (lf 1736788) (lf 88520417976457) (lf 88520417976457)) (node (lf 2039993) (lf 122609103372362) (lf 2039993) (lf 2039993)) (lf 942183) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 9298276022413756923988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221260487139332) (lf 1098955282677137420) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7315742763) (lf 3227987)) (node (node (lf 1035927981531660455) (lf 115461539381268) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1080987069898670224) (lf 990907372917112852) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104664576213) (lf 1179664))) (node (node (node (lf 5033287691) (lf 123156980039726) (lf 5033287691) (lf 5033287691)) (node (lf 12685090995) (lf 1044940128856637490) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 120958896275516) (lf 1810525) (lf 1810525)) (lf 1007711)) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1099000918718709842) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315693637) (lf 3309861)) (node (node (lf 221207) (lf 945860934235734024) (lf 221207) (lf 221207)) (node (lf 117661570228358) (lf 101164465455116) (lf 117661570228358) (lf 117661570228358)) (lf 16175194319) (lf 3490145)) (node (node (lf 10920940896786378440712) (lf 891802892548751396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089990970819895442) (lf 111061680865316) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16712130743) (lf 92369446043676))))) (node (node (node (node (node (lf 90119) (lf 7084369465202851627036) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 936838888822538276) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852433491) (lf 11006738468) (lf 7852433491) (lf 7852433491)) (lf 16577650871)) (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 1004411580903374904) (lf 16443138213) (lf 16443138213)) (node (lf 68725718605853) (lf 120959433146436) (lf 68725718605853) (lf 68725718605853)) (lf 2105583)) (node (node (lf 1243008891726479364) (lf 136353804124246) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362575931) (lf 127550597431391) (lf 4362575931) (lf 4362575931)) (lf 16443580645) (lf 3424553)) (node (node (lf 1319055) (lf 1044909887320743944) (lf 1319055) (lf 1319055)) (node (lf 1486246157188972619) (lf 114358605185036) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16040911023) (lf 3342691))) (node (node (node (lf 1409392645) (lf 136349911810076) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 990883183862710310) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785989) (lf 11140956198) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360888)) (node (node (lf 85771571798148) (lf 116560715481146) (lf 85771571798148) (lf 85771571798148)) (node (lf 100617327796375) (lf 945863680263340100) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 14764834908) (lf 139103322218653) (lf 139103322218653)) (lf 8658034801)) (node (node (lf 101165808402568) (lf 131955623329876) (lf 101165808402568) (lf 101165808402568)) (node (lf 16980123837) (lf 7453223270889304653832) (lf 16980123837) (lf 16980123837)) (lf 16040911015) (lf 3350935)) (node (node (lf 4362346513) (lf 882782499154460684) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 747687700647411732) (lf 114912858300615) (lf 114912858300615)) (lf 1153054011731804368) (lf 3309941))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (node (lf 7315169293) (lf 14966898758) (lf 7315169293) (lf 7315169293)) (node (lf 135804116066455) (lf 111062083518506) (lf 135804116066455) (lf 135804116066455)) (lf 16846250171)) (node (node (lf 9346855575561) (lf 123158187999296) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515703) (lf 1044943972181205062) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 1044932977333436466) (lf 1843297) (lf 1843297)) (lf 9482761497348356702400)) (node (node (lf 14698111123) (lf 138554572243056) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 7231970428395444469768) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905372803301) (lf 3227975)) (node (node (lf 15369314469) (lf 778260) (lf 15369314469) (lf 15369314469)) (node (lf 62128917192721) (lf 15570108436) (lf 62128917192721) (lf 62128917192721)) (lf 16309182643) (lf 7084306408210998558736))) (node (node (node (lf 9740061023700435124228) (lf 131952670539816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 63225610002451) (lf 16375513183) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825607806998102042) (lf 107764488110136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139104664395965)) (node (node (lf 936828446616682632) (lf 2031736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94902964506261946789871642) (lf 114356457824336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1990885) (lf 3293461)) (node (node (lf 121506840682637) (lf 74773166194696) (lf 121506840682637) (lf 121506840682637)) (node (lf 15302434948) (lf 738667311950757900) (lf 15302434948) (lf 15302434948)) (lf 16846250155) (lf 3277145)) (node (node (lf 31338833174565) (lf 12818677780) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470404365078758055954) (lf 134148204101652) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16712114405) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 8855274910680699322396) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 990882084351082532) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 8560172045895129923620) (lf 46734814781461) (lf 46734814781461)) (lf 8658034805)) (node (node (lf 13624369291) (lf 1490998) (lf 13624369291) (lf 13624369291)) (node (lf 16443220133) (lf 990893079467360312) (lf 16443220133) (lf 16443220133)) (node (lf 68725718556701) (lf 114362497499206) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 1243039678521843716) (lf 136354475212896) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 8389107771) (lf 6051162634893771505672) (lf 8389107771) (lf 8389107771)) (lf 16443547813) (lf 3359023)) (node (node (lf 1269903) (lf 1099000913752653832) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 9396125708) (lf 129207314800843) (lf 129207314800843)) (lf 62129722695761) (lf 3309929))) (node (node (node (lf 4630683653) (lf 119857237147676) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124075) (lf 936842187357421610) (lf 128655344124075) (lf 128655344124075)) (node (lf 1098999269653364932) (lf 7231952430489609371686) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153058410180968632)) (node (node (lf 5301985295) (lf 138550948364346) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1044942872669577284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976811344028) (lf 16375513196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8657969217)) (node (node (lf 101165808402568) (lf 123159664394326) (lf 101165808402568) (lf 101165808402568)) (node (lf 532543) (lf 7231889363602151653384) (lf 532543) (lf 532543)) (lf 9076870068535266164902) (lf 3473729)) (node (node (lf 10805813393) (lf 945860934504169484) (lf 10805813393) (lf 10805813393)) (node (lf 114912858267791) (lf 11140382740) (lf 114912858267791) (lf 114912858267791)) (lf 8255348851) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1376296) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 13959299135) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 134151828045866) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727329366109)) (node (node (lf 82209907356971112272592904) (lf 113262583201856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 136901614297257) (lf 1099000917913403462) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890896033) (lf 9002893916859104002108) (lf 123709890896033) (lf 123709890896033)) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 8855392031758801862734) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 9002893888271801679880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1117024664621465828) (lf 3195211)) (node (node (lf 10847144912192706764806) (lf 122607894986772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 132506252353743) (lf 945857082320945172) (lf 132506252353743) (lf 132506252353743)) (lf 68727597867093) (lf 7084369458605781860368))) (node (node (node (lf 9731907719) (lf 102266258800686) (lf 9731907719) (lf 9731907719)) (node (lf 12550856883) (lf 891817741525762098) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139083) (lf 127555697705016) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606779068)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1004423677276291154) (lf 103916399583387) (lf 103916399583387)) (lf 133056612319460) (lf 3359007)) (node (node (lf 990879889489084556) (lf 12818907144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468220762757849094) (lf 7231871351402665394188) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13429788193594314408036) (lf 3178845)) (node (node (lf 57728185999399) (lf 765702102982148132) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 747687705345048612) (lf 133605092925651) (lf 133605092925651)) (lf 16980549845) (lf 136349106503696)))) (node (node (node (node (lf 1204359) (lf 9150449837458353291292) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 90167202013220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6241820693) (lf 765703203366191142) (lf 6241820693) (lf 6241820693)) (lf 8121032761)) (node (node (lf 1946296333) (lf 123157516910646) (lf 1946296333) (lf 1946296333)) (node (lf 134153036513444) (lf 936852082962071612) (lf 134153036513444) (lf 134153036513444)) (node (lf 123709890978005) (lf 120960238452816) (lf 123709890978005) (lf 123709890978005)) (lf 2023647)) (node (node (lf 1761431) (lf 116562057658446) (lf 1761431) (lf 1761431)) (node (lf 68723839311901) (lf 630578721870413832) (lf 68723839311901) (lf 68723839311901)) (lf 7047274567) (lf 3309875)) (node (node (lf 1564823) (lf 1004392886252634124) (lf 1564823) (lf 1564823)) (node (lf 119860593516682) (lf 7748434228663000907788) (lf 119860593516682) (lf 119860593516682)) (lf 13577380161132323209296) (lf 3375473))) (node (node (node (lf 13221568645) (lf 9298239962830412316700) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 14966734898) (lf 4093992997) (lf 4093992997)) (node (lf 1098999269653364932) (lf 882796793678037030) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8255135803)) (node (node (lf 13892722831) (lf 9150566947541339553850) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 1098986074036666436) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 8560136024794692288562) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 3959660571) (lf 123159932829786) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 103363220307976) (lf 1581247) (lf 1581247)) (lf 13282196226605860044900) (lf 3178821)) (node (node (lf 1581217) (lf 1044912086343999500) (lf 1581217) (lf 1581217)) (node (lf 8191291231262545068174) (lf 11945787412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 13355835527) (lf 119858042454056) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 14967079004) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967255) (lf 103366038880306) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658419772)) (node (node (lf 79724190736521) (lf 9298239982621621616704) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711688377) (lf 990902975072010314) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564843680) (lf 1044942872938086468) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293449)) (node (node (lf 51129237020685) (lf 8855446078252865290324) (lf 51129237020685) (lf 51129237020685)) (node (lf 178127595274309) (lf 9395404812) (lf 178127595274309) (lf 178127595274309)) (lf 1117024664621465768) (lf 3244369)) (node (node (lf 100616656707719) (lf 111057050353684) (lf 100616656707719) (lf 100616656707719)) (node (lf 131956429430990) (lf 990899676335603732) (lf 131956429430990) (lf 131956429430990)) (lf 13724936101522781798484) (lf 105562780467216))) (node (node (node (lf 11342585993) (lf 116559910174766) (lf 11342585993) (lf 11342585993)) (node (lf 16308986035) (lf 1004417078058942514) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 108864268189756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879)) (node (node (lf 5570207763) (lf 119860995244116) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 115455969452114) (lf 138001260109979) (lf 138001260109979)) (lf 7047258181) (lf 3178789)) (node (node (lf 270363) (lf 891787499385962504) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 9002758782482003574796) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 3318163)) (node (node (lf 57727112224777) (lf 882810541331480612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970954121427) (lf 103365099356196) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16712130803) (lf 6715371533333206204444)))) (node (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 12819152934) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 107763280150566) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283625)) (node (node (lf 702640716170477700) (lf 105565599039546) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730988573316399126) (lf 891820484734795844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733455517) (lf 127557442535506) (lf 121510733455517) (lf 121510733455517)) (lf 9445859000902036996286)) (node (node (lf 14429642887) (lf 136353267253326) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 90169080578056) (lf 12685107357) (lf 12685107357)) (lf 16577798375) (lf 3277113)) (node (node (lf 8191210140627507527822) (lf 12818939916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 8560117989505461846028) (lf 1695823) (lf 1695823)) (lf 1153054011731804368) (lf 3539313))) (node (node (node (lf 882795696314450053) (lf 7822239234749645635624) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7315365931) (lf 13154115652) (lf 7315365931) (lf 7315365931)) (node (lf 5839151127) (lf 101166478721066) (lf 5839151127) (lf 5839151127)) (lf 16980598971)) (node (node (lf 13892706439) (lf 113262583201856) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058262908968) (lf 945864786217418822) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1843423) (lf 882803390747803698) (lf 1843423) (lf 1843423)) (lf 17249018049)) (node (node (lf 10537361547) (lf 131956428636256) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 9127690248) (lf 1581121) (lf 1581121)) (lf 13282196226605860028456) (lf 3293509)) (node (node (lf 15101075617) (lf 90166329114644) (lf 15101075617) (lf 15101075617)) (node (lf 1712209) (lf 13288128532) (lf 1712209) (lf 1712209)) (lf 16577880275) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 1564780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 189124053745748) (lf 127555295051826) (lf 189124053745748) (lf 189124053745748)) (lf 139105067049149)) (node (node (lf 114908697043081) (lf 1753174) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526441) (lf 1099000918181838922) (lf 12953526441) (lf 12953526441)) (lf 942187) (lf 3490065)) (node (node (lf 103914386186381) (lf 9150593986731289870426) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221260487139332) (lf 6125057699778824273932) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7181262891) (lf 3277139)) (node (node (lf 1035923583082487942) (lf 115455096930324) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1080987069898670224) (lf 115455969345556) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980549875) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 131953073193006) (lf 5033517067) (lf 5033517067)) (node (lf 12416606373) (lf 122607492759602) (lf 12416606373) (lf 12416606373)) (node (lf 53332555817045) (lf 127555966140476) (lf 53332555817045) (lf 53332555817045)) (lf 909407)) (node (node (lf 12013756563) (lf 138552693194836) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1044956066809110620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315693605) (lf 3326245)) (node (node (lf 221199) (lf 945830694914506760) (lf 221199) (lf 221199)) (node (lf 126457663250566) (lf 103363488743436) (lf 126457663250566) (lf 126457663250566)) (lf 16175194287) (lf 3514795)) (node (node (lf 101716168335525) (lf 1004411579561197604) (lf 101716168335525) (lf 101716168335525)) (node (lf 1089990970954113170) (lf 114360215797796) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16577880279) (lf 9150341751067296202780))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 945860936114782244) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933397) (lf 134151425392676) (lf 5704933397) (lf 5704933397)) (lf 9150697582724241866934)) (node (node (lf 11476787339) (lf 8043618185729653817398) (lf 11476787339) (lf 11476787339)) (node (lf 12685090981) (lf 936849883938816056) (lf 12685090981) (lf 12685090981)) (node (lf 68725987057749) (lf 127556503011396) (lf 68725987057749) (lf 68725987057749)) (lf 2105567)) (node (node (lf 1243039678521843730) (lf 123159932829786) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 35738222026781) (lf 1099005865245966440) (lf 35738222026781) (lf 35738222026781)) (lf 15638241477) (lf 3457321)) (node (node (lf 1564833) (lf 105012488142856) (lf 1564833) (lf 1564833)) (node (lf 1486237360290619402) (lf 115458116829196) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16040714415) (lf 3178857))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715851) (lf 12819185706) (lf 129204361715851) (lf 129204361715851)) (node (lf 134705007206611) (lf 134151559610406) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410315284664)) (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 1004418178778546244) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 134155183489116) (lf 139103053717661) (lf 139103053717661)) (lf 8658034785)) (node (node (lf 10738647176) (lf 136353669906516) (lf 10738647176) (lf 10738647176)) (node (lf 139101174472861) (lf 91268592222216) (lf 139101174472861) (lf 139101174472861)) (lf 16577781959) (lf 3375425)) (node (node (lf 6509830161) (lf 891789698409218060) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 11006148628) (lf 131405666967755) (lf 131405666967755)) (lf 140753663492304) (lf 3342709))) (node (node (node (lf 4764803079) (lf 105564391079976) (lf 4764803079) (lf 4764803079)) (node (lf 7315365901) (lf 13557555274) (lf 7315365901) (lf 7315365901)) (node (lf 1108007568553951430) (lf 114360618450986) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846119099)) (node (node (lf 44531361898509) (lf 131954281152576) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622839) (lf 108864469827654) (lf 16711622839) (lf 16711622839)) (node (lf 6510321745) (lf 7748515317645549535288) (lf 6510321745) (lf 6510321745)) (lf 3162371)) (node (node (lf 12550627467) (lf 138555109113976) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 846751503984590856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 132506789388457) (lf 3260743)) (node (node (lf 125355601207428) (lf 1826836) (lf 125355601207428) (lf 125355601207428)) (node (lf 1513271053890756686) (lf 884756) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007157) (lf 92368640737296))) (node (node (node (lf 1188972292462395396) (lf 136350717116456) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 63225878437907) (lf 16376389748) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 108863999754296) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975708)) (node (node (lf 936836693155233932) (lf 2064508) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 122609506025552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925351) (lf 3326229)) (node (node (lf 121508719763613) (lf 860277697908342792) (lf 121508719763613) (lf 121508719763613)) (node (lf 125358554259588) (lf 6272640659568023879692) (lf 125358554259588) (lf 125358554259588)) (lf 15772246187) (lf 3342681)) (node (node (lf 22542605918217) (lf 7248535572) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512451469814947858) (lf 6272640672762163413028) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16712114389) (lf 138548129792016)))) (node (node (node (node (lf 1138821) (lf 9150422815860589019164) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1044940127917113380) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158293) (lf 882795694166409252) (lf 64327135158293) (lf 64327135158293)) (lf 8121131113)) (node (node (lf 13624500363) (lf 116560447045686) (lf 13624500363) (lf 13624500363)) (node (lf 103366442500260) (lf 105015709368376) (lf 103366442500260) (lf 103366442500260)) (node (lf 12839492374438441861204) (lf 13288439878) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056415)) (node (node (lf 1237139) (lf 138553498501216) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 76974940848136) (lf 68723570860061) (lf 68723570860061)) (lf 15369543845) (lf 3408175)) (node (node (lf 1564827) (lf 76972189450252) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 134149814779916) (lf 120410416439435) (lf 120410416439435)) (lf 13577380161132323242088) (lf 3342697))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (node (lf 128654538793098) (lf 1004418177033715754) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960574963908) (lf 8560118003799113007142) (lf 120960574963908) (lf 120960574963908)) (lf 2056315)) (node (node (lf 9731956875) (lf 136351925076026) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 107764958199876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 7231970451485188653106) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657838145)) (node (node (lf 12349341832) (lf 131955757547606) (lf 12349341832) (lf 12349341832)) (node (lf 516155) (lf 765686710691774472) (lf 516155) (lf 516155)) (lf 1908841) (lf 3506497)) (node (node (lf 12953329821) (lf 945832893937762316) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 1044926379994693652) (lf 131405532717255) (lf 131405532717255)) (lf 7852679251) (lf 3187075))) (node (node (node (lf 11208302727) (lf 113260972589096) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 13959422032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 7231925411090868355114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366077)) (node (node (lf 10035389081661512728588) (lf 116561118134336) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622839) (lf 936859779543466058) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942032) (lf 8117513256112264724548) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 1286173) (lf 9150539936938691559502) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 1098953083654602760) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 9150666052579048063144) (lf 3244363)) (node (node (lf 100617059377319) (lf 107758515421204) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085573265) (lf 882808885621522452) (lf 123709085573265) (lf 123709085573265)) (lf 112434676557187077582389332) (lf 9150404794865009737744))) (node (node (node (lf 11342520455) (lf 105564793733166) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 1004411580500721714) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 12348915768) (lf 121510733373595) (lf 121510733373595)) (lf 1139548161054572732)) (node (node (lf 1543675923) (lf 136353267253326) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393259) (lf 1044950575089516626) (lf 138001394393259) (lf 138001394393259)) (lf 1876069) (lf 3408159)) (node (node (lf 990895282853224602) (lf 9127583752) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468229558850871302) (lf 7748380185467472363532) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1957999) (lf 3244381)) (node (node (lf 57727112241161) (lf 1004396186398179364) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 93469494558756) (lf 118211795902611) (lf 118211795902611)) (lf 16443547861) (lf 7822347307946563190800)))) (node (node (node (node (lf 1204363) (lf 1277980) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 122606553235492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7852433477) (lf 97867675353126) (lf 7852433477) (lf 7852433477)) (lf 113643749955258445950943288)) (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (node (lf 134153036562596) (lf 1004418178241675324) (lf 134153036562596) (lf 134153036562596)) (node (lf 139103322218715) (lf 127557308317776) (lf 139103322218715) (lf 139103322218715)) (lf 2023615)) (node (node (lf 12282159251) (lf 117661569302606) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 9002641686692668473352) (lf 8389107741) (lf 8389107741)) (lf 7047274535) (lf 3424567)) (node (node (lf 1826967) (lf 747674510333100044) (lf 1826967) (lf 1826967)) (node (lf 128656686538890) (lf 8117369110137863028748) (lf 128656686538890) (lf 128656686538890)) (lf 13577380161132188991568) (lf 3408241))) (node (node (node (lf 11074117765) (lf 9298275991627431346204) (lf 11074117765) (lf 11074117765)) (node (lf 2885984269) (lf 12819300408) (lf 2885984269) (lf 2885984269)) (node (lf 134155184283844) (lf 945847188461338662) (lf 134155184283844) (lf 134155184283844)) (lf 16980599027)) (node (node (lf 11745222795) (lf 9298239979323086733370) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 1099000917779185732) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 846774593728774194) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 6107144219) (lf 131956025983066) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 107761266884616) (lf 1564859) (lf 1564859)) (lf 108807751488355205487820840) (lf 3195205)) (node (node (lf 1843361) (lf 76973062479884) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125297806) (lf 12348489748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 15570821224) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967253) (lf 107764085456946) (lf 8120967253) (lf 8120967253)) (lf 114852675792889672658288700)) (node (node (lf 114908697059469) (lf 9298276011418640646208) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515689) (lf 1044946171204460618) (lf 1515689) (lf 1515689)) (node (lf 843877) (lf 9003056050843736145988) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 51131384569877) (lf 9150593983432754987092) (lf 51131384569877) (lf 51131384569877)) (node (lf 178126521409540) (lf 801717702841499660) (lf 178126521409540) (lf 178126521409540)) (lf 1117024664621449384) (lf 3162451)) (node (node (lf 127005875314855) (lf 114355585286164) (lf 127005875314855) (lf 127005875314855)) (node (lf 123159329751184) (lf 1044942872669356052) (lf 123159329751184) (lf 123159329751184)) (lf 13724936103172250566740) (lf 8265006115321614434320))) (node (node (node (lf 756683911430455428) (lf 117659421818926) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816619585683) (lf 1004418177570586674) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 114361826410556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056863)) (node (node (lf 5570453523) (lf 123159530176596) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 122609640243282) (lf 138001260044443) (lf 138001260044443)) (lf 7047258149) (lf 3195173)) (node (node (lf 270351) (lf 909832137216704520) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 93467883945996) (lf 118211393151111) (lf 118211393151111)) (lf 16175194347) (lf 3408225)) (node (node (lf 57728185999369) (lf 1004410480049553444) (lf 57728185999369) (lf 57728185999369)) (node (lf 981902380739747986) (lf 107763145932836) (lf 981902380739747986) (lf 981902380739747986)) (lf 16712130791) (lf 6862945485923151052828)))) (node (node (node (node (lf 1409359877) (lf 119857237147676) (lf 1409359877) (lf 1409359877)) (node (lf 3959808043) (lf 14966636582) (lf 3959808043) (lf 3959808043)) (node (lf 51132995510293) (lf 114360350015526) (lf 51132995510293) (lf 51132995510293)) (lf 136905641238713)) (node (node (lf 79174300680324) (lf 8855301948771138011194) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 1004411581708681284) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 14093746258) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 14429905047) (lf 138552290541646) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 6789140484234552836104) (lf 16980091067) (lf 16980091067)) (lf 15638257863) (lf 3309881)) (node (node (lf 2214830097) (lf 9396019212) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 9002839847275296391180) (lf 44535523139655) (lf 44535523139655)) (lf 140753663541480) (lf 3178869))) (node (node (node (lf 1105927) (lf 7084387486198430908456) (lf 1105927) (lf 1105927)) (node (lf 7315218445) (lf 14966882372) (lf 7315218445) (lf 7315218445)) (node (lf 7986667591) (lf 103365502009386) (lf 7986667591) (lf 7986667591)) (lf 16846315739)) (node (node (lf 13892968591) (lf 116561118134336) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058732695592) (lf 945864779774967878) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827035) (lf 945853785531105330) (lf 1827035) (lf 1827035)) (lf 17248952545)) (node (node (lf 12550643867) (lf 136354475212896) (lf 12550643867) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 134149546344456) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136905372803303) (lf 3342661)) (node (node (lf 1351717) (lf 122606552645652) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 13959299092) (lf 62128917192783) (lf 62128917192783)) (lf 16577880243) (lf 3506559))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 884831) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 189124053827668) (lf 11946262578) (lf 189124053827668) (lf 189124053827668)) (lf 141304224719069)) (node (node (lf 114909770817677) (lf 1785946) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711688377) (lf 945870277333106768) (lf 16711688377) (lf 16711688377)) (lf 1594336947366314084) (lf 3178773)) (node (node (lf 121506572230797) (lf 122608700391487) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 90169349013516) (lf 125908377182341) (lf 125908377182341)) (lf 16040943819) (lf 3342675)) (node (node (lf 1035927981128999046) (lf 122609640030228) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430928) (lf 1044956066809085972) (lf 131956429430928) (lf 131956429430928)) (lf 16443662549) (lf 117657408552976))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 1099000916571226162) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057755) (lf 12617351228) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 120953527591004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852564549) (lf 3162407)) (node (node (lf 86441664369572614215221262) (lf 1004418174752014344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 126458200121478) (lf 107761535320076) (lf 126458200121478) (lf 126458200121478)) (lf 16040943823) (lf 3162467)) (node (node (lf 92919941079177) (lf 909832139095752740) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 115459727441956) (lf 1744981) (lf 1744981)) (lf 16577880247) (lf 9297915703657241051164))))))
set_option maxRecDepth 524288 in
private def p24231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc33f47818f7219fa26fc78109bd1dfe3bf84de8de71e1426f46f18f06137a0bfc6f302fd1bb6378817e8d8f1bb40bf400b8d8e002a172c32f05c90b9e19782e685d30cbc1744465896e1192231c4b708c52d4620c8b509bf308046fc4df5866e37d235bc3350d6d0d460de83509bc312f46f04dad898236b26e4c3371b9135763578d5c9c3706e46cc4d838b8a360a6abc1b11aad350e0288d429a3f0cec68f4d15866e345212dc33b04b5098619d82608777130c1dd4473897e11ca1dac4c307690ece26183b28773130c1dc42ad86720ab2158c33905610c0619b830085f70cdc17d42f9866e0be2227c4c1089d1136260844c8897130422542ab86720aaa157c339055d0c6e19b831a888f13042234449898211221a6c33506990d2e19a834a89a712f42694479897e11e223ac4bf08e911de25f847689a312f426844cf897a133a701c2cf1c050c9e0d783269a5f13046974d35867234d267fc03919fd3866074805303b909760ec81df0a4a0972377c6ef02fd385e016835a8f5737a408546e58eea1b9408447058f561c126f3c1151bce049a38bc7ab0e2d383670685d29c2b15f42cf4e13836603a2708c5d31c1f0d6c706c73d0f49382e0798dea9c13368c3d24e0780b614ac1c046378c7a18dc13c4e05817602dc00c4e03867217ec08982ae9c0312842694dff978631ec0a98b889bfb101420d841717a537ee19d80b31a3d37e62908d7d001a077a6fbc149015e06726fac63d05f50d9e01a83669be714842a94df18af215dc2764def8672044c1554ded8a42153a6cfc50f1b3d37ae01681091bd336841ad4de38b8a378a6e6cdcd102a0c144074de7898233cc6ea8601089932866458bc9081a32826f2c1b70251378e08083f885fb0cdc17e4de1836e134a6efc03b06d137766e78ddb8356062c0b74dd99ba237526ebc2790032088c0a382fe9bab013c0ef4dd3897e13041fa4dd18a52149434e4dcf835604926e6c30b062222826e5c24716bd372631e82fc9ab31acc6ac46b78d6e0d326e3c78d0dab1dd436a4dc582260ac2687c52103b51c36687870c9b8702a412842ff866e0bfa6e0c3370c7a0bfa6dfc567011e08c212fc33b04bd36f619a81af069536ee5bb8b7d047a2e326dcc4f50a7536de12d8db58b0a16042764db38fb6025440b43518d860d426d8c4f506b536be34586810c55251649b894508fe24f26d6c115089536ae0148da69b5306040c581269b4f13ec1ae473d8eea1cf26d2c181031604b26d1c7750dc9368639f86e78e4a1b9a6cfc03b038d367627384e90c9133ce2958cf29b3715cc19980a9049d1e5e3da87b70f2d366605980e6864f0c9c6cbc6b7069d36562b9856b0b25364e0dc834e9b2313ec1ac4d8f8b62106c0798d8d8212362e1348d8989aa1b7a6c3cd6b0d621a726c2c4c309820e02052c1bb014904be361812e8c43186c310869c8e27106c08444d58f5e1c4a075c56b12810396075818501c904be25e81bd09a904ae0958183025d360e08083fc9b03008c1ac80631aff1b4c39b4d7d8a12071a6aec32d1ab935ee01183589af314246bbc037038d35d604283949ae7050409e83949ae3130467d8019027606726b7c7bb0e191ba63db86e89adb04540964d6b8c7218dc27640a5816603a2050c0a1001e02926b4c085072d0b2619a86bd05920d426b3c563072618fc2764d65866a0d421dbc4c3017e0eda6b1c0850731358625a81a91aba13246afc72f0ef71df43bd4d5d83520d1a6adc3370c8a35662bb869c9aaf12f425184d29aab12fc19b86470d3905ce05981b901c505c60b8818102e5354e21180f30215354627b81c09a9f146402483709a9b06cc0964d4b8dee1b4e3d886d29a93037403b462d8afa168a314c62d0d0618a26a3c6b30ccd351636487349a8713841be4d418c9a10842ea46e3835604a2366c73b0d9a1b8c0854d3f85da067269ec7390f231ea43c84d3b82c6036c04d4d398c9e175269bc6cd0f46175269ac605023e0aba3a5c74b0f5e1cd2699c4ff005a108c1ae4d31881e03d40854d2f8c0a047c2254d2d821634ae37c8d298f261b8a693c6190c3a1a72692c03906c9348e2bd85a29a4306140c1825f0d260ac268fc57d04bd3476041809a9a3712f426a4d198a42081415085a780ae077a2d0c5a10d0a169a68bc567011e0e5a68ac64505f5343638987af0f3d1bfe29d8d0d0dfd0ede2c383b69a270cec12e46718986161c1dd466f8cde1a043384d1182260b14092470189860eda367c6cf0e01343e3dd87948e831ebc3a546c98d921d02686c7af0f0d1c263d787089a171d0c3a64d09822a06723aec6cd0eb9341e28a836e8f1314ec365c6cb0f111d0e36587429a0b143c1b24d038c1e2e3a680c60f0a7533fe283836484b30cec12c4cfd8f5e1bfa3bcc7790db71e6c36d4cfb8232047400c4cf98236045c00c4cf78222043c00c434f866a0d3a67ac0a901a133ce02d81de86370c6c0d7834e868b0cb41a24cf196ee09146254cef96be301411f8bee99db09145c74ceb827a05041cc4ce98d121a0409f82fc99cf31fc2c68c7c99cb238c47083c50fb5338e344868719c3014c02b819c97b700e41b44b51880610445ed4b1988320d5a585cce1161600740108b509617338458c80271615338600f802500562c3266fc247047a2dda66ec23d04862fba66dc1a90685) (q (ReplayFast.packedGroup 6 0x3cee2d88f249e7306540c381269e6f0ce419d8f358a56016c0f04f3389ce004c0f04f3180260272797c51506d53cb62338d629e5701441bf4f298a160d82793c50b1e013c96307841b0ba53c8e285842b17b53c8619b83391e3f04042e282789e3b141c7804f1b866e0cec7894f198076143c1b44f179c1204226c6c5b101e6363415c8f15821238242e94f13810608aa788c02b1e1f04246958d509e1b14541b8c04706e13c2e0158f09821234ac0e04f078d121a5c3154db98a2a36e2782c51f06fd0f9e2d980f707cd3c0e34486970c4d3c0601a83649dff142c1b34efd8b62174a77dc50706cd3be634486970c453bde16d81289deb0ce419d8ef3809e0762744c5730b2536561e68e888f030f446ca432f865e18cc3c04e59834a396216ec6c105b93bc635c854b0b3d16fe2e185be9ddf142c6924eed836e0454269868308993bae08a81269dd336b4773c6830d26167a771c1b506953b6e0338ed99a960702767cd7f06ad3b2e0a5864708e902be05780b1003104f609e813b1c7b01c40368018869f38f41a342e7826a18cc17341d38d760f6468d417383720cd4059817303a6344c12c8685069e359419182d11d9d074e16981730106074c0dc80b31db63594341834b063208c42738ee306463b647654ee58a060d6a765cecb03bd3b8e018804f1dba3752765c1131d950b5616a86bd1ac93b8660281f319513b7e5998c6d03ea2fca76eccf9003209bc1574edb84be1a141a783191cd53b6600680a29daf020c05141d383720b446b286bd069605cc04186c1064602cc342825f03a60c6411884e300ea028c2a68ed5806e086a769c3bf104505ce0598e6102e53b465c582451805386e5bd824517e503ae075893c99db301c6768cac81f703fc07d819c85830fac223417382e606e405982c11c3636fc18c82d30695386e1698ed10d86386c36080b30d0a097c0dc83d5077638c46794ed183720b4c6b242c19a26096434285851aca0b441608dd49b2f0c946cb4ecf85820974766c00d0026028a765c2d302493b2609f831d02d53b1e0d884a309a13b1619b813f03393b0e09f82fe9d83161c05f83b89d7f2fd45be8237187d395e182821f1cad3af617483451d771c8c3944e8386423a0a71bc1a91c6d155e04a8b5e8aab155427085569d731a84067c779019d1bb637680ce9d6f00c404d4eb587d6112a759c04503993aa62c38ea89d631b0c2694eaf8aca08c2756c11f08993aae702825e9d5302fc12f4ea7827e05ba752c3b71b7e387a751ccf702513a860a2819c9d3f13d41ac4e9d87d634ba70fc0bf1c3d3a6e36587369d3306340744e97806a0d8a74ac3111d191c96293837e887b1c9409b863102fe10f423146e98dd2056a719c1a91c653a4e0dd86b51a353a46271822e9d1f1da43bb4e8d868a056c375872e9cd339a41ad4e8b9932090c5fe4e898d7e346a6c9c6c11b2538e635a8e389ae302646b84e87827604f400c4e85822a11326cbc1b91b2d1bb636d86ec9d0704fc6e04e818d061a2c3364e7f8bfa1a722dfc5bf0d3906be0d786c1069d39f629d8e7b8d961bda73cc135060e056a73bc3150d460d12350c48b0d420cc273ac68d05fd34262608d089ce71e4c3944e71843e0ba2737c3eb1b59366e04a8d9a9cdb00e41b14e6b84b2097c2c082309cd31bf439f4d9b8152087c0678d9b1ccf35bc36c4e6580ea06cc6fb8e609cc70ef426742dd836a0b746b24e6180ea397e0d980e29cbb044c1574e5b815239661a28e3d019d395e09c863505d139560c28193024d394e02781dc9ca314840ee4e4f9c7a0d12726c1b11a35392e0a084769c9314ac1bf4e47835605b2722c6330f7e15cc10f8e258f2a35bc3908e25049d390e349844c8b2f0ba410e8d128b23165c33a85909c83068471fc6ad068938f636e872e9c7702cc6894e39894a389a71bc6af068938d60598e209c671abc1a28d5f9abe0cc2718c113025138be3cc85949c5b18ec23b479d8e621e72715c1bb09a538a60dd8d1a9c4f06c42694e2582fa0ba2711cdc300ed38862be8d129c3f161c6894e1d8aea09426fec51f0aa532866fe8ca09c23141c1b04e018eba1cea6fbc1930259372e0f78c0286a30cd41a846f18e7a1bc26e2c1af1ac9370e025804d033936de0da8d649b2b15ec1dc4d6189fe38426acc57b0b39354e05580d09a832fdc27f8c069a772e2c654823f189134862be825a99b70ce46e24b19867636da389c01f0e251efe34f8d948f7b13e46a047bb865a35823dcc4bd1c011ede25f8df68f6b008c6d847b18c7235623d7c2431b950cce1998dc28f531b042d147a3830e34823cdc0311a751df60168d528eeb00c46a44347865a0d1a127c333049d13260d28cf4866312d426442518666094214ec33105390936199824c8ed70cb466d4343865a0d0a1a0c32d06810cfe196833e8e6700b458c47318e661cc20bfc77d02fd1bae3be86ea8e4b1df43b546dd8efa1b7237ec7250df91b5e39286d68ee71dd43b947998f361e62383c79b0e0d1e4e3db87b48ed31edc3b447238f6e1c8a385c7b70e151e063dd87808d8f1eec36347218f761c823c2c7930f451dc63c987708ecb1e4c3b2471d8f261c723b7c7a90edd1d563d487548e9f1ea43a747638f621d8a3a9c7b10ea51c6e3d8871a8eff1ebc3bf400b8f5e002a3abc7af0ead19fe3de867e8f07) (ReplayFast.packedGroup 6 0x116c7acc7630e6d3d5e260890291d7130426183bf11d53d4e25e84c1120138be717872c9e9b130425f80ed01ea03cc4d889a10b8a0ff27a2c5b91ba53cfe0b584aa9e7b26c46c189a09e6f01441bd4f338c8e052c17f4f2589ae0d6a16fc1b505be3592724c05b1c913c2618f8dc89da73b4c40c4ee588520d9a746c6b90c553a2616582b09cf703cc2d881091b1209aa734c4f51b7318540f6853a9a9713cc7924d398aa2154c2bd8620959714845654d0f8a3e0df2685c2eb1b7d341e3ab86de97cb1a4c2ce4bab85d608c21afc35f06c12d6e3078458960f183c29a4af3845e139c0ee4aef8ace0e621afc0390076142c1af88db080e2bcc5774b03895212c40a0847895e72bcc2028be495f307d479f4af3848a10145d54aef880a2d6a56cc0790ab20e22565c29f03bd2b1e28b8eb2957b145429d475f8ebe1b9c0844ab5822a1122557c5eb0cd12aae27184e1074a0df400983969537009c0108b12951f005c0514a7b805e3b92536c127041e04a2528c5010b62070413484d50de91eb64f887ad1339291e0d08e8c8f5b1eb411c8a5c948303dc2d983e8943b0a6c15e47ad9e36289a398c7310f59284e354834693eb138c27585f08d9f1b3c39f49ad89b609a24bdc97b13e227d41408a5d135a3c8451d89c314a228e407a8423005a3c5c50e49f5850a298a4d6c9ad09fe28ea4d6c97b135a298c27d8285142526b64fa8285156925ee4bd850309fa2aba4c3c407021125ee51d897b133a270c4d6840d0846261c4ddc0170022027a4d6c02f135a26ec0e086fb1b4602840a7810c9433004c04f49db8022005c04e49bb9432002a4d6c27b1e36289c11a8a3892f7270c0058a4703ca030c51d802f13b6070437d86f91b461b543c28a41135a25ec20c89bb001600bc0f28f08937703b44dd497b9e42108c536896712f529b62118f2114f616a42e9860914da259c5774a7b88460cdc19c827901da0422536c0dd0d361a2403a85a30aa926b6005802f03ca070437d8da31e4226b407a840d0211291e4ce8f1b144e28dc11a827b147129060228060943b103c2d78d389433079451b4a078c22174a4edca3b1e42281c4ed8403005e002c0f48a0f9cd23542503ca3b005e002c0f48d510df61cf44ffc41906b514e628a858d0a7127e60328dc70a7127ae30a853a93cb145429c49839a160e224b6c5b907f1259e07a81088017287419c833b1306002c6878201040e28ec4b6802f0046259a4b6c3390676343c10089f10a060ce419d852103c200fc68781e3040e070437d86d500ce25b24ddc0f5130f0cdc19c8f2104f216ec57c4885805e2212005ca1d001627944dd81fd130d279619c833b09c207140ed49bb86720cec0ec800d038d262e19b8339067608b4799822a930f261c0ca81870249261e0ff8ef48017260c005898709ee13d44fa49879556140c507400b943a260c005470d9d121c341994973856a226a4b5c4231c151ed6023806689bf00ac0f88eda8017002c51d42679cf614da005c00b04ce290452b84df142600bc3da89871dea080c0f18a8f0382184437b86cb1b711ed601781f51e79137e52b89f10b620cdc19c833b04ca078c0fa81d903b63bd426f801309ce156c119896a84cf002c3da8a0f14f600bc790826715de078c4b947b59e6e1ed44fc8a6d158e00bc7908267157a078c20581c10df625de39e8da68f6b28cc790826703c61ed45098af3005e25ce20588859cd207023dac26703c63c8428a833706720cec1328a070b5e102c3da81e109ce13a413c8017046626ec4f5802d0ab61bc41ad47b5866e0ce419d803f00260054027827912ce13ac3da82330e6a2b644f54267866e0ce419d81d903b600547a24265805e099c0e0400b9e6e0cdc19c833b001622145198265002a013c13c84e90b76076c55a8acb131628640f180231ea60702132ca3314760ce419d81d903c63c841328a1315e627940178d51081a39a2132c33906760784273826513e122165078b07160629ec14182431535002e0058a568de7003404f400b801627c451d8f37005e1bcc4c38ac71dea080c0f18a8f1aa21bdc36586151b711bce4428a471e9a1bcc11c896a8de70ce419d804f03c2139c13244df910a00bc4ff84df0de61d0c37e897303c635424b9cf3706720cec0ec81db1dea00fc00984e712e625dc1cb839d1a0d22161c1888493ff3cdc19c833b0a2614540f0804f12e5221634883370d360ce419d826509ce15a40f080130455099e37d873d06b1099619b833b047208b4513400b9e6e0cdc19c833b1a96078c0fa81d903b627d44fc8a13007e004c2738513004608cc4f5800b13fe0e5c1ce8d070d921cd46bd400b8ab60cdc19c807d06b21cd43bf800b04ce09944424d4b9a96290679b8a409a97352c4fa8023008e0d6439f8f558dae019a7a9c0231ea5352e02380211a9635427a9c0471a953d3619b833b1e93159c04782329e7b35ec7a6873e95b3145456c4983943a3cf4283850b06760ce427081e1009e260a56cc6c90efe341c2ae855b073a0e5c56c49839e921a2434b86231316260c7a8c60f11c93d3e2ae83889e9b1bf46a84f4b80220da27a4c18700be06540934f4789ce0e5a7a2c4e904f13cf679e83649e7713cc79d4f4381e604227a0c75d0e8d39f627b8e7d1aa13cfe0108d509a97352c0334f0f81e63c3a79ec0351e71))) (q (q (ReplayFast.packedGroup 6 0x414e28d8550a0a301d4822502b858a40aa252c4a5065219b2827c4e909d61622820c13f208141360a3822ea097064c07450498326039a823c4a707ed411616b812aa087178431350418d1a0c74761903902d540fe2ed8666a07b1254269503b827e0c7413682fc9feb17b47fa50398ac23b6a7b2c68d0d0a19a23b4c68d0d0a3d9233fc7690cfd40de28d854c9f2f160c7cb4bdd84ea0bf25eccbdd08062f626b6ce851fa635b281ac13f1e1140ce1458668823b0fb42258447023a0df2818c5c509d940be1628e5c84e309c4157502d85b6189a815c2711cb940a61f68daca04f05040b65025822a3eb2190c3210cd104662268119088d408e043822ea04311e40c5844ea03f003400981ad0145407676d822f010e038a70cce531c31406e2f48ff48bc71a1434985e29fef0bac1164803812a200a0d7c323035d3b661698db69cd73fdc7354d5f830211d208cc11907f51dae3578d5f0ed519ae7ff815f0cd50b461688ff280c33b640305019805e0d72032c04700ca279280bc2f10339405607e819ca02714641b95011823e0ac23bcc02f038114462f58510819b1de406645e38bc6188a557c68d0d0a2aba807c37d01760962806c2eb0525402e0ef8fe48137020404d5009810a027a803c56b11cd401602d81dc9aff35fc03548698ad621a27fdcff11c4e02827fbc0b71fed3fd634686851fe92f8e0c68ffb04b110b61f5842c97af2f5c5ef8be2a0071a14349862aa00334640ce4f31801a3cc2367c6cf1c2d026e0ae809a9fff02040ae80a29ffb06dc68d4ffb85da022c7354ff985da08c27fbc08304b1371e0c980e280cb371c0324ff58942199a7f9c1b91ac93fc60b480a09fdf03ec1fe4fed8d0a1a4c3114e89839e3a227f5c3a71a2d3f9e0118fe68de31bc46994fe980a2343a7f3c0651afe35ea7f2c0b304b13f8e05981ad01d13f86041809e9fbf06040c680e29fbb0bfc761814701453f6e018809e9fb30e9c6b44fd7805a108c7eac5b11ac13f4e028837c9fa316c4079826a9f9f09f417e4dd381e6374a503c4f3140d173e27c85ce941f13d45074fcd80520d62787c02b1e1d1c362b9870c9f973b446544fc9858a38c2722c30d1c89396e0d28e5a9bb33bd46ec4fc7882e3ee27e2c4fb06a93ef601581c09c2f13d470b4e698a2e39a229cc4f10a713e8e2818fbc8237046c7d14fc38622390273cc3ff1cf12b1e0f78ac69d13044c7444ee58a163b9254dc02f15350b9e18782e69cef068473b46a183461a826b6c1b71ad93f0635a87b88ed71abc3b54f9f80663e7a3c0c0b50f013efe168832a9f7b00bc1ac4fbb830206340734fb989fe0d6a7dbc46707313ed6735822a9d5b18147564fb38a36147434e4a1d83ca28727d8c0170022037c0b2809c9f5f050423a4fad8356049a7d5c05906f53ea60c5818302d93e9e291837c9f4b01540ce4fa383aa0ac27d0c1ad016206725efc41d08462f7a4a6c0f312993e7e1068d7c9f3b374467081de9f37130c05a819c9f3314ac6b54f978afe13b2758c68d0e013a560d186af1d291eee35787ba837b06f47584f95811a11bc1cc4f93810608c27a5c6850d1a199a7a2c6b10c453cfe0d987b71c7a3a8625f8ea085bf1af416f45978356399403a8099012e33dc0924131826206342cb4e79880e106c20c8ab71e8a2a9a6efc1a11cf1246e1cf891a94632b747b48a309ba716c4134492b890224aa4bfc97f1a5b142c7808a77832e062409343e788760f9a4bfc9c7147e13d44bf802d06b61cfc37e8a771ec60a1469680f5141635440f9827f151534b64bf8b0189ea37aa53bca3f12fe13d46f580ed160203d40798a769603130425f8aed8b720ff2548ca910516285a4a6c02b1a5a07023f9c94d12aa0f043f94a2383fe01da4c6c00106b525fe4bf898d0832106c55b498d880e25fc1ff8f4508322a9a4bfca1f131a143c1ff84e51ba6142c5768f731d2e25fa4c6c3ff06ce0ffc50f84c1097e377c7c98bdb12fe3d2c1fb497f944625fc2078f3f1319288e5858a23080e282a511c4f703ea1ed436986f714452bb67ca8b01081e2bb27cac42108122bea7c9c3ff1f263d1420a841b16013e4e20a840715d9377e1ff8dde895b05ac33484ac943f13042618a451c0e287a26fc1f509ee3c4400384de9f2313dc20c8a0e930f03d44c34f8f881e174a7c6cd1303c1288e0fa81c08a2b145428b8f870a26065c0c4812705ae0b147b88dd514453e2e1fe80ed1bd53e260158108941f00bc5074f87832e06240944edb810608ba3a4c6d70e91277e0228eda9397277c6c189ca9f0b109c7a24f8380760d922e7c64d0b9d3dde1cf8f769ef3053c32584ac9e7f12f425f842b1ef23cfa7c0c825090224327bfc1e91aa1120e25e84bf0906122449a4f7d83e63542366c6cd06ad3dee25f84c31ae93cfe79184bd0312064425f8f3e9ef319942544f77809214641b74f7581ba0f5a6c2c0511b091dfe289877e9ee71a3c34384bd097e12a425581690cd13dc626084c31e6d34de69b873a9edf0424694873b06ad3db626084bf09860e541c980171ed713ac1fe4f69897e130c0478567073536ae01280f5081a1b346d54f67897a12fc32584ae9a0b00ec6824f65865219a27b1c4c1097e360a7b0c1091ebf38242ea4f5d855e0ac41388f5783ae13b27a9c4c1097e24ac23f893291d73d4c4758f569eb7) (ReplayFast.packedGroup 6 0x211c15b883aa03b06cc07180b32039413e677823919e141368268ca8a0671a343428287206537d634686850ac2415c18f90a51be9413659e81f5180940a644f8d4ca04306cc44f8126a017211418887fa9fab4134471479d8c1e3f522c9c79d0b253d3e03e8f4e8d6f06e419286b69fb333dc6a64c3b847230ea7a2c0f5081a37aa14fc297053e0a52769c50119593a5627d84f5182138be27b84fd0a063352715c52503b9372e6568423178d365e0f48e7c9a833504280850319152a3e0f390aa927b16c42ea48b584722eca451cc8b08362eea420c8a31676210458e48a39146372c5f448a383ea079c611488780222a3a420c1f503d22c9a418c5af0ba912963a5838882332cf458e82391651029608c80a50b320fb682583a78366049a08cc0a520a215542f086850d2640b2052c0a50b42037c1e983bd0afa365c04990510d1a1a1434990390232426c3b486690cce0e9c84a830308f639b424d84251e8a111c2528840874f1a4c7a286850d1a199c82880931b2e02942d083bd07a6035c06f85771fb204642be8769207242543348303074e126c23d8841215e14441f684a59f923124719883110410e9e23d90c30956408483b8e33218104662bd90b51f4e0ca476640a5814a0ef46cb90510d1a1a142b78693218a04646928eef1cda2abc3b486671fea1094181847b1e8a111c42688a318910466052905102320ca42528aaf07aa35dc2c390c88233029406f90511d9a04642c0858511720c7c7c98fe51f92077a08cc0a501be431406b83bd1b2e414481c811907aa42541d3884d1c5e22d434686850cce24f48618887215e1442443c47b213a160c2bf856f0d2640a409582b32162221c624d0731189221e40b8e33110d24f623d909d0ade430c255902120ee228e40b8e33127a221e44b85898a66243208cd039014a414434283cf0b1235dc08c8cdd0cca38aa08cc0a5079e413c7fa80df218a365c049868d0d0a1a4c3348667063e11ec24b8f4502323f244439076814b414405281ad065203a485d80b31aee4322052d0bd218e412c6cb809320a21a343428ecd201635dc865831f219a31240528db51176238445185dd1da604d4333847b1d293126828904b217a431c766900b1aee432c18f9039114621c44268c49043e2fbc0fa8b28a19b2ce45fe8c9703ea2132865c8b9219340e466e500ba0a21a4c27084e3155e1624288831f050e0a047c982af2015431e05a8e12a18b0eac1ea8fa7094a3b3285ed0bd1a4941ce83988c8a1871a4c7a250c191ee243485fc453120142f60d990bba0963a6434d80e91f3602cc2c450b9a0963a640748f9b20d542de0898124a1670aec45d509b8bd642ca418c1a110620aec15a88989083216c42287fb2136210285ac68d0d0a19a455790b38bba37c2858c8c70f76242a429c85b10ae115442950af850e04aa856c85b10a2115c42b50ab808a0182854c25520d1410e34286932085018601080609aff35ec0118d7ea14f00b42118d60a14b09fc33450898b8a4222595c4fd03812c7e5958239163d428e5fe8245170939062c6891a91731a343428669155e22e266eccdd1c8131266018c49047232a2850cc4104722fda621cbf90472310a84fcc99188e08e45fe509da13a2044185889c99bb33746258235180930fe61f823f18fd337e11d8cdf1895390661f8c7f04722fd245ac68d0d0a19a455788b49c5f17ac45ac5dd1f2d225e3568e2f1c81221e84e8817034220c444b86ad148e22d415b8886912f244415b8896a13b0c44182880aa1371aa409a8a46a133070c00c50218d3634242359020a103160c8378085022a420284ac68d0d0a0c7c79986690cda17b42554ddf8d1a1a14334828f0bba420a453c0fb07ed12963468685094920c619f872f0e4e1bac41887210d5242545238ddf026e229a84bc6ad068d41361df88d8910f04dc09a8886916b22d441245938d5a164a7aec79d1c7d3d5e1618f5c84e30b0c08f901104e23d5a6facdf5209a372272bc8a9120e395c43d5095903e202c72b8800a12704042195083a10609e2418c6eb106222d40ad48b98bba36d241bceb5095d203e41b8309062a203a41bc837060e22e2814d02909d942460c58193012233da847c55f074e0e4a846c049039940fe24c8e4aa037128480d903f1be1422e10d821300de0782066c0cd0661422608083faa10f125c3335085a0d6113a831c11320c5404e0249012a07f1a34342903e87db1a4c1f68446a0431a343499020a1071a6c34c80f9202942061bf83b486871aa41a1507f8bda17741fa507d8612202a831c05720c5371e08d8edc91eb120424488f491ab148c1bc489f8306371a2c4c4e10b11204e46a8813061e227a825c1832095416e2dd905aa0f70b5c10d50798d521ab448850779182232422988be90ef115443b507588aa2372839c4551181233646388c5077e23322c4c4e30b1122d609b8135116941c624289349e9717a47a54fe789f63f9a831c69b0d1a1a643429062872f157c1cb506f8d361a64836c08100fe067269fc69b0d32415c8118d3ea0d701541be50698ac208ba833c08b0339419622988f8a0c737440f050618af215ec34982d71ad9417e0d582d71bba05bc039806f1d0d3a660c08e98a0bb157c6b4505ba06210ca824c18320914166009837c87db0fb46f850578ac208b282ac0371a39)) (q (ReplayFast.packedGroup 6 0x3d067a0836ca23713fc88d5135897212d44805133811a0e62898c51d0bfa13b2202c41b080a2772894ca5f0b1a14bc894512f88262aa2896c6bb099d1d5620d89e08e8b1d543a250ff870a43fc247512b8dfa2be21e3c4bb096a0e141e391278ea61d3288fd127223e297c2c6850722530ef48634b5b897212d45ad50c7897612d48635127a23e141c52c511fa23e28f2892c4bb096a16341e351238e760d521c3c4bb096e0e1a890c4230005447e53284ef082e0d5488ec73b0eca12e425a845a891f12dc25a848ea237102c88d4e019c020d6a88dc35b1c02446625b84b90b5e0f8a88bc0850031445625b84b9081616bc88a8da6891f193424751159c020f8a889c4b9096a101c888c45b22061d5c3b0510f8eca1d1a886c07f010a1c021c2c4bb096e15641c24f2f897612e4797510b8eca116a884c1f31f790e1e03c8386a20f0ffc1b1510582aa1242881c4b7097203d41f25101870e43fe3a0876ca18f238c46c90c711c1437e023836c8b6712ec25a90de8a7b16cc134446b8c2a14f21fbc46b07f60fdc2fe8e84a1fb01b46a6438b8ab20e2a87dc6bb1bc143e635583308ed706a43b54a238066013c51150f78fb623841e088d89e93415c7a48700a1eb0ce42fd869c95df023c57750f387a202cc68f90eb80b643aa878c1b709a143be194866ea1db151429f84ec99c333840f050eb8a560df2874c60108993abe1778eaea1c315f468f90e104b5439e27384e30aa540068008d1ea1cb004c05b81df1a3d16f62e085bd0d39438e2fe869d0b82113a870c0b70461437e7d190d9078d4376687851f20d6016c68f50db8a42077a86cc7550e71435e2db85b50d3943560d28313068918b635c862c9c3b02b470e50d38bee17d4276434f834a0d3a868c113036e0b3c09450cf85b60b5c2aa50cd859e336a865c4a1099d0d3e1a780d0a1930f34863c57b0d7e169235ec6bd1fe543161c783baa1871ac433350c18af61acc2d150bf81261eb2840c44300b20dfa035c42906d101a6035800100d141de27f877d0b623d7a815c31d1d852226815888903e607b45f4506f8a4e1a72727ce4f0aa9413e724825f0b0e2352821c0191c0a013c12f4aed886e2bb4217405580aa0dea695c1a50689041601581c11a560412808d01107650fd62dc83f49c9f0844290854c81a7393c0694ca789d241aa642d077190a329c2118bc2a0830a3c2dd8278a06701dc0258051077140ae636904f17e540461bf80550e013af602880768727158c1c94e3f894e19ba673c68d0d02167a391c6810d16188a387cce718ed0ba634686810b4505de2a2853f1ad505d6182821f0d5a15cc0ba824f02ee05f475e41758e1e35bc391872705d205d471f50058a82151c6b5497f92fe296a7fac1b71f8f1aec68d410d8a061034083c0f51e15000e0868003020d1fde18487f6909705540ac8bb8907f1fe4425830f107d20d618488349ee709547154f2399ee3cfa4ffc01f13fd3a5627a8fcc9c5313ec7e64df58a063a523dcc1b70f71377e0118fc69a733c8c7b94cf18bfe40aa557c605202123362959004887b12dc21e4325898634e2052c32520a2410c46685550b3202942f5c1b32179029605281b30d26414419288cd208615542be8e2b19b6146c2a98f9f01aa17aa466c325014a41440d98e31155e367c46680d90bd63c02466c1b3119a0c9485e4aaf864a06cc71890430d6e414441d8325014a01c446690510c9633c470748cd814a01b434280dd1c5233bc06d80d5064a1adc8289043119a4204042906f2162044c41d8df4919b00c482180a306522abc09481c71fea044c8198ddf119a161c820488998460794601483b907642fc15c82bb111142fe44c82b51191233641d88cd20c942f68248128919b239415d88cc9f4f0eac7d345eb89ca17ac14b8293063e420a827c1e9183140ce6368bf31fea30640f4884c9feb1a3434c86850d263b746ec4e418a4613b2678c1c70bd633c2707ce1b18dd34f62b68d3d06a937d62d08c6f18d631b46338e4118d133c66388c6d18ca2dec279860f082e00a4707466b8c2618546554325a0660c942be8df519e219aa677c0dd0b4119ae192866b0afa37d48198be28cd7029434d868d0d321a1401880d501b60484837819d0cd6028a192d033064a161c6fa8cef19e30a2466e4cef864a06cc34d80a502423e6c34285871bea40cc346866919de01c40d980b51ffe039a677c0dd17c733bc8278cf1046e2e3245cc1e918490c9681983250512337445c8df48b27239485e8457217d0c9634686850cd20c943b480a5216240cc159856f0d262f8c6fa82db1d0a41cc7fa8e29077a03748278592a17b23dc47d845511e52f8e059868d0d0a19a405290510d361a640d98121058a06746ec8be29147228c20b8419179142ee0fd87058e0a1caa83ac60f212d41ce472907511c1164e2c99072a16301447d350af82420672715c04f1c5542ae0c584748edf1dbc39c42658a060992852c8cf062220a284bc4ff005a108c707ce0f0bad42565c581e916d1240e4818c7ca0ef41dc5e4841d177541de210841f191541965fe8c9703d2307a481cbf503d2306a052c0a5204120f615b883c8b27240c2c99076920724448328902a0e7206c41284531039164e0d085928a4b14940ed45938b26425a433cb3318da07bc60c4847908a1eec42b483b90ce) (ReplayFast.packedGroup 6 0x132473383328de31c6c37b45cb839209422e4c5cb0b921bc28c3c0a50b454616052859ea30715ec2cf47b98d6a1ee2753cc3d17e608e46374ccf863a3a9a5eac6bf07a6168a5e9cb5117aa101c667440188022f4a8b0c1ab02d645160c581289b330b6c44447838d5a16523bdc1b31b3115c635583bf0ae21e0c3bd9160887b0cb421e872f1ced195e0f38b308c6318c435186569d7707c444242e79d760b9a523c095148d1de628187789f9b0e7c7e6874b15b10ab613682ad05561a2c8a251818866199421742cd8bf60b328bfcd4506b5423634586810c4d146628c908ca2fb1a2c334517b850e2f8a8bcc5fb1d1945de2bd83b28ce302fc3385175835605ba8b9c4e109d214fc86351719cda05b2184c2cf1c6104c61848633026140368068296a2df06ac76250278356409a41bc83709610b260dc82c8a1b343641e4516d8bca18a276cc6c11db145ae35f8e26a02f0f442d04fc78a4e18147954c2f839630ba791c3bf109d38ee08a8128916f01c479148358aca08ba119c56505de08ca0ddc1bb1f8d0a96152901690271ac4315480d902620d44068315116d20d618388348b033abc1a4869c844f089c2c08e3a9c5f1aec7264df588322212607ce2f1bea303c2788c0c999b1a0c2254bd1830a04a25e7cccd179e105c5e84ccd8832106c66651699d52345a8b3c56505f936f6233843292d713fc4b547c5864636f23e1c7c5056e1f0a5f2c68317c922162818884a2cb02cc12f435f86be0d8a8b1c0b50af60f443804463826e118a8b0c1a309020cc23cbc52122bd194e32987970b1d457e08985a68f0f16c43c34de99bd2000a66fc30319be36ea3d7c7af180a09045c64db98a2e36e28abc42722ad457628681c6a2b7185429b51598a8a434a885d10b0e8d022604483a907290e4e236839295572aac1d28365001a003c7a3837c9e830e941be475f808e10ec7a043e98ebe0fa27a0cf4107c9455e2dc915588ce0fea8a9c1cf04bd43362fd90cca1f312243dd40d3834a0c4404a80d29d1f09b470143778af60ddc1dc44638346120487c8e8f08c53d2611580b91e9139fe2608e7ea2a313a42728552a29b16fc13c5149886e3edc2194f158b5e03d478a514583160bf25eec64117b9450e3608ff28b0b02cc7f28d13033a16142d350678456021c8334d9b8bc218a2458c19f1b3514f607b853c8a931a4c71582b08a87150c2a484ec860b0c4c18288b0a28313841bf51399146236a89ac8dd11ca114c46d512986761afc2be869c859b152c35c82cd0c55405619c8117202a17ec157512584de0aaa88fc5071bf9445e743816aa18f37c42cf4faf874a3fa2668c6b90b452f665ec8419080e33427d1c2c519b53dd62f0914c9d63072c60c484b90962d540ab8b7c9ce720a4494848b12451e1e28b829b03da14ec3c38cfd09aa073400382688b9b130426185cc9cc712f426180dd07b52bd625e84c31ee912962528fa291e31a64343859e87d316bc1f44145828a040a474c6c10b3d17e62fc84468cef0a2409445cd8a3e0de2267c6770a16134426781810d7617342dc84290be11d362158f288d8716e46d6417982f212ec46c46778d6a125c26745cd88ea1a042674149829245422d9c031222d101614282fc875f1b241b5417982f2452a1a1c6b90d6617c20bcc4b911ba0ebc35d88e50b6610141d786b5077a44ec36185c70cf605e433b90f108f6126440b88bb11ce0c541a145b5840e15522d9c2b3078d0d2e0dc834a878f04546f243438cae39cc1a143af880a0ef43a688e9078e16e42da83af22723ac422543af880a0f1c2dc88e909660ef42e683af22810f1e20285b30e9a0f1c25a85ef11ed16ce1de88e9227612cc7cb88f1229218fc276838d0e0206642d9869c955b18fc276838d08ed23a689a874d9cc61d343aac49522751d361e388da8b6f16dc2dc8fae878f1d5425a83c7097224b2398c51f1e550f1e1e38185077a346c8a546178e62185a2d9c68b0882450a216c5050be10f1e89d83bd078e1c042d9842c8b9b435c2dc874c885b0ef41dc83750e020e3420284b30b9a13b4216874d8b6a065422545cd8b7213b22d9c405096a0ef428585050b3a16cc2e68aad0b1a3ff448545cd880a142c2d98505096a0ef486388e10b1a133c233840315e116ce558840308222bd42338afe878f12d41de85cd0b660f1c23384cf11c116ce20283bd0b9a16e47cb43c7880a142c286850514be16cc5508aad0b1a0f1a2d9c74d070a2b5c500858d0b651d363a087350e9a1d4c8928fa314211736349914108960ebc758442d8c7e1a7438085fd228910168a583bd1ffa0ef489d914b08261a0c21684050d6a1aec53284bb0b9a23a2216c4951d6a060c26844058826452c89d911f080a0d8424a83eb08611016209914b2276101424a842c91e313a41ba9148880b447c8a586bf22760ef4532912908261a1435d88db07fe10141d9837506c215344784755877a3ff2209c4b911b91016209875508ce10128a8c1450031453e16d812aa29b1ac4816514b896a23828a4cf9707660ee41c68193228f43a42764eb18316064c7588478a28b0e342765143831a0ec423c51418892111c0c98693077144fe1de86b51ff944f625b84b911fd432e35a90caa27712dc46f5139896e12d448348f1882e2ab22e6c8ef0b9a23c231fc63f0c8613b289bc0b50771)))) (q (q (ReplayFast.packedGroup 6 0xca40c84891827229dc78e868713ee1a543118699105e167452d84bd098622442c68b090c1e4652448c13914ee3c7434389f70d2a188c34c882f0b3a296c7b884c31286183c566891b15ba3db4475843b15f520be53b84bd09863c7447883d48ed713a42728550827327dc55b81390c262a0416289f7156e04e43098a8114ee183c52d820f148a10cc25f84c10c1245441fe8011002a01dc25e88530aaa46445108dfb074618d644a81cb10f50e8e22a88770396224209cc197031204a452289f714ee10cc1f0882f13a20acc53584c309823cdc54f8a3f156e46ec4af8197031212fc77b82d311de242448288c90272174c27c8ab282731abc07980eb09661e7c3d284d51b4609ac0018139060e18d41d1876a94d71a1c25e8695205a2432522c9f70d0e12f42608695148a189c2c949f7832e062409480eb14aa3e146968aa7051627dc4e880f51cf200ac7c48d290df22b4c6968a7713a239e414589f701d629547c28aa701ea3e2436f875709863fa454f83e704fe29aa569ca5b1efe25fa568c82d214d2b2e7c28ac093e725ac4f94a9781d629547a28ae11f0a3d8c574896b14e9153e272854e9397130425f89ca94d32a5c7b18a68947f39e44f48e79082e2742230c609098212fc5338a3f0b6216bc2304a45897a130416d85928b9b173452249df8042079c4ef4a078b620a6c6e98d0d140d1a3e36b85c0895b2f74276419181d629543478687097a06240c884bf095928fe51f8d6114cd2a260a98daa927b3d8c51446cf81d63d9c52a45198d9e14623a4c749127910ae2158efe937f081456549679416259c4df43818982130c1c04a7d805a3dba1c0c51f070129c66c18ac0943314842a84a038a2a2c1a4b9cf81121125160168de88d9b00b4366493d8876353a49dc501127920b62d785b1105a282a49cc5590ab6280c7b489ee926f130425f8a711b062b4a48fc4c1097e29f46c18af6905b3d8c4f9446188c228d2414d07d104d19fe0798a7e8b4b0aec4b943c18782252a241ca7114ea0e7c53744658056365a204c4ff1c1a40621d1c43b073e10fc1d1867f08c903ae075840888c3360c5294409897a2382075c40908c203ac24186990d0e12f4261882900ea43dc1eb8a89041e1692414c1971f59120e204847b0322391c07581971f5a1a64343848101ba168a240c031143201da23ec01300ed11861598f868813205c25f848111bd03ae23d8191031203ac0b68409225611f2204c4bd097e0fd6838840910660f6e23f882c81d7271c23d84bd07b611841fa80eb14c10fd623d83db08c23d4c343869507ea1154241847f205a251a241c6870d2a12fc816893888131204245893a87eb130425f83f50bce1022230c68f0d0e130425f907f0ccd102626088dd08aa23921edc4bf098635d423d868f0d0e10242308adb105212fc2618d75032e12f407589450ad624ec48f8481077e20cc1ed8ad088c310242418197097a12fc2618461126e24d448c83bf237e24ec245856b105a2b9c1edc3db01ba3eb28dfc47b22571a3c3438828890711ec347868715ee120c414c5ed0ccd120e0cb84bd097e130c07589450ad624ec48f83bf15c212041ed80dd1f5a20ca204c483097e10245294483897e130c6ba8a4a88131184204892088fb12fc24188f5105a11f4414478fa2561e3a8dec00d143146ee2d785b1105f2a9c7b18a6a890712f441784bd0906248a857d1b90c4d41f683e881092ab022c09190ae87830f041e18954a03f386480f81dc880b0a3420251b98bca176427651b789fe10743268d371b4d39c612786791ce13ae604a8eb89b2b06dc6ca51b587be0ee28d9c1ab228a391a8d8c05f025546be1f58448a35b33dc0934fa580b23e928d5c0951cb146a6743816ca34f0c646c951a5811e159c11751a3835636940b551a1817a00628cfc3111c6545d624e814122e9000600080070211467624a84d303063ad28a9c5210a0a187469390d70aca13b2837c521040e15422e0c01f00cd148e291906e88d3170423483fc96cf08e41228b669b0313ec6c04be796ba08fc5f34b73982a08dc5b9505b80520d5a7e6c4e520b51e0e2b987829a9313ec7e645f5806a352208ec5f5023917f62fe811c86ef02f41bb51298afa454a884c4f7221143f608890fca24b12f48944117822e44928cdc0831d5d275e0bc89d6949f05e45274aa382f22a8a571c17915c529ce0bc8a72950f05e45434a2d82f228b2502c17914092b960bc8ae4959f05e45674adf82f22b7a066c1a70199416e274905a9a7f158469f411d89d204725bbd04b024d1b6620c8de88ceb02d43804333834a1b6436d8d6f0e5a0ccc33a8346846b2ddc11a8b5ea1ab1afc7fe4a958d7e355a198c1791529033e0678330998f1a8c86a4c31891638ca605cc31199607a46054bcd81560d3a5e5cbcd0806101c5e54bcd979a1064663434f8d520d3a8ccc6af069d465e0d884a302d9389610f85731c4a163a7ecc0751fb1465649f891d077e250a8c9c503151d464629082071ba9363601684ff1b190be617e82f90aca3b6a838c90f20e220827e3cfc719b514ee28b84f703d214ea3d5c02d0f5517de0f48f0e8a5b17dc296518f805a03d43d5518d806a01da876c09d00623baa6ffc6410c8a43b2425c84b1bfd1f5e0d181a1033e1f5a8c5c1930251462635c854b0c49172e2b985ca8e37) (q (ReplayFast.packedGroup 6 0x3a5c093482d9c0a098202bc05700a606723d8c1f511091e4602381f70b811e1e27987868e73140c705406b8a1601aa367c42311091b36019915c8c6b108c3be8da11f7116fe19d83390c6a002a152c0e101b2044c1678e03033a3cfc2df82a5027a022c0a645818afa0cd40dc9143016616042ce88e88b0338d48a18d930afa1b0419a82ed011616041188e150c36439a34ec08b03391a6616c86288d2b401c4714687980e32ac0fa8b3e85870b0c6e345278d26149c33a837c81d703ac7d2467f81d6454a291c0eb0a45188e07589548c4303ac8b7458181d61602152c0eb0549173607590668b9303ac8a6458581d616122dfc0eb202916f607588a68b5b03ac871459d81d640022b8c0eb20d915b607590d68a7303ac670453581d6388a28ac0eb21e9130e0758f9c898303ac7d044bf81d63eca25ec0eb0b7d12ce0758ec481f703ac07d44a581d6370a241c0eb0f6111860758dd0887f03ac6ec440b81d618821c1c0eb1b0d0e060758d2686df03ac6ad435781d61a720cec0eb0339066e07585bd1fdd065e8698626831303ac7d2837c82730bac1368f8c81d7271c09c802d01d610341ab873f0dce261a075c18914ce03ac52a8f8514a506261c08189032e0e0c51a419784c6247a0c4c13909fe00b4211835b0e6a1d042618a7703123fa426084bf08160e040cb838303363dec79e419b83360ef426084bf126e3d3c241839f14e1065e09c896b070204e427f802d08460d6c39d87850e6a1d0436484c314ee06247f4819b032e3da449b8559087e175426d84b3073e0e24002836e887f0e042058139084603ac52a864f14d21b3c0a781691e9a1b32205c189048a08fc1c1843f0702102a21fc13909fe00b4211835b0e761e140c48a770baa3e7c416440b898629dc7f4819b0272193c534840b1ed224dc6a48f9f13f9102e4f7828114510e0e4b58138870304e427f8f44832f24f45174189831204e40168a5b09ea3a7c39f873b0dce1e140cb83831ed23dec20581ed03d211842e3843f0701118623084a5047e2a4458444a5932a268c14589b888c328c4515828b13dd102e0cb8f7b070625fc2058b09137208fc518440b94b625fc20583818c1e066c09c802d14b63a7c39b86cb09ea145429a90a70b1a16c448f4197949604e40168a5b1d3e1ce43c887370d961cfc37384f50a2a06241a980eb14aa065c1c0853508c2287c0f48a17127215b42e48a1b1cf23e144b34461832e0e0434c868703360ef42ce84c312350e060cd8139005a296c74f87370d961cd43648515031216342998a170a76287c4bf839f16120dbc853800509ba12920cbca770066066c09c802d14b63a7c39c87910e6e1b2c27a85150312078c530858d0ab215b429a81c70a1a1724533418983121ccc09c41898e7e1b9c1c08461027200b41a98197031239e40948109051609f433f44618e7e1b9c2308139005a03ac52a8a1b1f0a282c2068966870329dc1c084bd041a213225ec13908c213fc2e3873b0f0a1cfc373843f14163d8c4f943818e6e1b2c1c084b30336296c29c8a60870304e427f8a771b0a01441c085131a02296a259c13909fe171c39d87850e7e1b9c21f8ac11ec625ac537446184ca04e2205c139081613d470b873f0e761b9c3c2843f8272108c016835301d6295425e84bf07c234c441884331ef1066e09c835301d629542e688c1087610fc2598a531f0a28fc0cd802d08c204e41a980eb14aa3e1451f8a77032e13040c484bf0252083c8a883fd01da37ac27d84ff1611066e09c835301d629545298f85147e23c453b8699033612f4260899113d2272c01485b11ac2182422a8613139a0b141079191112a214c4e081cb04be21ea259c5cd118210ec570813901d629547c28f6315d229d44b589d8887f296c259843f138e15c44e3813914b613d454b457194ee03ac52a84c1097e037447580a11376411a21fc4b3087e04e452d84f50b9a230421d835314ee2b8450580dd005e02840a789c71cf237a2259c9c702721734460843b087e20bc2598a5b1c2e1cec3c289050ae2286c3078ad08ae3091453381390b9a385c39d8785118210ec79d891e8967296c0758a551f0a25fc4848a0a887f296c2e688c1087e10ec09c835301d629544e38e791c2e1cfc39b86e70d9612cc7c2897f051639a454544b382720d4c4e38e79005a296c34386950c4612cc57d8f631e8629fa259c13906a639e401684f5097a12cc25f84c30c1e429c50185ad0b5224c42198961129e255c4a985711bd124c609c83531cf2130425f8f8a920b03ac52a89b11f0a3d8c4dc8f3b134123ae09c83531cf200b427a80eb14aa12f425f84af029e37a22e6c13914ee173452d84f5143e24144988abb11d626a448489fd1cc6271c2c5802d06b61cdc3658e6914062a141458acc92633dc453b49058b9a29dc7b88a5b143e20bc484890513f9242609c81e91109241652d8a1f027213d4014882f06b61cdc3658e69150a1cec3c289c705162b3479d827d14dd23c657a8a7691d704e41a980eb14aa28fc2018aca918312f426089010312065c09482b301d6130416987bb1181224602782071ca120be09c83531cf2271a0c8cfc904f104e609c882f14ee3dc44fb868709821a5478e8a5b0c4622445748abb03222b84254c60f087624c20c8c13913ee03ac52a84bd097e109469c84a90956) (ReplayFast.packedGroup 6 0x40e45ea8f1301063c6c2a080750186078c06f8cff0b36286c1b781e10596166c6c9860714fe0264505866d0cd209fc17c818b029612ac213844883c3306c63f8b3518e601147f341d580ea086c2a38211047602c46c981e319ba020c85481e10b461acc132853903aa073c13b8099141514e61328cdd010642a42d186b31b26282c74c81c9001606b47f1853884cb2fd4692826518e5078603a823b01be42dc03a823b043633fc10881e3018602c466e8a770a82151c0e4800b01ae166c06f80832152364c14b828f0ada13b42b283570c0e07846b88099002a29fc13c41e19d9a078484e4a7797ea31fc59a8c7309fa35fa11dc0b1139508d675f8235048208ec5f749cb8f5e2fd45be824518fd0aa616c821a81630aa467780b1139600dc7ff85a10d36339c57b811119ee025c5b28b089397363c058c07520f601d44e58e13016233bc53b81b3209615c474c8541055238d4484868305ae34024e5c54100ea06cc67782a91c6a035c16b89ca96130c04584491b99f62bda484d04b1d3229dc48d82e9213e24242d1837d0aee25fc6b488d9073e3114648823917f5370e35991869ab713d42788c8899df0aa45f182871cc9287e61e8c6f047e2dea168c02d174d0aa616b82a91bf60b44095820719dd0b4615480b31cc10aa616889e905ae3c4c1758edb09ce3c6c0d9807505523b9c10c8e5d143d0aa604182a9006e3f62154cf13063a0c7c1768edb09c6139c78d81b300ea08446ad86830551233e49187bb119d2bee27e8ed28553262c81c8f1305da168c5ee80df15ee0aa457d4bd183262f426d5c2d7052536860c98d1904bd33868739151204633846cbc08b1ff1363e1438d879f3e04aa6c2c4eb1f2535d600b822a9ab72b6c16b8d498a720842565cacb065534e604582309a63038c20590289a5b0a1c7cf9028870714fc49c83830655349e76d84e312a50b4636082d09a1b02141dd45398a4214e24f4c2d71cc9272e10881c91396002c7ff89e89a03084429c89cb1db93386684860698b709b419546458d261a1431345438c8219142a14c438a3e43a25eec33706ae29161b78a4483c344c430281e1044a38d252accf714a92ace06a80db006204f404b8ab295232a442e649d98426013c1098e8d0d2e27625cec56517392e8e359859e86030a041808147028642625cfc57101452e76177822c96cb1acc8c240e3830e06640714b0986563efc8a1405780ae076257dd19b05da2bea583c1ad02d92bee230853895eb262c0c28af495ef037c06b819c95eb408c273853895d313dc0824ae7830a3442570c33b04b6344c0298acc95bb014c0ef47f180261fc236cc02d0db12b6e19582eb205d2b4e8dc8fec8a530cec1ab825f0bfe14a40ef4ad19baa0384154819c959b11840ef42a385460d5a565c27b0601291632084ec8fe3003452247ef9cfe180427643bf8fde0efc3f84ac1806e3f8255dc0fb07f1180e176815d06550df6291837c8bff180c2ff84ec956f0cec11182ed156733dc0ce4aa789d609e22b1c56306ad2a7e3038356952f2e743078b9e95230bb40ce4a8b9db6138c6bb4a5b8a1237cc6fc8521151619fc35c85fb0a2a296c14889390aca18fc2e18648951737cc1638df8950b0cec67b88ea950340143364a7f8b36035c06f83570146181c67d84b294b735ac52d444580b2111253bc187033203a2060c087018129d60d5816a8d371a2434d859e82173d7c085427199f63eaa02dc1fd038a3cd472490eb00b634d430282710afe4434137909894e3008c27a8064860b0c1445d48f591ee23d440d4a6f812a2042535d0031de11e1e308878694d3020c17c822a94cf06340c2816a94c31acc85a859e94b71784358866894ab050c0ce4a53844a12b60e284ac9497077c7438cf90339291600a9042947f439c1184a3589f643646bd4a31831a06140b74a0b9462282c4084a3186260c444134a2f82ca057c0ce49ff99ee12ca347c41913fe1eac39f80070d1d1d163a283c8945702cc06d8dd52086050c478478f89ee1e3c4f24a298072027a50dcd0f14360622510c56d09d9287e0f08539143704fc7664a178406394a505c3171195280e09181210ae127f60918121033927de022851713f127ce0d980e693df00c47f042779db6020c2738277045527a6478853893b3152c35c8daf059a11840f049d18ae2027a4e6c4b3014509de00c81e1028609dc17c49cb801a42dc0f0405d867206b404c809701ba035c67c805d138f3a1c0ce49c193822d942788b62938313dc27e8ba2937333dc37149b1a146326223ac14908e926a65fe8b85048231da4d1c1870332039a35ec6bd228615524d0c63f08e5265634186930b4526460798c5a92ff310c64749678a023ef24b0ccfb0891257e887845892af1d9422c4953845e254c8734955814a0caa4a9c22f20d2139c6688550929f336c866851d0aa50d1e0e586a3056a42ec1a341fb856a072c0fd493d8536363a49cc3371bfe0d5a49bc3350d8212fa081c0e71f76040c05743db89160f6a498c14702860062392c8910c5a37ca222c4450e49247e2148f2892371304766490987a2348a199c2b503960cca482c1851bed23c619c8113033923ae0d980b303391c162f3914f052e3e7c31441fb83f61c146ae48c1a26e40ca453c8590f8e215c89b8f22912b0b146e748318446051c73a8d12905f))) (q (q (ReplayFast.packedGroup 6 0x1ae431685a3036634fa0d6c05b01ca3e7c5f189a320923eec02c88eb21ce408c4f9405b80b606b413882c722f109c602d81ad0bf60ce402c859905920e0c1e98d7919ba09c404b809902ba33e457b43d397c6038c7cf889f055d0e0e0d6805b0d72166428a85450a7e0ce42b284ed097a380a1b7cc6317e6090c63741ad835a016c06e914e84e3151435c8382835b09c40d683d3050e09f4071836f00b61ae402c8fdf19ce385417e81da87a706b402d83d18d7245cc773859f0c4a15dc8dc436f80b61ae402c86cd1fda167a0d6c271035a09c402c8df91bf63e7c2cc805b03b637fc698427197c6016c35c805922e6272c13883d106de167c2bb901c87a33abc8728b9c86df1664698805a84e3016c35c917300b23754138859f0aee2b4a17bc5e71e5109c66fd80e101b2166413842f1933a297412289f084e32e7411d8fb5045a005c27582db025209e40ca8381052508ee19b82eb0702102c14941db845a08ac271800f038d037e19c811f0c0a067417b8356816343ac75640a391c2239c40b848b00bb238471988ba80b7016c02e80b101be076c68880a283b71b041788d928147028c71a805900ba02c46bb84e103b609c406f805b06de049c02c805d016200dc051827119ce3f7402d83d3022a214c11d8c7d166a07bc60d436f850e20ec433884c85e30a1c7f940a384e21a6c02e805905e235dc01b80df01ae020c54584e109c608c40518e151bf604fc6718a4a855f0a0414382ae85e3016c44f8fdf04e21a6c673805d05e206cc47585cd1f9e353217ccb7b18de091c63142f1913e0a1c6a6427180ba016428490e71afa35e46f9800f1bf608bc0d6cd2d01c7337c0d6405d8162016c02c80e30d36017406f8d1119ba035c1388ecd04ba210442642ada1423222138c0970132057467b8af680bb038c02e80b101c61a6c5b2805b07a6016415680d701be180c4788270855b0ab406f8126855b020c08a8cf70132282c42982a997ea31f40fa8b3484e3020c06b80df0c062bdc6848cf7003600e404c832b1076214c17082eb1dbe0a24451868704e20aa40fa8ba71cf62fc2154cc8718ba25ac5e24271963a2cdc58d87391661038e058805b07a601642cd859901c63b641388277944e297411c89f084e336a466e915119fe035c06f8af711e23424087883b1d4e0a240e883570b26099621b84690865074628e860681c7016487380d701be3c6c76d8f931bf637cc28280e3052e0a54178859c81c7365c175859d052502c602d902080bb469c058405b80b20364070805b0d9a3e7c0198b65038e138c02e80e303a21b046c982871ac907460e881438286051c71e41d181ba337c09e832b035b30fc6dd40e3811608c411781430afa410a02ec69b033a04847e48ed9107631b47a88c7080b703744e58be300b60cdc17782ed00ba3b9c18e8319063e038406c819d00b2048456d883b1c1d017607080d900b2166c2cc84bf06ae2b446fd8fc919c1016e06e8be300b2036407089cb00b602c434d8b650656017409e819c816301642c0905711d10176090805d1c1d0196872822c80bb3f2441d405ba1ce365c116833b21c21e5c0ce40598162016c6c9805d00b201d48258e9905d2370c18281ad05f90176032805901ca08342d040598162364c032805b00b2017401b854b0d72339c2cf8e1520723f7411d405d80ca02c402d80590a961ae466f859f22e638542b0906920ae051c25640598162019403a805d01c600dc02c8ce707a243cc06b80df03a23f7402d8d930477298418241d181063c4c13889cc80b301d402e80e300ca0f441058d0f00b20742071c3d121d643cc02d80650162227c7ef80e319be08ec67382191f9e08b411584e720b108ee1e8805b19be43ac87980651a0a02c46c985470a8216642cd8d0f20d60de400984c11f6a08bc5ee856508821014451843321490176032805b0162364c4f4803701ae037c02e8a611416025c4ff830484231acc334405d816216642cd806513d215041058201006e151c108805b04ca0f4402e823b1b26165c505405d9ad202146b384eb01460d5c02e8d731236181a132ca27047a297211dc5410a8e40143348569144108466fd8599006e3c6c0418edb1e2613ac2b282ad14fd07565c582471951016e0ea8065016201d4072805b18e607862878d2480b7075403a8e9901ca02c459a81e100ca030c2c581e30046084463e84f513ee306c02d90eb0a5638d45298ea4842302c403a8b3500ca030c0f18201183601147f38c7e83c302c40ea8c7500ea2cd407285a10162078c2a38047018631fc7f38d2518e5075603280b10186162c0f183d11a0a31cc0ea8c7d09ea078463a90eb1836145c03a8b35004601144fc41e18186078c53880751669075605880651a0a030c0f18201041a07820e8cdcf1d99019603a80650a960aa2032c1d500ea085411d80b10186162c0f185a1202e337406b80df21d6020c854859f00ca0844692803909c6028c76d8f9303a212cc67480f9003108461088c03163a2fe45388bf68423090c59e8ca90f1e323a032cbf518fa2cd463a84f7004201920eac1d5040a37ec11d80750162364c0f18cdd20723c4c1088e992096168c53486b304ca06b65058273035a026405784b284cb030c60d8c7f166a01147f38cff18e508460ea82051bf602c466e91a522c608ec76d856509d6) (ReplayFast.packedGroup 6 0x2d524f9cf371e56160c33a49e983d2309a4e6c04f1ee6145456644699c8611a248dc91b2349107e5eb8bdf083e33624cec3a51e8e3f4a4c1c1850775254e1fc8ca08ffb254c6438cab178a1ff462e497f92d628ca42ec02f10b9254e0f68c17183a2eb43fe8c269273139c2718550926f46e4322491b9d82345a484c29718b60a4a453c3bd114d23be5c58bc51956317464381530c9e1fe2475c68d014a2b2a45cc8b9180923a63f7841b19d9234e8d28be2917b3f54470454f89d2153a45bcc71176e108c63248ad862a22723f4c9230fd20f1449248999842328c0f48c00907f20fc643466b8cd631b43078c70912b36d412f488b96fe00945dd485d80522d7a424c84d11ca14cc471484399ae1084669483f983a07a45fb483d8c6a2fc203ecc6b1832319c61e807d18d120ce77a804f1de602cc12e452b886e10cc24a83fc83070ffc295416b830605aa418c6b91271201618891aa881b10348c747ff84a62bd231ac02d0c691ff62118d8c8ff3108c83b464189d63f3213ac64104e902de05b88308d3f0cec47545c38226225217ac5c305e91216233842509c60e6400b84e507f511860e48460887b121421e46538d3e194a3fbc40f1e29161619d858488d70c4452343f783ee11aa07fc0ff07ed119628b84648feb2fdc644824516fd1fbe5d38bc70f5309145aa45a58b4a222c15c88d28f2f1b046db4623810e188a3c7d1910f032f4468f4753886610dc24e83fc88fb003c23e47459d4a3b0475484ab19e51c962128de28e0f21ac41e884881fb03f40ce47058aee14fc35c87048c4f1ae43134705a2b242ba381c7fb10ba0c54422469b902a0ae4402448b983607b463e43078916239a17dc2fb107e0c54183884285f71ffc3fb87f884eb09d417d45bf8b7e215a336c4eb0aca07441ab444b99f6112a316c3071159180e43f81cb1131121e2628486891310bc07d8aec890f39cc2438489106502c60588aae81c3038406c819c8b5b1fbc1ab417782ee102a2d1c6b922e516760d98d1087a30b6c1e845978afa14921cad0bf1345023604683948b032e9c0f48bac828f051c684456985b61c122aec68d0cd90466743811888c3002c230455b8062295400c453990ba215c24587fa8a57378c65042f585ea03f413c44c1829244ca081d049020512ce1338d50895b0cac255c26d205d0f4e42683d310e111a62d69146880b30b460481e919910f2e0f681f317d50f260488e87028e0caa1cfc57d1c550e6e84a8b5e872f2ff46418bbf1bea016e5fe8c1f03ca31aa02cc05b00b216821bcc7fd0fea0adc3fc41f996e62fb20dcc00d00263a440e3411d81f610ca08cc9310655039627084e90be1016602d805901ca35e408c86b90c5a04741bc857b207242c4484411d8f02039408e8085072e0de208ec11d00b60464316805901ca35e42c580c306f240e45fc8bfb17de07e484f411d81ca047404283790af60e5a08ec0e519fe06e48b18fe900b604643168059119a0474061839a86f3046402d8cd0837304740dc8379073e016c08c86b900b203946bc8908873f1e0408c85450d720164072805b0e4a312c6478c250b4601f482e8c9086f3016c08c862d0a8a0164072808312a506e608e805b1931047602d81190c5a039402c80c303721ae46918d0f002600fc006853f06f23fa446682390a8a1ae42d18d27165215dc7208c13023a079c1b48fe7188106e611c81b902321ae402c80e51af2016c2d1862d207224220dcc7810232151435c805901ca35e402d858b01861c942d1862d207225fc609909f03724174622439b991212b459e41f9873e0f248938f4e83733ddc1cf87448233039467f805901ca35e41cd8c0500b2016c2028e35023214840dc80e51af207e415641b9837238620fcc4ab080a38d402c81191ca200fc6f984ef03920e6c297858b018611a415984b3146a3f9c6bd81f90e6e1c0c38387531ade1cb41e58e1d1aba21ba259ce3500b222440728d79163911a62558119080a38d402c8e51007e23343c0889101ca35e41cd90e7018636045918b1f1ad22c941cf88bd109e0aec477411980b203946bc839b0232301203ec55d00f9046602c80e51af20e6c4f884ab080a439c02d82e917de2fa42ad81190f5206e449b857b1ad22fec03e897f1fd242e21cec4fb083a193469e407d80fa0e7c4c18f76823301640728d79080a0ab41cd8be901860e7408c80451b010e6e1cd84051c6a016429080e500b6407a1cdc4690736101402c80e51af2030c15684ada3263092234c4051c6a01640728d7908d2224408c446981ca101402c8d7902323b641cec39d080a01640728d7904ee036c0188ab302422e7a1cec0e5080a01646bc805b1d4e11a441d85a30d26336a1cdc4051c6a0164072805b0736148480f439b8b16039402c8d7921ce101471a84ab07360e74061823918260ab402281e71fcd0e76202805901ca35e408c439b8472030c06a889104ee304c156802f1b221cd439b86c90ea60f241ce8fe912fe3ddc6228085116e0e6a255c40500b203946bc805b213d101602c80e521ce3b6c7c98dfb00b602cc041857d0a421014709446981ca01646bc8ea71c6a22443418cdb107510160188a2a87a7072c44642c9859221321c1c56504590b2645d82b5219a2232138c8e5216621320d6c56506ad039602d80e520923e7c5f189cb035a)) (q (ReplayFast.packedGroup 6 0x17d6293807100da051c0d9911704f617d429380710366051c03691a9084a040a2fac527028e0484682813d05e20382293c1472042130604b8099036646b2239cafb180a13c460143ef9d9636fc118864308e50bee51587bb0b1109d613a84ec828f0b5c17d83ef028e06cc01c91ad0106367c66e43ef850e0b5c0d98147024e016486783ef05f621048af84e11a490fbe16b884c85f740840a3cd05028e3c740388121187e0bec1f786890d2219a217dc2d305b601d402c84c1066e28e417d8a56898301c409083ef83662e7c4e54147850e01d40a3842500e201b409081b307de36b455a86830d161a5c1be8f9b1e02138c26085270bea365c5f143ef84f60b1416d8f1d028e0ffc1f78663014a197478084e109ca17dc54f43ef85a6316c13d82d3028e1094090832b00e201b40d98c450206050c070414780e2048461f81b308620b1449d8a3307de02bc71e89f11e42051c78f4a33987e10c43db89f19a0a0a523dbcf210f6d24ee02c90cf187e10c409083ff050e09ec49d83ef0bee01c405789f11c7917de2fb800a93e306cc68485710117022c5f145f793e228cc4e185f714ad24ee13d828700b2433c16282db187e10c40908c691896192c18f8ca312761a243488666927701d41ff805907e224ea648c075192124ee49585891956300c62e893b1789328e03a885300ea2264648cef31baa20cc34f84e71a7131a60d990f109a63c0406c868909ca03ec79f83fc98970b4c6258c5b866e0caa625c28700b2433c16282d305b630fc218812118960fc41fa4c4b80ea01c4036885302321a7c0ec8898927724ec07987a51b463e223dbcd8307e306cc1f887b71c79311606a85710ab516264298589121524ae4b984551256207261fc50b1a4a3c048104c3d991232b462f8635178d30b66448885180923be65488ef18f9038e8bd80e2984313943a94bf397e6320a225c01707de112a56ec0a102ca27424a6c4f506a920f641e8bf71776253462b483d910a20f4603425b9c422b7412d4c138866126c320909307f920f6442883d174d2fce20c8bbe94b7190414949db992e2ff40f98c6a84a72f4471040c184a603024ecc6d5000e019a4c5cf3113b51ffe0c687fe92b715845f943c980260f224acc98b14b5156e19b855a8fe7152c4ec42a5854a4332336c5610cd9122e20c8dea887b068421e43c18916318a1dfc7f3077e0f141e048b3910622cc4ad8e4512b120b60e7882c8a9315248414c0989360ff25fdc9bb01423a0c13c4bf9a2d246925f9c25720452fbe7028beb9b6a344a3e6ce090ba117fe08985ff1ead0ed615d82b90f990dfe38083b50b060dfa2e2c5c502022faa338c04f2319149667986710a492fae5a88f970e0111965df8c9b17fa325c2328c1e97bf340c5c54bdd98fa183c640479d91461e725ebc0511f4d2f566438bc5195625ac62e4bd39a1215c474390ec8a6723e429988fa93b7276c2d9434986921b125b9c2591e690dee1028a1884b3387c12c40bba09e02ec05f837a84b3096487584e1201d2d9672a825e94c704743a9497f92fe298a59bc3d31092308a58ccea922ca0f62466ce1f15de19c2456cbf7190e07d459b488b82a62da212cce1f21d62c6465382588f3b222c6408c7d18e61e7462a482996362cdc5988635167d18b65fe8c9703ea2ce2187c8290c5a22b4170830f1051149646681d90a4a014c1dd4b518172468207cc0f90b9118b631688ca8b5b1a0c34586930b591c1e7608cf314a9028e50580a287af01641eb85a086f31a6c1bc45a58b4a1c1a1ebd18307ad20267738cda8d371a6c15d82b5101129be0d38eb894a729bc7198a52965306dc85b4b259ad619a20c4c0eb033a062405c80189647223445d82b711c92a063598a808d3b17fc66d455f810e1a72048c55f01212c7e054880494df29bc3e94b1d80fe34320d6cf1b035a3e4a584c5db0bd213b241bc433088620da04ec571013910b62b6842c960f15f47554af7918a0aec48642bf857e1bc40e048638cd6216a430c2ef21c22e723fdc6bf00b23fea361c7c7012a1fea234c31903b50d3608a85ad08d21a4c3618e40836b06d4360834c90bf11141dd44b18cca12c2228c86310c2114442f4af58a3e0eea56dc80f23712b4e02c90f695a301641eb47c38f861f2253fce211ca129de1dc80bd1ca129c65fe8b3903e231aa534c4bf09d929862838dec94ab161c52a46f386fe004c3794a5d80b2028252ac0bf04c11bce02c86f306fd294e3f08095104120de2198437088220da525c31902e63c4a523c00714f9018e011806292af14346bb48d789ea13ec6654869976e3194432cc7112d6314a407c5610aca0e02406c0f904f1175e39d860f12ad17462eb84d90ba1164639687990ad61642291c86910c90bee17d880d101e14cc29148a188e210c2291c52311420c3c46b440196a22f4c20a8400946b36fc1db4a2b919214cc463416b82d60dfa461c8cb118a11fc461480f85f62034299880e944f177c2f78db488cb183c232481581f2375a291c80f102905ae6ce852282cf062c0b5416182ce05840ce4a219386298c31a8a3281fb058c0ae819c81f303e407e449d828212745834a1b9f6e13ac8aa49ff90663f924fcc433086e45242338f6a93ef12bc576484397c60bac4e5441f97ae107c42145639b7a10da2afc55f0ac5222e445802d0052) (ReplayFast.packedGroup 6 0xbfc296822909d905ce0d98129031601d40388059065611e47798889021b148c08640b78102035c237807501ba036408e81b30252043c1d1818b00e205cc1d38469150a02dc820417386a205cc7798889215911a604080d708de01d406e80d9023a06cc09483a3031601c487e83a708f22a14113832b12aa1444330865b0a510e9e779888910990e8e02c86290526060c1d183510b25047603a8071010206cc36681c71d4613842728017157604a47e485a70c5202040d98059025232840c58349023a020402c83a708f23aac0b98954874f0d241d384691a7511be09580d78102035c74b808101ae39b40d9846e81af016486782d701ae037409080e105a6020402c847705b6272c144827b093b2f54451834888ef1b34143814304fa42743ce40d780b2433c81080d705ae11dc443808103663bac42688db115a228c201841912da2f0223bc081036601644ab8d771dd60b6c13e84e5157632841a48bd488df227c41743f198d6325c0f68c1e874f15541d1c3490b4a31b21cbc88f056a22fa1c7c33908dd0d2e3788d50869314cc42842b786d22f8c2719022833728d438341619a92086a0a3c8bf111e0adc47d40a590ea229447c8e4511f902060408161014a01c40a380971371051e0b081b3217a029403681b3010201c488b81611c7601d40a38129021e066c1468c21038d066e04081610f8a02940d9808102c238ec24e91b3094601641ea80bb0252044c087818b028e12bc2f38a5b0ea502ee05d88cc82c30294040814f028e05840498ab314761eb44bd828b14410586052812100e201b404081b300b2445c14381611d8e3eec4d18f9b117a26c20b0c059219e0204052812101b201b40d98071222e0a1c0a383ff0cee09ec21b85f702c102960d980812042026404b91ac810302940cd8081022606cc19c8571058a0bee03881b31d45066e2ce808185f602041a4834b03350d2605282fb01aa01b40d981210692020c2ad8c911f690d2617d80a501020d240748335066e4272074c12100e203a21a4c07513fe20cc1e98c1a84eb345413a42fb825606cc5bb82b3014a051c0d98059077a0b5c1a48037051635f40e3827d235a0b6c169843709ca3bac00b847b0a560bec5ea434983663bac040814700b20b4c3488a0b05931a5463f4265a13a372450540e983662e7a040c08104ca029407482df00ea1af402c8a4b02e620cc59b40c380b2030c1cb8889114d043664f8c05191204345e34265810203a40cdc0a500da06cc094810f022a046403ec0dd00ea01b471e85b3010620cc03e82c91075046606e85b313e503a6040812a80c7008c76780628103029404080d503260e9a040c0a5012606cc040812100e20a1c3d68b9e8103029407482870106020400b8093028e06cc77587ad05a60a2421b8265033610ca074c0a50126051c1ff81b300b23bac16b82870f5a049c6d4810f02220b6c1698289086e10cc132819b13f204640748349159a01642aa838e8693132c1a4438f80b221041c74119863e36148c08c090a4d02960d980a5231602940d98e311cbe01d403880a521fa04640a381b300b20fc436681c70ad20a4421984e50252424c790811504ca14ac40a8ee307450fc608c89ca823b2f146438b8b195232745448c7c82330fc408c80d90b11046608c81b311e2029408e83f106a21ee403a807100da051c1ff8059065604a41e3810f08f2161423b85550ed6179c2954585851a071c272852a88f306cc4788ab70b0911de0ec8889071f1a54616411d814a04740d98e30823b02940d990bd023a05cc08c811d066a0fc4070807100b201d405281b301b2342467b8ff30d02043c35b814713ee0e3c23c84772122109c2348277052504761f88119023a0ce408980e10b11047608e8589814a17aa08ec3f100ea01c408c80a5028e06cc02c80d90b12179c32286291e0604743b580e11a1233dc219873107fa43141ea458987e201d40388119014a06cc02c83d5095e1a7c2c28ea919ee023c29244af80b201d406c806d036611bc68483a38aaa076441d8c6d1832214c2c483a30c0511be41d8a3687e302948144119831602940d981288207079461940af9dc231ba052d021014a02bc02c814700ea433c13e82db0516212447740af850e029616980a5139601640d990211f8201d4038806d02420cac16d82c5219e0cdc08c869f00ae2cda052c059219e0b14052902107fe02bc13f85f72042029405785ed04fe01c409081b308de03840818a0b084e0fc41fa8c7a88df029481080af0bde177c09081b3031a050c64888950b9a08d2057c0710242051c0d982950866190484982790f6e3c8405781431a11029602c90cf058a40840908147051210dc21980a5095e0cac19b83f0814b051c144843704f601d409083ff0366029418f86630cba10fc2fb91650b9a2f8a046c46f01190bee17d885291ab39241308a5511a91a5e27f8d36871f0f541c789f68d2317b414a8c13086d149e716848883372b2c47586630936066a23bc477091109762878f00828f34140a38c3f0a4e01d478e86290d220354038806d03663f24094819519ee020c12e888910c51a462938d05028e30fc1498f0109ca06cc7e48129021e190e42182788beb3cdc7e986011b59149e0a3812a84ef0bac5538ff6828f051c29381210bea035469286211a0a138c7c982771565))))) (q (q (q (ReplayFast.packedGroup 6 0x30045c48245194912a626d84d903ee27aa0f7c1ef0dfe2b1a250c1d70d391276304854c83a706ac00581d282b704ac0ad916088f301cc2a84337866e11e418e914f05b63e7c14b433788f204fc19b81ab0016187c0958ec900623f8481585430a6911e60d582db1b5e40ac0958ec902b7002c4f74087810e056a23bc037052d0f2e1e58404831f062c0c78a9088df13fc2ea44098b62183c20b8408865f24c46e0430d9c8a05e42b586a50ae60c34319832f0c163892197c6330d4a0cbc3ca87b30b1e184432a446d8b5e3e3a234c00b07bd11460c989d100623952223cf1d025510b62d6844687eb1f943ef84550fc10fb686a859287ab001c08241c1882a055c00140218a0200840f881c08787002c75e43a7840e0e8e0278397806201da1cacbd104bd018e5238062871f119c5774349841635e21a3c031013611f43cd853486773d945d143398d0645f219ac65f0cb215b453440cb834a032a08ec20b02390c8e642883c861300c406e853485ff1dbc1ae415b9d5e256c1ab40c782fa031c0ad42fb8326217a173cea921b90b565f88657182d0ae602c809e856f1b3409542a589a2134c35f83d8854717d455a4229844e2a541ec422795a20f52111c2cb03f7073c894811715ce01cc702410b8b6203cc08541db870210b20ddc2e71ced06ce7ae8782833b1a142ae41838026003c03bc00b00ed05ce28f8f40828703ec8ab413d892a0fac8ce84d30d16357a048c2d70a96164c35f81b7028604f42a3854109da152c094812b0316064c0ca810f009a044c03980190c0e19b4048413d8a96164c86a811d0d7e06dc2cc813d0ada12f46d541438a96164c3fd854b0b2606dc35f85470a82050c2768173023a272c66e80930f5a04a4089866c82e7151c2a0814309da152c2c986bf04160b2c4e58cdd217e19b20a1c2d70286047414b41438a96164c86a86bf036e16642b6813d832a29b208ec20d0255046667b8231045e3814310410d8fca025441240e791c61f6c1e188d881c3004400a807681b30dd422640d798ba2cc40fa8bf081ab2d7c58781f51715030e6e58c88816f3aa42c382a281671c8c861409987d60fd204bc4a10cdd022e8a08364810310941b4407d928e15ac4a14075886e28bc67d8a6280e331e463a8c7d09523202036c5170399002e036818f0016053c040807114ea024c828807d1d2e28ec3d6897b0d9a2882038c06d032a06cc094807101260a1c3d6407180da06540d98129050e0bc2036c06d001601c404b8099137101c60d98071217a01b602c90cf00d901c603a806d001606cc02c876b12721554810807101b204f40708e4711e2048453a9191016e3b2419485052372186430e9053112a0d5c1168d9d08da424203ac075113e06cc536806d801601f455981b300da022c85e406d80fa0364045807500e201b400580810366016488b80b306460ca409e88f11a12030c074896d0d9a04343f78e0f0fea10641cb40c383660364005807500da01c488b813d11e2020431483a300ea020402c8281093902ce0408e96811701f40058ab3011601f4090807100da002c0d9911705b619dc143827b00ea01c404081b300b2039c05982b70939022e03e8121001604f4070407da0421304005c1b300fa06540948059219e022c0d9807d0d12346c0408059023a017c03a80c31e0e002a061c07d0116030c77c828b0729002e856800b06720cec19a85bf0c06115c0ed40c3823a01d403e808b010201644d180931d2e1eb44bd828b093901f6045807d0186047402c80750aaa06cc038830901aa035c751407d81aa030c08e889100b201d42aa90cd036604a408781150e62046435e807c823303540d981290326022c07340e9821e04a206ac0c300b2433a061c0c30366022c08e807101aa3a8c03a8fc901af02cc4ff80e7044e088c7c940c3823a020474b811d00ea06cc7e48ef301aa04a408a810f032601c4036808b0102016408c80c31f923bcc0948115021e035c0a180e9025e164a0a1c1830525046677986cd038e18a42728abb1942035e42888fb111e0ae406b40c38376400c0738119018503a60948fc9022a3bcc41d896d1796035e4288875069230bc44740d5823a048416280d501661a7c0a181fb01161dec06ac11d011603540748fba81ab0164040811d00ea0b6c1698229058a04840d9819d01aa05cc13f828901ae08d20b9c0d500ea0164038805f011602041528e9302e63a5c45142a583b60adc45142298d9a367c13e849c83f7324473541db90a222fc43a834911ee07ec447417390a222fc43a881b069223f444781a1068d047604583ec81af408c8b385cc811706cc045819502520164867808b066a035c03a80dd023a3c1c1c7411d86760cdc17881db01c5035e79c808b80b211bc038807501ba036404585550ed635f406b85050c3218748379053112a0d5c5f18b9d1395035e23780750116036402c855501ba035c32280b7112246441528d12816f01d40d9807100b23a8c6be876b002e433432182928117035c0d98e3b08de01d4045807101ae020479b8e491e560f3c27081c711121142045c0d7036638ec237807101020d8c23780d901ba035c0d9811d016e0bec04588f0816f035c23780dd01b2047403a807121fa02040d981290316043c1d1896d016e400c6d782d522da17842ec8173051e3a8c40a82791de6) (q (ReplayFast.packedGroup 6 0x7be28b81ee813b046401c809c862f13f427b8ca88617078c579884085e306ac77b427d8bea0f7a0dcc6f90f0a11b20cac5010ca9061e27e89de8233061c51b80810231061e1598195030e04a208cd0bf05e103ee0378073003103262118a0681672e340648c98810306e40408d0519110206059808101f609f427c81190c9e1572171c7351a6509f60dc828b1a0a322a0dcc0b3010203cc14581b91b9629f20dcc4fb01660204079848a82330a1c68280b304fa0a2c0dc40fb8232341414380fb168a0a2c5a480b312d6020207dc0fb0166020408c828705160b8c59f8d050b62193c242802d084611bc4bb87a485c703ec68280b3010203cc08c828b05c62d3427d853b162e054c20c87aa85c703ec04080b30b6213e432782e30f3e106c2ea42e381f634140408119016613547e8853b05c6091c58942e38c9e0c2c3fc40fb9a0a020408c80b3050e0a2c5a78b4716960b8c59780fb0c690b8e1458119169e02cc6828b4b084602042d88287168e0b8c7e8871509aa368c3cf877d062e11ba07dc14f02a62c5401b8ed68103046413e80fb050e2d04040820b1af2151a07dc34901f60204105827d050e341465782db0aaa016432d43498166007c13e828b18c203ec27c80810a12082c143842306b61cec3b2834909360dc428f83f908b90dc6211801f09f20d6c39a86c91962353c1b88c2909b6429c3048df2893702cc13e828b18c2108c00f80fb09f20d6c39a83490d920204105864f0a86136c24d8371048e35e45c9449b816609f41458c6101f6193c84b8609010214241058dfc87f318242a9434984fa0a1c059801f0516318407d84f90db23d14211835b0e7e1b9c38980ed18aa10e413e828b18c202cc21180fb0c9e055c0a990970a8611542d48349172a2e5c1fe83f9092a126c4a043498692020207dc27d0102142407d8f83197903ee13e828b18c213fc059827d0102082c14386d91af21732040c27d0516318408c80b30982190c07d8cc5168613cc0408cbd0c1e1b6418b909681f7341413e86430cae002c07d8247173103ee560823d18a101d60b2808508ce3cb407d808909d601d232dc23d048e313c5608b908caf09f462b827d05163184059865b0c8709f41438c54898309f41458c61050e19bc3218cb50982195a321c27d0516318432186510c9e330a321c27d01660a2c630865d1a0a41d43218cb88cbb330466284f902ae1b646828cba8c871944210860f0ba238240e040818076143c04084f3003e190c65f465b8c9e41d22aec41b003e157232bc60f05b6244a321c60f0fed173665b815317350fa607a83e88b1b054c5c245479622091c5a1443b8342284a104c3e708761d643b1845a8373320462a896b18e50466091812100160a2c1048d9f006602cc13e81b913a204620dcc97f14750466019820900ee005400981c709c6367c7cf828704fa0a2c07182d3023206e43ce8a0b1eca14b22a1c6971f7102ce5e382871772091c0598b550a77002c56040b3850e02cc5dc4485968a08f45964355a34a17341c1905701b20d5a19aca810a8e0cd459240b3847a2eca00dc0b3177613bc20b801b0f4a1cf41aa401b80362f1c30780b31776105c27784848037183c0598bbb082e2e9c53d87370d9614ec5d6801b0f622c6a059c50f174e02cc0f181f503d22c6c5d68203806a150a059c50b1792183c5e3852f04062f0c32688e701662392101cbc70a1e2e9c1018e6d0f51080e2858bc9178e14bc3078203177e16842c688590d322442101c50b179210945e085af0c1e0ffc27785d30a162f24307850f174e2f1c277852f13861e9c3d086fd0d9609145aa8abd177a190c57c8b1a803710245d3802f06a6171c4518a7b0e7e1bf47be8bb70406006a204c00b1445006e027800b144601dc5d3801b006229ec5aa873f0dfa3df41208bb71772102413d8bb4890b3bf42e88bb50c9e0a045dc4369890a10941b4800f0022286a1b9c37309b61ef232ac02b12ce3c2c4ec86fa83e307c478546439a4a138473681991e5518ce78581e309010186785800700c1157607985b11ec1127e253849f21110a8e0a780a0833303742128ab5054616142ae83de810f0664043418f831a063a30cc4f513c9112e008844a8c031ad430c42fb8016463215bc28b056d036634982fa8183180406c405380a603020efc00b1fc107660ef84e909c22fac0ec43c9801e0f22310c20112b108ee177823a8c3b3bd44e646198c76421a066c0930199182e0db903c8bef40ec44e45f58af6089a2edcce70d66199c2ed90c68bd739ec5f88c5f0bcf09145bc45d9845a08c46d0855e8b7f213447288490aaa0aec63645238142148a2d6c47f11bd169e6318c7d03e62fd22cec59d0d4e1aa4462459d921a1abc4644103820630322c7c3ff12a51626018858385ae01da1dbc5830cea1c0405c8193030a0edc2c48fdb01c604a22c4c58309ce4694811870087f70a4c8068f1e81f73cb423384eb01120fec7d880fa8b0b037401a805101160eb408a81b717a515a601b8509023a071a2aec4251dd1156e0428031131633dc5174543809e01da299c40b025514b63f880768a5710ec479452980624022199c84d0fb621c445d888d06661322293c0a116f9148e6d98b848a23084c230908a80ab392452a805511a9134681b8af50a99130665b864d196512f600580a0895f) (ReplayFast.packedGroup 6 0x9dc1e4908f01f104ee02a84cb060210ec03b81ab0252043c00c8d950226126425183c70a7602f471c80bb027608340ed844502d63cac315831d01ca0a420edc4c50d2a2f646478c5f0412327a09dc4cb1b8a12642518e3903560a4c1478169063a0d541e4908f072214b432481db0a21015609d80550603003400989b880ab10ec0d5800b054a04ec20f847521e20ef426986850d0243ec8b580bd1c72101409491b30316043c6ed8031061216cc00c903f0776020c29d8e491e0a3cac02a80e51942084c33583011165107e0d5918a827706ac21d813b031a012c2c4816c827710ec87881ab00160a9487d80bd1c7215c409d8141083e0e946758eed09c613ac24485f10b1e236a229c07300de0cd220fc43b024243c40d584d30d0a002c15290fb22d602f41dd845300e6164421b85551092107c46d45918876048487881ab00160a9426986850776114c018867702e102f621d81ab00163a5c01a84a31d8e355c23a82a50d0a0484229859100de02f40c883ba8b2306ac21d8e97094600d423a85892351114e1d68051066910ee005845321e20ef48b581bd1c72164429788e711761f6c21d88e28b23114c87d916b1c721a5482288491951114e812914f0b22237422988e48b23128c46d4475801606ac2518d571c7646cc3408685025604a40188111021e3a8c2d9903f15da0a940458b1c887716446634405822a1b8a1f9c01907e611d21e5c6a90c2e10ea081c4050796040a2c2c58503ca07cc61c4199833207940f98b708b0b30440f68bec83332d8c0f68b5c823304640cc4581823217621aac11906a901d608c80748ae304644fe456d823220322afc1190b09156e08c855a8abb04642af445182321142184c119061110b608c842c83b704640ed41438232050a05bc119016d058608c81608a8f046456e40f9823203e20c4c119031105ae08c816a869b04641a6454382322b6a07ec11901f905de08c817689130464244437d82320df202bc11900ad03ae08c80ea8a8304642e4453b823216f229ac1190ae114b608c856c8987046429a44c182323a8225fc1191a11129608c84c28907046425f432582320c9223cc1190949102e08c848287030464205435782320e021a5c11906ad0bc675a83eb21550b7e028839684ab046412a867e859f00cc29642cd8326421214fc8030f9509be16f85fb19e2433470182cf0016130413786b9053e288c14289050c4a46242a28d7d1be200343108a7e853f04642fd82cf04de130467890cd053e17946f88e8d02560b3433f804f072e08d2137ccf11c0609bc866853b05e21484448834b1f3e044c16785fb1eea1b8c484434b823217948dc8479101e2fba178c4c10bf612ac0898e03059e0a6430488130c520a14178830f18c631f45dc85a717ea0af4015834a8a770b3c0954533840e04aa298c119035615c423644c1859e04ac7018283219a0b3c26088910c5113067018283059e18a426090cd0bf63a240278113055e12ac0058939072e11f41188be2898317ec7018283059e189a24dcfa310750fc61f88c02890b0464299442b8d1629121e0cad311790e6e0cf81a100161f521a3cbcb11b50cd608c81ab138d095e0db8d1083d71afc30541d58232150435984830669064608c80351e023a5c23e853509c6142c1cc8f95114103fe08c83468037006c0c880ff17c5064608c81eb0062002c00d88891406027a07fc119003607ac07f80311112002c311809e81ff006c07f8c030736091465440ff8322006c1cd802501fe075420d860f09e622e412b824517e20efe77e80f31e2d095e00d888903d309ec4e541d58036301c4f48caa81ff07a41df825703aa006c1e089031112300c21580ff0f5d055e01a83c281ff006c481811903d600c400d81e31112048c0058ebd0a6a03fc7778bf681ff064400d8419128a3d140ab8bff1132109c07f442b8a620b1430141e9877e006c1e0890303d20fc61218ca8877f006c1e0890317d2090c6124257803636620eac3c103c607ac0ea82570fe20bec1f84257803607ac444819111321054754812300161a142be84d3144e0f741df41d58232006c444827f1d5207ac242857d04ae27f42158a27003607ac0c8883f0832303c34283bf17ae03fc0ea43bf8036002c8328ffd077d10ae21581ea87e3097c00d83f1120512160f587f104be006c0f183c112060bec1f8c01b03d6064441f8419181e37ac4a280ed02a63814018839a8783006c144888883ab3d144c88dea8323006c2c08bc48037020400d8ea903d600cc0f1800b0322038458383f0838f16846724191803607ac01981e30322002c0708b068323006c754800b07b2006c7fe86850729006e0f5825d03c607ac24280810936130477183c10066071c27286290cd6006c6e681ab01d2064200dc11903c6020424d81eb0066071c260848500362a2c451866b0c523b8c272800b04e609b47998349086e10cc1fe811515b9006e33586291dc60f048b08dcd04da075417c801b03da222c34d44858102126c24244c18502121224dc1e30d9a07aa1f8c00b07ba33941f844858ffa21a200dc01b179111be08c89d088db06ac88b41eb908211bc23681f703d6308a237c841164e2cec0f6846d8102219a14ac29501020a421fcc57b1d8229da1b8c2011bd90d6e0058db2824b01bc09243498b4a21ac44d8eb11105))) (q (q (ReplayFast.packedGroup 6 0x11e03c899f008e00e4883804700720d8c0238075084a021406e8a6516b61d9c37e87610e82011c5278af901ca2aac0f08a01070a2852072ca6516b61d8c3d087670dfa2be430787650f160d1c5618ac913f6173c04084a915050376532804700ea109404283470c1e03740238075084a293c5328aab01ca26044bc90ff131103960238a4f1a4a138467f8039096e12d41e18d431e561a642af83eb12b903765278a65096e12d44ba8ac31592037432690ff1572262c2e8814f025e1e92042ca4f008e33fc5328b0515fa43fc56b8aab158a02140728984810b12e425a910b021d01d60238cff14ca12dc03a808513c62bc400f83e8810b011c5328b5b0ec21d5c0f091190412277203ac431149e011c67f8a6500ea2bc44be83471e022afc27081191e5501d6527804719fe299488c87590eae1d8c3cf807504ba037478084ef16b6278c50880f50c6501d653285af008e33fc4c28d4b12c9011e5328075008e44bc180804780ea011c042802314ca091c53289e10466279a023c00b00ea01e453284b7096a26945588aa90c9a011c3b6818a808f01e44d28a65156201d4554864d001612dc25a804703170a8c24940478ee61e9453286c9149e2ac403a8aa921fe2a843268085097612dc25a89cf008e2a741d28437129625243008950808f12ec25c804706e50216005807500f2299404289a515622aa44b8818b21fe14a4550418b810a01d4130408594ca105c11f8075039626044f0807515fe293c532802d02162b54042899d1586062c57e83a7144a0d5436482e28397072c4f38a6509fe123c3b89122847f29940058075149e01e44db89b312c61074247823f0eda00bc364874113260e144d58a23132e0d544d382911f5e26d2130d12f14c908ce27f8232847f299427f8079136e26cc119c2ff091d01d651e8a6500ea25bc20b823e827712ec25c84b508b61d843b286c90e76099a03ac1cb14ca105c4f3807513aa0e143a58fc480eb299420b8a4f0276037401880851316267403a89d3086627744b0852a8397299420b84b9096a3d6c699413b949e01e453289b7134a263c0168423021626ac09d89b50466119c1c7908f011226641238963039608e44c94247884608fe25c84b51eb6377a0e5c50900f212dc005820d0102288c4a7899704c2224c42a81cb10f108ce03c8a65134a263c016911b135d042e1c2874b1b4d01e61198a6515ca0cdc57189d7084201e4567864d047e28b4047856702aa009427c810b14e6091c5d58330866f08cc5328ae509f20cdc5518029082e0d7439d8765048a28141af824706610d7e20b84b9096a11643098287150d0cde19b8adf084a091478c8a04866f0cdc55182451a0a281219bc029222908ce5328a5f072208cc01484f9223a0d72119ca5f079228f4682823306be0f8419b839114be299425c84b50c9a091411f89ed15de10ec300841e846728f41e48a5f046634141afc245140108ce51e83c90722297c53284b9096a2aac21f844504660d7c55a892c86bf2aac1608412846712e47088e9706be2bc4119897c85830b04341813c888b44f45558ab4887f34143a3875d0ee244642478337848a0cda21dc92907d624ca20fc41f12450f261c88a6514be0f2451e441f896e12e425a892d07d624d21e4c4bb15b21d443ae9119079209146828a09084a236a1e4c4bb15b21d443b8848f0f0a13e41228a0d048e2a64140808114f22a343098efc8723297c53283ff082e106c4e78f19048a26f21aac4bb0972404a119cf0d157d01e603c84bb096e44041194347897212d4307895f1e5d0cde5008a0d06d22822199c16b1b210c4e25d84b70972245c48c83eb12290c0620b8a64852312e425a860f08b23d644a64267931a0db209dc4b9096a04ea119c4b7096a4412104c4f31412076e0fa865483a713fc7dc8d610e6e136c3c4418b9f7205ae6a28f2e8277175c7dc412f8ee6124a087c4bb0972437a072c0dd0a5102f6159812a812718441338f7c80ab02f40498081001606ac21d805505ae02ec06c82891a82053c45187ef128a1fd206cc081139502ee018815f0985029635f859e812706ac8c5843b00aa0c040d581290316024c53a80d9017601dc1a883c7014a044c24c84a30a7602f446d8ca117960a3459187f303a5024e18080bb035604a4087800b00320d440528e39010603941de809311b222ec47387db01561a8c1898e5881cb01540b48e391c9a43543408fdd060a0b2206cc0a500aa06ac21d81290016044c06c84cb07b215f468f91910b3d036602a8499035604a41a883c70226128c29d80bd1c5e2c8c1a340bb86a2015421d80a5035604a4089818b0016003c039803114ea02ec06c8e2f21aa16fc45d40d989960f6468f8e211d5e10fa05dc43b035604a4052807306a2044c02f800b017643541de8332817710ec0398ef303a6155459b40a5835610ec02a83010252062c24c83c7014a003c018803314ea02ec5f18aef046603641bf84cb20d20d2a052c1ab0876015418081290226126425183c70a7602f471c800b014a04bc7178e4d06fe1a142ad8aef07723cac0728ca1028e287a052c055060210ec0d58129021e00646ca81130932128c1e3853b017a38e41de84cb1b8a04ec05d816b22c2056c05283371d861a3458e8f051e560394650866b124d029613c85bb194202920b5c169063a) (ReplayFast.packedGroup 6 0xb3208ec20f023a016475389ef1c1d056620b8cec82ab020c75b41438a0a120c2a8410b88c2077207ccba7178e090c5dc401182aa00442ee83290286002c0d5810b051e056407c815b17f505660d583291d02376c5188ccf1bba14d42b680311dba013c158410b802209fc81a82c50356055419481430216056432f8ddb146214d466e8f931f6a139c6ea8fac82b3004413f903502aa0ca40a18159033a3a040d68cdc82b3055400582c5021606ac0a18329002209fc81a815f0cb212942288e6b1e2633720aac3291396050e08582b7002105066ee8ddb1462114a003c0070dd904f600386ee825f001c0bf411b800e1b1a08cc3bd038d043e08782d117ed043e017802b1775042e194905f0216004433281ab02ce299c08c410b82160b5c6c3800b03560b5c07c80110cbe196408584830a0a057c4dd810f0b762fec13c84ed1fc208940188160821f0044332828e82170b5c08580311da9042e00581ab094e004471c846f022a17842c9401186523d940058327025e43bc253810b027a3c641948295093e328423d8e39021e1ac40a086830022042c09e81c30652046c16181130a6105063f48147119d043e0878011021604f40e283290cd218e42ff410f80160ca414a810f0cd2150417a89bb14e904be00883291eca0ce4097413d86520a5a09dcfa90356049c0b6818d08a504be0ea833a8233114c093410f8c7a0c82085c2d7002103e685b81130062151a02bd1bd035628c46ed816f066a00c46d4401180ae0044194916080af0ca406c80118652015c01c8037052a0a5c00890ef093e002c1938ca108f638fc1598e390fd2233a008c10b00ae004419482950c6e084202bc32900ae02040058fe119b9015e085832900160c9c14a829721de38fc3b48ac102be059424f8f191d06043c07c8d130ada1acc35880570a9e32843358348821f43bc00581930a8d042e194800b021606340c28193021e151c0b7410f8062170a085c329058a11dc06e80f782260cd206ec00b237902363eb8a53233e232c3e986a114de1ddc0be86e8811323841838816810b243c3f08821118a1a8c03cc80502fa11aa03ac487121e208424688f6808f2c74113403f8a0a14b42764007808e023403c80dd000e0a2c508400781ba011c145804701ba187c03a851f0a0a01e404489c5000e106401684b9096a25a42a9808508b6078c01f8f550ecd0376095808981122964046c9c5000e106401684b9096a3d6c6d84079938a001c20c8078811301d402889c5000e10640168a4f02e629240858a5e810b01d44e28007083200b45028a1502e6042c500407580ea290a03cc4b9096a3d6c53d4075938a001c25d84b9096a106422d80dd0275001e51e80470a16349403c808d010a267c03a8029097612dc25c840301120f941f1800709b245fc1b6408980ea023404280790806267c01484bb09721d643ae87430e763c941b54079811a02140238a4f028203dc8a584cd011201d44ee841900f2043c578408d949e050407b914b099a132c1d2808d072604ba042c047149e050407b914b099a02244cf80750052274c08c8abf08320214562408988ce02240a1411980ea274c20c8047021f14148a580f7096e05648a580f70282011c25c8495092e119c08788f281ef03dc0aa807513ce13ec08c813b13a504660a08a4f074a046207bd14b149e04641e683cf01ed04660aa807506a612ec48a8313085d03de8a581550282293c1ec83a5023203dc46d4119827a452c0de88bb097244f449780e5023220aa07bc4b701ee237a09ec15500ea12dc25a8aff027a05e20aac15500e9050603a816b0282055620c841113c105064cf8141070e1d0439a905b00e905060b58075133e12dc25a8ad513aa05040aa817989221dc439d873282d7452c89d8497092a11ec03a899f02d60e1c3a087351d2a05e420c89c482f3267c03a914b149e00a402385c70cfa19ec25d810b122a24a432983cd124905ae8a5913b092a050446d41598eaa24820a0c0750832275208cc99f02f219f40aa81531586046444b413d933e279c0aa8afe81ef04f434180f6825f03ac1be4119933e01d4014833281ef1a041784075897201d446e40e5893205040d8816c80eb01d44e7899f01ca03dc5548155102d03de0728075133e03dc4e78047102e054c5498289078d03de0728075139e12dc25c84b5120e03dc1ff83eb22222a9207bc4b5008e01d44e7899f1042054c2588a9281cb12d402a88e080eb01d402384bb096e12e425a850b01ca03dc23d8119025e241c47689010b6e05045568f9702da0dd44c1412f81ca3ea40d8816d0282011c28584b7097223fc1b0891f199a355a08cc0e508f63ea402384b709722aac08c81b102da050447f891f0891046655580e508f63ea4023850b096e12e425a8361120e46bc48040f7808e1d3407b410f885a17e44fa40f793c2011c48f810e81cb267c023850b1e021d341b0891f07fe039408c896513c227740ac8bb901ee0a0c4e440f7897612dc07b8a410ebe1d6c4e9874f15560e1c4ea411982aa043e8898aea81cb011c3a6850b097612dc25c84b51032208440e881f05820dd455589a080eb267c02384b7096a2a8c4eb80e500ea2b8c0aa8821099e207a072c0470e9a267c0238171051a28141228ae481bb135c1d78760810b13d4700910280f305ac70b40758e9a)) (q (ReplayFast.packedGroup 6 0x2464d8bfd0e72316413f8ebb18d500260058009190608045fe8501177e106c4a2814f0a45002610080870042002478e89da80132efc1008bfd0056021c63585010c261fdc64985c70526098c20d8a4d12ce0afc78586f50df61be400480f101de1c246d187850e3a000c2e885d3057a06ec0d08e7709ba16ac14c872b0e5e0fec38b812f188e0a74125822080432efc0438c6b0c2608045fe85010056106c5268b3914e205cc030802103e20afc64b86fb0df203c407781a519fe368c3c28b8500061744062811b1ced021e5df820117fa076c0f189670df6368c0648b3904161c4c63b80f3010d03261008bfd0a022efc0ed81e312ce1be43c2802b08363c7464b860f019207ac2e841db84022ff42808bbf0056171c1018c5904f631dc1058b391e3a0b1464b81230c1e11943fb81db1bce324c3928c9484172efc1008bfd02e6325c67f82411709080e1008bbf01e6080c6d187a51e76325c67f89b084072efc1008bfd08363e220b9c41b02e508066828c83177e0204635861312d6425c62c828103d731dc3278c98839b0a1408480f318b1019e4ed8067177d070e30881d28193354437c87851dfa021e13d8c5880db147c0e8406797fa320c7c88c96808b316407981e300ce2ff40228c830a062fcc78540458566019c10d8507008a307c290809117fa2ce400f8c5901e6078c0368299010e3ef478586fb08361b5464d87b5191a07ac727408780ce2ff427e8c9880db2ff400f81e300da2cac64c406d8a0e02440f186f90e3a127415e40679672011460f8c5901e6078c1008c9700ce185415e87190e3a13543c584a904d1019e0228c1f0402019c64b8b39003e316407982991e320ffc08486e10da61e446468f35008a307c00f8c5901e60ffc08486e10da61e4464687630d961b7c26a861509521174135843905c23a947034067992e316407981c31905011662c80f303c60a6c0368b39003e011404386d100cd01b662c829b03920acc07981e300da084c5fe802b14a2326c0648efb0852324c29e8d89130d032614d80f319061de437a86fb19fa13546d1826909b607345f9800080db083464b852f05660724109821918b201b464d80c904ba320a036c52f05660724109821918b20a6c0f182030c2a0af438c871f19fa368c000806c840714341ff836717e506566dc8e9b1b6106360278a19007e39420c2cd190a4214cc8af40e589ce138c0e840bf89060742024c4470a0e33fc1b08365001e02fc0c2855500160f7c1ec80e507fe36cc02440e583a2139c07291970732063426841859a0a33fc0c282891395061605f850706c234140c240bf8a0e3c048a740498a0e0744290851f16d22e0405f8b551c22078c2148b87040601243a485c0817f078c5c780bf04163c745af8b0f032a2d5205fc12b041a2d7c05f8b5484073c7458740bf971e14040df81e312ce080c37a86fb16f233f46d1873d08363c2c00080f5170e084428380bf03a214845b4421194f62dfa05fc1e30a0e074428981cd05323c7c05f820985d62f8a101c9670dea140407985b11e161084207842317122e1c5bf83690a0e2e0c5c681d10ab21dfa0f5cf3504aa2dca0eecf1d171602045af81eb001619c400d81dc83d7078c78e8b8b01022d7c0eecf27171e05bc5aa41db8836070432887cc8217042c00d41d99e02138479541c78f860ed40e341d18aa602442a6418581223c7467f8b0b223e141c2a9851d1d0a146c6f990e707fe02fc0c2812b16ca435413d80e30fde33b4429822d05aa0b8473d41858a0e02442a98df321ce02fc67f859b090621845f14155973a2f8a05fccff017e02446cf89ca817f155478e9044810f33f426a89ad1d6500fe017803f010e4354839408780ca0b14017809122a215f43f887750b3600fc032808121b6074412f8d21010e272a01fc06501220204017857d0fe23c746d08c4302aa166c0c1877521ce00fc45180bf1d0a3ab43458ae1147e037e170810f10861fbc2f58cec817f166c04881230afa1fc46878faf04b20b9c05f852501be16020aac065012215f46d08995089a1d147f44065812204ac6c380650d661b0434180590f0214848af91910dc612b44e5815519b901962be809100ca0b3c095406580ca0a4c048802f0afa14146f9839480cb01943c7812a80cb15f4048802f0256060c08990e7025206143d18e21054e0d2c1798230805f07642be802f070214fc04881db04b6159430d883100c9076e163802f83b214fc01785fb0c4e150c129402f83b202442be802f23220e520ecc6b91c29075618a8c3083972d9c0fc41c78f921f6415a87ce838713d424541bd83c6080c00d41b189c2139c250402f8d72151429f848504b610ac2b2806480530b2402c8db30a4d008e0148023005e2c320d6c5df0bde37c209ac135043e39c20c5c09117463d2c2ed413d8dd204f20bfc0910b4105e60c0914482e713cc0ed416f8c1e00ac4b38e7d0df2136c3c28d4a82d7024410a41679fea43542aa416183b2006a08ec11d012229ac16c811d80b20b6c8de877502550456113847d00aa3ada032c0650461012e02583ba812304740db8091022a29b2048c11d00aa365416e8059012207ac3dc88bb11ce1f6c46e881711be2364055843c823b152c83982dd0a96411408e820f040e2abc591411b82361c9a0afccad047231320adc44f075a) (ReplayFast.packedGroup 6 0x33623d80cc83230f1435691b101a5063e46483151049025e30d8830807f02044e58cdd012e3b6c2be8da100b200fc7d680a0812f337404b80e482cb0fec5b941618d1a1acc0ce82830ccd051e0f1816080af002c02b8170819b029c0668a6681ef006c431409f80ce1552023cb51044d00de02c80a100b200dc04f807f237a3a1c0b28569014a063c0d584bf01ee13a4379804681ef00dc02c91bd013e01fc07b81ab1d0e12fc2b48ce71fc240ac4dd81af0102063c804811d03c209e40c881470326255a0a3c29502d2392c64283fd086a051a0c9c1c500b215a467380371fc240ac0b2859f035e00440a781e106860a341ff8193060a2ee20c9c193188231cc11e8c888327000c694873b005a064c6d88ca8832713ec4a241918022053c6328bb718a6235c07983050f56318c14688b6831f15a42d0418d990e2eec6458c1d140e315a0c3c3c1001105960f0818d14ba061c2be903901020a540b2818f028235da0c7ca311bb602043468ec30afa13940e281ab0a9237720b2c059031a061c14a868d0afa40e452e8ec3006e151c0b28193031e1394089856c831f06340c382950aee15e46f890311942190446d418d94ba00440c3868d006e016428689571be202040d685b92012050402a8b02830f01642b485a1023a0a347f88c85010219ac21b892682bf057c6034185873a13748db412580aa0282088c11102490606005848082fb02046c3416f8a120dc20a9c181031d052616581b08287350419141398606099209ac4c5125504be2c28c0a818f067c06340ff801603fa08dc26d055504665db811903e607b45d24119975207945d740fd88f201da078c311012a0922076c0fd01d9013617d804d1bc903b60788009009203b2078c3bd21aa03bc28383bd0232016487b83650af60ee400680f08233036c07e911f01dd03f604880ee81e301648c6890481df04ac06d8f010a1619ac47240ed9a0a036c0958f011d2e1384285866b05260a5c00587ed0606098c02f83bd17a203bc46881a501da1cbc39386dd0e42354c06884c9123a05f444085870fe2097c70f8139043a0b9445740ef86a23b641ef40ed9a5638dc351893f0f72251a06dc44705ee18a2064c84b02e2205a062c4f5032902d605481a50d5a34ac0d987270a5e35bc2e5821681370f746728008812f15842b28380810f024410d40719fea019e011800b00ce002c16d802308fa01c42f2814320a628645e88d8704be20d45f1407180160b6c322908d0a2a008c49c81970a120384149829704121502011c2db1b0e002c048826f2322008c5e8847d0e0a2f8c11d8fb48047008c6c3853f0a860a5a011cd87046900760118a9b164200745b040678d760f7a028c5f317ca14bc1e5404b9ade1c8409a4029877a33948bb90f68027004c006879b0016026c23c402187e231f200acf2700163c7402580150b420b6c05a40159d2e008404b8015045200a2010c04b0102005478e8119044e0082025c0351a0a0d942858296802b002c780850b1a0a0a5c00a82d708f90056780850b1a0a0a5c271801500a200d40258123001600d41d48191073215c403781488097012c2c140159e0201441d586850d263a5c01a84e50a16141c03380770016005413e8e850c16178c1fe807080cf078c283850f0a162ee463e8c8102de2fd2028c067010e01442bd8d250a0e3fb405ac70f17ba2442028c067221a3a5c01a8f0109c6031402881d9003233ec06480b50cea036c2608d62819300d404f40c5876644dc6b191751315021e77780679a0a272a030c4c711c1016e0dc896680a714140e8404b80a2012a022c573015233d4733824e8013002464d8045056e00860298c970042002464d8bbf17fa13dc02d806107fe10a464980f504fe276c785406180b6002464d80210a160a0c5ed89a880b72ff40298c970012326c010850b177e3164079805b00c22ce43168af915d21bec36a8bdb00d202545c2406198b2019c02dcbbf17fa03cc02280210012326c1ff84291926016c0ab8c8d07ce341c7c4405b97fa014c64b8bbf0c5a3c3a022c0530012326c010850b00b6011403083670429018602d8f19004101160048c9b177e01840fe81ff008a31aa030c05b03c6014c64b8009193600842858bbf17fa00ac27b80871672018463b8d510df61b542e083d517b61632043c05b00cf002464d8eff00410186029800919360a2410d405b80a62efc0048c9b004210a464980f507fe078c64b805b01023c445fe405b80b6014c5df8009193631ac10d8045850a011202dc00919363c9c010405380a6111c01040538042002464d828b0c3e018488f805b14c2061402c83f900423a2c84f89b118ee014c01c80fd1a39016e0108f1d1672002464d828b00b62ff2030c0211e3a2ce40048c9b05162ff4102805b983e061c64c40219906021c5fe8bf30012326c5df802104fe019a010c08717fa002464d80610a0a00845df8c83005a2fcc0628d290212261c00180ed01e6324c62c828318ee07040a98c95170a109c8ab80311bc617147f48ead110a464402d40c58df21de40f1818d00b5021e0308f9f004101865df8c83005a2fcc0048c9b192e36c439f86e7039a2fcc6418bbf17fa0184033c73918b10186033800904fe326a010cc8300422efc0308c5901e6122c27d8c9880c300241428c9a80432efc59c8bf31906)))) (q (q (q (ReplayFast.packedGroup 6 0x234632828d05022192046c36f006e0be2033c04d013e15ec033808d0122047401882df11810236011806680e710bc0b34067832a013602690d480cb032c0488ce70a21013635f8065009a032c68280490b3e084c0db9063025101961a8808d00ca02440564065811a0f341a88059022a02c4033883b00ca22444a7850500e502c60468351015b3b9c7468046815706b414b408d8156024404640ab879a0ef41a886bf00b2162c773859f1d1a2f5c6338c6518de31b405581e30c321e3439e8e29024a2dea055c05900be0e7c00d885b109e21145e687c681531f6c46c88bb10e20f4c2ba871a811b01641e6811500e61b34707407380b211f41e6811500e602340728f9f00ca08bc5f1408d80b20f3408a807300aa0d44022835b152e2392039c0230c51012e00580e0808b22ec025814f008a2c8c089800b015a01cc02382b3018e41e405582bb01520524046886d163e1f42046d07903420c441a2872d0f3209b41478293063e014c10d805f01a61f8c3e587bf0fcd012e0228b230226002c05680b100e6011c159804b011a031c83c80b510461f04405826d02360a3c0e4831f0e1a15ac41340b5811a0154008903b11520c14073408d8bee2042022cb230226002c0568073008e0b8406680d10096011446488c710220c3400888ca808b01cc023800b1646044c05682e1019a0344025821f0566031c073808d04ae015402f88230f820694022408d818e011c159808d0fc2242c05a81a500be0112073c00b035238dc397812b1f921b7402f81ab19ea1f02025c86f10fe200415d80551072012c43d40d18016011c59182b301a221f443787cb018e41e4069819100be2ca443d40d18016011c06888c70fc6031c83c8b1e81a3002c45d8573043e0acc06381a11f8606cc45887270a5e06ec6b7821303920932058c0730d162c8c25583830226002c05682b31cba02c41418cdc8163011c039862f0d162c8c25580b10016044c05683830c26057a058c8c9122221fc0ba88aa815b2c8c15980b1015a0334255826d02361a2c2048da505f902c61598b23008e0a041578d3505561a4c7248409120a2ca48da809a815b0acc591804701a231f40568299056637bc60d8285190202c4279861103de2cd2068c0e502de142434e40b185323e7c2048fc70161033684e8011060902c600d801518fa31d460d8c7317722f3c28c40ad881204aa055c7e510fe2c7c41240a990b61f1c42286c3201620e435480c71cb501ce0398270811b2bdc42b40739646073c005804700e60acc59181cf022e044c74481b70d260234007855d105902360e7811701f6095a025c04b1646073c2628047001601ce754809a809713142ce804716460acc43e886f10fe002c06387cb009634ac396808d0c2a115c3cc8d2f080a039c43a83e107d6200423188788097002c3e581130606012c6e7845320be017c066404b90de0c44400404796460acc138804700e6012c0fd808d90ee21fa025c073009609c4591822310f501ce055804b0b3a2c8c089804704e2016415980a9015a31240d2880501a2017c0398cf50db61cb41a28303016206ac237808c81a302ac025859d015a02a415980471646044c62488051b9e02c6412881d08aa2082056c1b904e102ae025804700b20fd2025cb23022609c404880590566015435f90c9019602ac05887d30fca1f043ee86a903420c440568575068a1c9c6b7804b04a21f440e4811a815702ac3e540cb81223852055c86f10fe2004439829f018e1aa418880ab1cb102c602a81b1015202440bf83bd1dce029466d856f0392094438886dd01d20342023c27116460acc55781d70c0a02440588047117502c68648d6c808f031c1598b2304e2002402380911d5a02c41d58ba30145011e55781d7023e181469a80551b9e01cc229800902b6040402340c791ca0704063800b03723392063c8e5164644fc00587db00aa205c06383bd08f643c2063c05514160694354805500160acc1a2872f0dd61b740638db30195070615d884c819703a406541bb8f8e0aec3f241b9877a05fa0c7c18f186220920d8c19f034a2042086c6290cd60432050c405014106be27b84b281b70b6c06d405b8a02016a0d3d04d034e020463741ad852640346ba8276834f32a40fb8b3c8133026403a419d90e2236445d88dd11ce237c056843c830f07e40e58be682ef141c0e8416b8d72025c6ac41678802236a0a9c62901ed049e8678289007d048e45a8ba682231664048811d02ee019c09540e980be2ca2067c1a7019d039e33986790b29027e1138186813b2e9c0fa8bc480db141c036408d835604448d18073222d022604680890b41023678085a11dce339c2708227224a285c00d82d70242048c02c8e970452027436181dc8113016411380a50d7e38540db80551a0a37843a6812720c605ac00d80a10d862da4587847313be2d7a042ca0b0112021404687bb1021000e3738419000501c60cb800b024a027c10780710aa902e68348be2813f065c05c851b0d0a3e7c0058ffd013e0f641038ea90afe2f8c82b893700a6403205cc1971f3e002c02a81b7014206740d688d317c6272c0a980e901ce02e404f807316a20eec25f87308173059c38080b901f5039e1ec80e6835b2c6475480e781ce00220ced19121a216d20cbc00b19ca11a400441958d720f5a0c9c3031c65) (ReplayFast.packedGroup 6 0x21c40b800d013e0484159800b006a43e4839807311b60304220809900b610da011ced91176003404f857b0566017c01483bb014e0b6c01191990089008e49f834f0065003601180370d7e021c005800d1c2a01d44264023806e021c0058035002a060c03f802301ca049c058400b80a616841de803700ee013c0258b071db2017c03283cd009a002a032c5a1077a006c76c803707ae1acc0324053806e01dc0278ed900fe008c0458053024e147424d806e81173c7401b8015030601fc01180e5016101fe01b807f0062060c15c40878042009a03fc12b004212f2037c05f1666009c038406785ae216a02ec0110255016e2058b0880af15ec0b540398146008602a8ed900ae11ec010830300720ef402e403980420c7416b82c500aa027c02b816903363d24071402183560b5c02b80d90126015404f82c5010211ec76c82b3029e037402d83bd108e00fc1548cdd004200e400d88ad034e03e4041830b1ab633cc292840d0486026c466405b807e168202bc05700aa0ca4008805b010212ba02dc17106060acc76c81ab02da04fc16d859d204e230c1a087270e42239c02d8e57115215f4098405ba04e16b202cc213002a0862008c059002216842c5805b097a05740b48163029e0a240488287061209ec4148143013a1a1c456896b01ad004614484bd00b600440a7869504f630f202cc4bd00b6049c0b48c85086e236a01cc01b007201640ef806700fe0a840a3405b807212f40ae816902c63414777808700de065c04f857b00b646b2037c4bd02c6057401c816922e23bbc2188d2509c2022c713806f0d0a2c7402c408782ba058c07e8087014701540cb408b81d6022c22084430896062204dc46717fd002e00580a8810b002c0424029801600a2049c00b017501be00582a480cf002c2374059801628a2022c00b0fb500ce00587ea805b03b403880ee802b3e7c0408033081200548ae8152802b0204019806708120054037802d02f23b8c022402d80de2f44005802700aa050423684050136156c1ef837e802b00545dc8c1b18fa318c6398419005a0312022c0810066002c5058139213a366c142832f008a415402c406781021024140828d04ba3e7c3358067176e31946298fd718e1019e451818d012600b40338bc88127006c0498bc5184632ac49e8c5c812703140e18c26812300dc471407b812204cc03d813c812315641c58389026e0e8409e408d81220c9404f407599ce042a02dc53522e2349404f843109c2420458e404d9db222ec162805b001201341e688e0809b044c04f81b7009a04b202dc2c50226023404987bb00b6131400480750146181483940a380ea11ec35984c519b639740b0834b0c7625cc09a8ead08ae3e6447a85e901da10da049c05b067a00dc00482b304e201d6088917880b7016c0898075056602360138dce80eb1314046907300b6044c7d688e70f7611fc23d80371d5a0b7c81388de80b7024c47381d5098a0cf401b827100b61eec22a807507b63a7440e4093867a239c04983db1c663a3c1874093811a0acc004811d11ce075401b84c5015a028c2fd8092815b0acc813802708f6064c8d140a3867a019415a880681271ae431586270a8a14fc2cc863f06ad0236004811d11ce131419e87bb08f6023481380a2811b16b43dd4047a1aa430404f4037812200dc8648ee7011a1afc3058ce7014a418402a8047224a024c19e80a1833a205a046c03701220294830808d22690166040810d16f5011e0438091006e3414052901b227200dc048909b014900de04880870b420ef47738ce7011a024c19e804711c21eec23d80370d66062c6a3840b0b2614341a640378126023419e8047012216841de8059010a02340498091010e16841de88e1067a011c3dd847b006e04ea043c2d7004e021a049c2dd1175023635c809105b218ac0488ee680cf2eb45e287871769019642b88450a721c0c719405b9192063c486402780ca0284013806701ee019c02d808c804f019c056828d016a2f8c056802700b2024c23e828d018e02d4032808d0f0208ac18c831d038e155c1bc4093815a0a3403280a10425009e01381bf016a1fba02dc2dd008d009e0df80b501423f2c0df80650142032c122812f046e00ac063808d0b1613dc0138cad0c22024c02d8517186e0fec60a4027837e009a065c1bf018e02d403280a1011a06640658b71030e009c0df8b7507f6184402d8b6e8197028405a81bf13820234032819901963ef437b86cb0b16145c8ad40cb814202d40df8fca804f02b414180b500ca02840468027005603341ff84191dfe303c0818fbd0df21c74069824501a230d40658cd481a72db45d08b910197185450e40278b16046401389c116a62d5c5ac85170536185415e85370e3a1e2a013c58b048a009c5d880cb17c1033601580cd048a04bc0688f0f01e630e47858109053613646c540d18b1630ac0658cc4819b00ac2c5819913823c2c0798b6b1732032e28b8615035d031e03280a1101102b60da80a1015a023205ac03700ca028405a821301fe337205ac05913dd0196050808d009e01941cb82dd07a2011a032c409016a2f8c13786b90812028467380650c3902d60468ed9008d028604680a100461e5c02340b197c61fd43f78ced0462108c06f40a181220602046c059011a013403380a120e50236707825d176e)) (q (ReplayFast.packedGroup 5 0x3459e8bc7003a05cc654401d8012003c0938afb0a0e003459e804906f633fc61280b3151d003e095800d8012003c00a800d00e202ba006c009001e00346448bc700e210640f18015180a006c1d18739171a317c120827b18fd003e00a8c05001a32245e384190016283c654400d802a301478e8ca9178e003c63791090dee1b2c37c871d0df6368c0068317005618544c38abd057a327c64782991dca055c0b28058801f003478e8ca901b6003c656860f00cd003e0068f1d002a301418b8eff1dca0ffc0838c9e801b3c740de400b80e200260058023006e0204159807f001216841de800d0d721b0435986bf13963f2c1448ced0c1e216c82688bb127e251c32687ba801b00247738ce7069615ec01180890039002600e804905d20024283800d001e01b405f86bf0051003e00e850706ca003c03f804905d2008c040802f0172121200ec02300fe0074017802102fa00fc01381550701009e010817d003a008c093803311b63b642a2802f0b461ae4346857b0b3237c4046912d219617f472684950141007600e80218b420ef40068037109a013400d85970a4a009a00ec023024e05f401f83031db20084006807f102e0e6c01182b311760cfc394870b065a350400e858b17c61fd4676821d06b20114472835b0e6a03c43068b830e820614235807902f601ea019c07f02b21fd2013c0a5013d003600680810045003600685a100fe2f8c01181270016003468b891b1b7e147c02b817715de191c68b8057011e01fc01e856319ee0fb41bb83f300320e3c1398144801b0034011c00b02550036006807f01c500366df800d00461b0418d835a8047008c0068d17001636fc5778feb234a2fe4095800b0c8e00dc01380970b3614848a88d55016e181c812835a804f0f341de8ba300420212011c00b0179003600580bd1a2e0f341de8ed9117600343dd88e0801b2bbc047847b07de345c6df814b079a469403f8b7b0042032401790731a163c2404c400b804e021c0058035006e060c025800d013e008c01983b10ae2011c02783991f2a11c4039404f89ce138c1c68567051209fc13a814c808f228c46d89f9106e10cc8a48441081500ce01b8183010e002c01a802305b600cc0728127229244e2019c033077a003416d8be51d0a41ca019c087001600d400682db1db222ec40b82b311c21eec87c847b20e601cc46d84370bda0262011c2db0046003404f857b00660ef41db9011009e014c4728ed911760acc6ae87290f26021c40b800d001600d422b88db008e20dc4738a0b0b8e18c40288e6f11bd014e00688e0809f003403040339db222ec00682b311c21eec23d8ed91176) (ReplayFast.packedGroup 4 0x540004009801201f200ec0091c9d00560048694801f00243624007810200540954005971600042788005171e2f7c20d800704ba2d7c015800f077e2de2007c005000e09745af8001048609ec5be4007971e2f7c5bf8fd716f202040f44005800e10645bf80ef171610645bf800109e2101c5c3841517120da45c1841b171e2c3c4cd808104fe2d7c06a8b7901e62be408286f50df61d0436a85c100d200140208043033e0e2c09b87af0279001e5c58b0f000e2d7c06a817309be3c3c5c78b7b04fe2de2003c00f170e2c3c5c5801d000e00ec0354007961e266c5bf800701022dea003c01f1b621cdc365873b0eca1cfc36b84f50c2a07dc1fb845f0b8201a434786ab0346010402183c5000e0544067401d9716007c5c78bdf01022dec07781f703a62dfa007c00f003a0204077401d81ea2e2c5808b7e801f03d45c58b5f01aa3c42006c009032d0006007801d1952000409380c3195a32240068b3d178e00845c68d330e7e1b9c031809522410086007801d19520204602800d167a2f1c0008c89024e32b436781e7184a350436c896b029e317c76689be803b2f1c0008c89003a30140068b3d08321ec200ec081001d00060078081001a301400e904d19522f1c59e801f1aa21bec6d186d5004232b42e08001082a1d346524021980a))) (q (q (ReplayFast.packedGroup 3 0x21740058ced082e000427c802700460d7439f873b0f0a3bf4010884306561fbc0a78002800b00142838f1d000e003c169801c801f001c5f180270046003c0028f1d0a0e006c19582ef017d006e01c812a800b03bc00080071da2002c676802304f61fbc47480211e7603cc00287a5004a1b92007c00b000e33b45f18001004e008c341800f00aa0cac25682ed00523c7476880ef0c1e0b5c2b8885b0ffe006a014c0070002210c01082e1001633b43f788e9161639ea013c00d0016001c3dc88e911b5008e00389ca8017001c4e582890256002c0038e0f00023b4400a86151b362392010c5e717e1007e61d8bf0802b) (ReplayFast.packedGroup 2 0x12005c00702450026001805d000b001c4e584bd00aa0032001c00700162f8c001826f05b618a4322812b17a202ac8c8825e8007009c0008009000e000c0058ced0002184c1698e1a8007001c00287f510ba002c67684170002009c01180030c26386c01c832b04f60b843f78e7b0041000e00380050fea)) (q (ReplayFast.packedGroup 1 0x4c006800f0032020c00580071d4e043c156841909f60d7439f86e71e860054325801102be0a0c00f40118c26425a007c0171372221a006c0030022) (ReplayFast.packedGroup 0 0x24006802d000600040048031000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24231 : (runProg 6 (evenMask 217) (s24231,get4 s24231 0) p24231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h74 h76 h86 h88 h90 h100 h102 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have good : Claims4 f s24231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5092 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1000,Z6203,Z1000,Z1000⟩,⟨(R u44 Z2137 44),(R (R Z7211 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5479 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1319 90),Z6456,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2352,(R (R Z7521 u24 24) u88 88),Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5775 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z6700,Z1499,Z1499⟩,(R u49 Z2550 49),Z3506⟩,⟨⟨(R u79 Z742 79),Z6015,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u97 97),(R (R Z6950 u24 24) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2847 127),Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5153 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u17 17),Z6256,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2155,(R (R Z7316 u24 24) u88 88),Z2155,Z2155⟩,Z3115⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5661,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1375,Z6539,Z1375,Z1375⟩,⟨Z2386,(R (R Z7556 u24 24) u88 88),Z2386,Z2386⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z599 76),(R (R Z5797 u38 38) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1536,Z6754,Z1536,Z1536⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨(R u15 Z761 15),Z6052,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1981,Z6998,Z1981,Z1981⟩,(R (R Z2908 u88 88) u118 118),Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5248 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1093 22),(R (R Z6366 u24 24) u88 88),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2229,(R (R Z7401 u24 24) u88 88),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨Z349,(R (R Z5711 u36 36) u100 100),Z349,Z349⟩,⟨(R u90 Z1421 90),Z6580,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7627,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5813 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z6807,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2680,Z3642⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6108 u74 74),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2039,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2039,Z2039⟩,(R u113 Z2955 113),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5279 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1181,(R (R (R Z6396 u24 24) u88 88) u118 118),Z1181,Z1181⟩,⟨Z2300,(R (R Z7500 u24 24) u88 88),Z2300,Z2300⟩,Z3216⟩,⟨⟨Z397,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z397,Z397⟩,⟨Z1447,Z6632,Z1447,Z1447⟩,(R u113 Z2525 113),Z3413⟩,⟨⟨Z707,Z5930,Z707,Z707⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6907,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R u113 Z2739 113),Z3725⟩,⟨⟨(R Z969 u81 81),(R Z6155 u74 74),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R (R Z7170 u74 74) u118 118),Z2083,Z2083⟩,(R u90 Z3004 90),(R (R Z4864 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5125,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1010,Z6211,Z1010,Z1010⟩,⟨Z2143,Z7228,Z2143,Z2143⟩,Z3071⟩,⟨⟨(R u65 Z233 65),(R (R Z5598 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1327 90),Z6468,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2361,(R (R (R Z7529 u24 24) u88 88) u118 118),Z2361,Z2361⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5781 u36 36) u100 100),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1504,(R Z6712 u118 118),Z1504,Z1504⟩,(R u113 Z2571 113),Z3517⟩,⟨⟨(R u79 Z746 79),(R Z6023 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6955 u24 24) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2855,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5158 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1069,Z6300,Z1069,Z1069⟩,⟨Z2170,Z7321,Z2170,Z2170⟩,(R Z3121 u108 108)⟩,⟨⟨(R u15 Z308 15),(R (R Z5668 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1387,Z6555,Z1387,Z1387⟩,⟨(R Z2395 u102 102),(R (R (R Z7564 u24 24) u88 88) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z5801 u38 38) u102 102),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u90 Z1545 90),(R (R Z6779 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2635 113),Z3615⟩,⟨⟨(R u15 Z768 15),Z6068,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,(R Z7050 u74 74),Z2007,Z2007⟩,Z2912,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5261,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z6371 u24 24) u88 88),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z7408 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3175⟩,⟨⟨Z366,(R (R Z5715 u36 36) u100 100),Z366,Z366⟩,⟨Z1427,(R Z6595 u118 118),Z1427,Z1427⟩,⟨Z2478,Z7649,Z2478,Z2478⟩,Z3318⟩,⟨⟨(R u79 Z659 79),Z5818,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1645,Z6838,Z1645,Z1645⟩,Z2688,Z3651⟩,⟨⟨Z917,(R Z6119 u74 74),Z917,Z917⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7094 u24 24) u74 74) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2966,Z4782⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5284 u38 38) u102 102),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6408,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2327,(R (R Z7504 u24 24) u88 88),Z2327,Z2327⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z404 u88 88),(R (R Z5761 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1471,Z6652,Z1471,Z1471⟩,(R u113 Z2531 113),Z3452⟩,⟨⟨Z717,Z5963,Z717,Z717⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6918 u24 24) u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R Z2750 u118 118),Z3735⟩,⟨⟨Z974,(R Z6168 u74 74),Z974,Z974⟩,⟨(R Z2108 u33 33),(R (R Z7174 u24 24) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3008,(R (R Z4869 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5138 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1017 u88 88),Z6223,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2147 44),(R Z7290 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3086⟩,⟨⟨Z244,(R (R Z5611 u36 36) u100 100),Z244,Z244⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z6488 u118 118),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R Z2370 u38 38),(R (R (R Z7544 u24 24) u88 88) u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5786 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1514 22),Z6718,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R Z2593 u118 118),Z3542⟩,⟨⟨(R u79 Z750 79),(R Z6032 u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,Z6961,Z1913,Z1913⟩,(R Z2882 u24 24),Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5163 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6348,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7341 u118 118),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5679 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z6563 u118 118),Z1392,Z1392⟩,⟨(R Z2400 u102 102),Z7579,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z618,(R (R Z5805 u38 38) u102 102),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6793 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2662,Z3619⟩,⟨⟨(R u79 Z788 79),Z6080,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R (R Z7066 u74 74) u118 118),Z2016,Z2016⟩,(R u49 Z2921 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5270 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R Z6378 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2243 44),Z7420,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3196⟩,⟨⟨(R Z378 u24 24),(R (R Z5723 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1431 90),Z6604,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2502 u108 108),(R Z7757 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3351⟩,⟨⟨Z678,Z5822,Z678,Z678⟩,⟨(R Z1657 u88 88),(R Z6884 u74 74),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2696 u100 100),Z3666⟩,⟨⟨Z949,(R Z6132 u74 74),Z949,Z949⟩,⟨Z2066,(R Z7127 u74 74),Z2066,Z2066⟩,(R Z2988 u26 26),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1265 90),Z6420,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R (R Z7511 u24 24) u88 88),Z2339,Z2339⟩,(R Z3229 u118 118)⟩,⟨⟨(R u1 Z411 1),(R (R Z5767 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1490,Z6663,Z1490,Z1490⟩,(R u49 Z2542 49),Z3464⟩,⟨⟨(R Z722 u74 74),Z5991,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6929,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u63 Z2814 63),Z3746⟩,⟨⟨Z984,(R (R Z6178 u24 24) u88 88),Z984,Z984⟩,⟨Z2116,(R (R Z7202 u24 24) u88 88),Z2116,Z2116⟩,Z3012,Z4885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5149 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1021 u88 88),Z6230,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z7308 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3099⟩,⟨⟨Z284,(R (R Z5615 u36 36) u100 100),Z284,Z284⟩,⟨Z1341,Z6519,Z1341,Z1341⟩,⟨Z2378,(R (R (R Z7550 u24 24) u88 88) u118 118),Z2378,Z2378⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5791 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1527 90),(R Z6731 u74 74),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u49 Z2610 49),Z3581⟩,⟨⟨(R u79 Z754 79),Z6043,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6968,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2891,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5212 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),(R (R Z6358 u24 24) u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2189,(R Z7395 u118 118),Z2189,Z2189⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z341 79),Z5707,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1403,Z6571,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7593,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5809 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6799 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2670 u36 36),Z3635⟩,⟨⟨(R u79 Z792 79),Z6100,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2028,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2028,Z2028⟩,(R u113 Z2946 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5274 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R (R Z6391 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z7494 u24 24) u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3209⟩,⟨⟨Z386,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z386,Z386⟩,⟨(R u90 Z1435 90),(R Z6622 u118 118),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2511 49),Z7850,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨Z691,Z5850,Z691,Z691⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6898 u74 74),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u49 Z2706 49),Z3699⟩,⟨⟨(R Z964 u81 81),(R Z6144 u74 74),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7135 u74 74) u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u90 Z2995 90),Z4857⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5468 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1287 u81 81),Z6435,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2347,(R (R Z7516 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5771 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z6670,Z1494,Z1494⟩,(R u49 Z2546 49),Z3493⟩,⟨⟨(R u15 Z730 15),Z5999,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6946 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2837 127),Z3761⟩,⟨⟨(R Z992 u24 24),Z6198,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2133 u97 97),(R (R Z7206 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3050 127),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5093 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z6204,Z1004,Z1004⟩,⟨(R u44 Z2138 44),(R (R Z7212 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z226 65),Z5492,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),Z6459,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2355,(R (R Z7524 u24 24) u88 88),Z2355,Z2355⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z455 u74 74),(R (R Z5776 u36 36) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1500,(R Z6702 u118 118),Z1500,Z1500⟩,(R u49 Z2551 49),Z3508⟩,⟨⟨(R u79 Z743 79),Z6018,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z6951 u24 24) u88 88),Z1871,Z1871⟩,(R u127 Z2849 127),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5154 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z6260,Z1063,Z1063⟩,⟨Z2156,(R (R Z7317 u24 24) u88 88),Z2156,Z2156⟩,(R Z3118 u108 108)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1376,Z6543,Z1376,Z1376⟩,⟨Z2387,(R (R Z7561 u24 24) u88 88),Z2387,Z2387⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z608 76),(R (R Z5798 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 Z1538 90),Z6755,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R u15 Z762 15),Z6056,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1983,(R Z7034 u118 118),Z1983,Z1983⟩,(R (R Z2909 u88 88) u118 118),Z3847⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5257,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1094 22),(R (R Z6367 u24 24) u88 88),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2230,(R (R Z7402 u24 24) u88 88),Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨Z353,(R (R Z5712 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 Z1422 90),Z6587,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7628 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5814 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z6816 u118 118),Z1629,Z1629⟩,Z2682,Z3644⟩,⟨⟨(R u90 Z904 90),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2040,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2040,Z2040⟩,(R u113 Z2956 113),Z4771⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5281 u38 38) u102 102),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,(R (R Z6398 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2318,(R (R Z7501 u24 24) u88 88),Z2318,Z2318⟩,Z3219⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,Z6639,Z1452,Z1452⟩,(R u113 Z2526 113),Z3417⟩,⟨⟨Z711,Z5955,Z711,Z711⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6914,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R u113 Z2743 113),Z3726⟩,⟨⟨Z970,(R Z6159 u74 74),Z970,Z970⟩,⟨(R Z2104 u33 33),(R Z7171 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3005,(R (R Z4865 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5128 u36 36) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1011,Z6212,Z1011,Z1011⟩,⟨Z2144,(R Z7236 u118 118),Z2144,Z2144⟩,Z3080⟩,⟨⟨(R u65 Z237 65),Z5601,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1329 90),Z6472,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2364,(R (R Z7530 u24 24) u88 88),Z2364,Z2364⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z5783 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u22 Z1508 22),(R Z6713 u74 74),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2575 113),Z3528⟩,⟨⟨(R u79 Z747 79),Z6026,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6956 u24 24) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2859,Z3797⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5159 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6304,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2179,(R Z7330 u118 118),Z2179,Z2179⟩,(R Z3122 u108 108)⟩,⟨⟨(R u15 Z309 15),(R (R Z5670 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,Z6558,Z1388,Z1388⟩,⟨(R Z2396 u102 102),(R (R Z7565 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z5802 u38 38) u102 102),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R Z1550 u86 86),Z6781,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u113 Z2636 113),Z3616⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6071,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2009,(R Z7052 u74 74),Z2009,Z2009⟩,(R u49 Z2914 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5267,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R (R Z6372 u24 24) u88 88),Z1141,Z1141⟩,⟨(R Z2238 u108 108),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3177⟩,⟨⟨(R Z374 u24 24),(R (R Z5716 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1428 76),Z6598,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2494,(R Z7685 u118 118),Z2494,Z2494⟩,Z3320⟩,⟨⟨(R u79 Z660 79),Z5819,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z6846 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2691,Z3661⟩,⟨⟨Z922,(R Z6120 u74 74),Z922,Z922⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7108 u74 74),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z2976,(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5296,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6412,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2328,(R (R Z7505 u24 24) u88 88),Z2328,Z2328⟩,Z3226⟩,⟨⟨(R Z405 u88 88),(R (R Z5762 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1478,Z6659,Z1478,Z1478⟩,(R u113 Z2534 113),Z3456⟩,⟨⟨(R Z718 u74 74),Z5970,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6919,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u22 Z2768 22),Z3739⟩,⟨⟨Z978,Z6174,Z978,Z978⟩,⟨Z2110,Z7178,Z2110,Z2110⟩,(R u90 Z3009 90),(R (R Z4872 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5145,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1018 u88 88),(R Z6226 u118 118),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u44 Z2148 44),(R (R Z7293 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u44 Z3087 44)⟩,⟨⟨Z247,(R (R Z5612 u36 36) u100 100),Z247,Z247⟩,⟨(R u90 (R Z1338 u74 74) 90),Z6495,(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨Z2371,(R (R Z7546 u24 24) u88 88),Z2371,Z2371⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5788 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u22 Z1515 22),Z6721,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2594,Z3553⟩,⟨⟨(R u79 Z751 79),Z6035,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6962,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z2883 u24 24),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5164 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u81 81),(R (R Z6350 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7359,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z334 79),Z5691,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,(R Z6564 u118 118),Z1394,Z1394⟩,⟨Z2401,Z7584,Z2401,Z2401⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5806 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6794 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2665,Z3620⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6087,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2024,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2024,Z2024⟩,(R u49 Z2932 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5271 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z6380 u24 24) u88 88),Z1167,Z1167⟩,⟨(R u44 Z2245 44),(R (R Z7489 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3198⟩,⟨⟨(R Z379 u24 24),Z5736,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6608,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2503 u108 108),Z7763,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3352⟩,⟨⟨Z688,Z5845,Z688,Z688⟩,⟨Z1712,(R Z6885 u74 74),Z1712,Z1712⟩,(R Z2697 u100 100),Z3690⟩,⟨⟨Z950,(R Z6135 u74 74),Z950,Z950⟩,⟨Z2076,(R Z7131 u74 74),Z2076,Z2076⟩,(R Z2989 u26 26),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5465 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u90 Z1267 90),Z6423,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,(R (R Z7512 u24 24) u88 88),Z2342,Z2342⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5768 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R Z6666 u118 118),Z1491,Z1491⟩,(R u49 Z2543 49),Z3465⟩,⟨⟨(R Z723 u74 74),Z5994,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1791 u33 33),(R Z6930 u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u63 Z2815 63),Z3747⟩,⟨⟨Z985,Z6184,Z985,Z985⟩,⟨Z2122,(R (R Z7203 u24 24) u88 88),Z2122,Z2122⟩,Z3018,Z4886⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5150 u36 36) u100 100),Z35,Z35⟩,⟨(R Z1022 u88 88),Z6232,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z7309 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3106⟩,⟨⟨(R Z294 u86 86),Z5636,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1343,Z6522,Z1343,Z1343⟩,⟨Z2380,(R (R Z7551 u24 24) u88 88),Z2380,Z2380⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5793 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1529,(R (R (R Z6734 u24 24) u74 74) u88 88),Z1529,Z1529⟩,(R u113 Z2621 113),Z3582⟩,⟨⟨(R u79 Z755 79),(R (R Z6045 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1923 u97 97),(R Z6969 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2902,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5238 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1084 22),(R (R Z6362 u24 24) u88 88),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u44 Z2191 44),(R (R Z7398 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z6576,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7594,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5810 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6803 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2671 u36 36),Z3637⟩,⟨⟨(R u79 Z793 79),(R Z6102 u74 74),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2029,Z2029⟩,(R u113 Z2947 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5275 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R (R Z6392 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R Z7495 u24 24) u88 88),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,Z3210⟩,⟨⟨Z390,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),Z390,Z390⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6624 u118 118),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u49 Z2515 49),Z3395⟩,⟨⟨Z695,Z5852,Z695,Z695⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6900 u74 74),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u49 Z2707 49),Z3701⟩,⟨⟨(R Z965 u81 81),(R Z6146 u74 74),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2080 u102 102),(R Z7159 u74 74),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2997,(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5469 u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1315 90),Z6438,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,(R (R Z7518 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5772 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z6672,Z1495,Z1495⟩,(R u49 Z2547 49),Z3495⟩,⟨⟨(R u15 Z731 15),Z6006,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6947 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z2840 127),Z3762⟩,⟨⟨(R Z995 u24 24),Z6199,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2134 u97 97),(R (R Z7207 u24 24) u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u127 Z3051 127),(R (R Z5063 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5116,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z6207,Z1005,Z1005⟩,⟨(R u44 Z2139 44),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5589 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),Z6460,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2358,(R (R Z7527 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5777 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u22 Z1502 22),(R Z6703 u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2569 113),Z3510⟩,⟨⟨(R u79 Z744 79),Z6019,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6952 u24 24) u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u127 Z2850 127),Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5155 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,Z6279,Z1064,Z1064⟩,⟨Z2167,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2167,Z2167⟩,Z3119⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5665 u36 36) u100 100),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1381,Z6547,Z1381,Z1381⟩,⟨Z2390,(R (R (R Z7562 u24 24) u88 88) u118 118),Z2390,Z2390⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z5799 u38 38) u102 102),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u90 Z1539 90),Z6756,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2633 113),Z3613⟩,⟨⟨(R u15 Z766 15),Z6063,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R Z7037 u74 74),Z2004,Z2004⟩,(R Z2910 u88 88),Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5258 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1095 22),(R (R Z6368 u24 24) u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2235,(R (R Z7403 u24 24) u88 88),Z2235,Z2235⟩,(R u127 Z3165 127)⟩,⟨⟨Z354,(R (R Z5713 u36 36) u100 100),Z354,Z354⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6591,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2454,(R Z7630 u118 118),Z2454,Z2454⟩,Z3316⟩,⟨⟨(R u79 Z657 79),(R (R Z5815 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z6829,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2684,Z3645⟩,⟨⟨(R u90 Z905 90),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2050,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2050,Z2050⟩,(R u113 Z2958 113),Z4773⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5282 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1251,(R (R Z6399 u24 24) u88 88),Z1251,Z1251⟩,⟨Z2321,(R (R Z7502 u24 24) u88 88),Z2321,Z2321⟩,Z3222⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1468,(R Z6647 u118 118),Z1468,Z1468⟩,(R u113 Z2527 113),Z3418⟩,⟨⟨Z712,(R Z5959 u74 74),Z712,Z712⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6915 u118 118),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,(R u113 Z2744 113),Z3729⟩,⟨⟨Z972,(R (R Z6162 u74 74) u118 118),Z972,Z972⟩,⟨(R Z2105 u33 33),(R (R Z7172 u74 74) u118 118),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u90 Z3006 90),(R (R Z4866 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5135,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1012,Z6219,Z1012,Z1012⟩,⟨Z2145,Z7254,Z2145,Z2145⟩,(R u44 Z3083 44)⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1332 90),Z6479,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2367,(R (R Z7532 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5784 u36 36) u100 100),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u22 Z1509 22),Z6714,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2576 113),Z3536⟩,⟨⟨(R u79 Z748 79),Z6028,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R (R (R Z6957 u24 24) u88 88) u118 118),Z1911,Z1911⟩,Z2871,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5160 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6323,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2183 u108 108),Z7333,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u15 Z320 15),(R (R Z5671 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6559,Z1389,Z1389⟩,⟨Z2397,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2397,Z2397⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5803 u38 38) u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6783,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2645,Z3617⟩,⟨⟨(R u79 Z786 79),Z6078,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2010,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2010,Z2010⟩,(R u49 Z2917 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R (R Z6373 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z7410 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3194⟩,⟨⟨Z375,(R (R Z5717 u38 38) u102 102),Z375,Z375⟩,⟨Z1429,Z6600,Z1429,Z1429⟩,⟨Z2495,Z7696,Z2495,Z2495⟩,Z3324⟩,⟨⟨Z669,Z5820,Z669,Z669⟩,⟨Z1655,Z6847,Z1655,Z1655⟩,(R Z2694 u100 100),Z3663⟩,⟨⟨(R Z941 u17 17),(R Z6124 u74 74),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2064,(R Z7112 u74 74),Z2064,Z2064⟩,Z2977,Z4827⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5444 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1262 90),Z6414,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2329,(R (R Z7509 u24 24) u88 88),Z2329,Z2329⟩,(R Z3227 u118 118)⟩,⟨⟨Z406,(R (R Z5764 u36 36) u100 100),Z406,Z406⟩,⟨Z1481,Z6660,Z1481,Z1481⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3460⟩,⟨⟨(R Z719 u74 74),(R (R Z5974 u24 24) u88 88),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6922,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2774 u38 38),Z3742⟩,⟨⟨Z979,Z6175,Z979,Z979⟩,⟨Z2112,(R Z7186 u118 118),Z2112,Z2112⟩,(R u90 Z3010 90),(R (R Z4874 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5146,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1019 u88 88),(R Z6227 u118 118),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 Z2149 44),(R Z7305 u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u44 Z3091 44)⟩,⟨⟨(R u22 Z261 22),(R (R Z5613 u36 36) u100 100),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 (R Z1339 u74 74) 90),Z6507,(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨Z2375,(R (R Z7548 u24 24) u88 88),Z2375,Z2375⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5789 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,(R Z6729 u118 118),Z1516,Z1516⟩,(R u49 Z2597 49),Z3560⟩,⟨⟨(R u79 Z752 79),Z6036,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6965,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2884 u24 24),Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5191,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1081 22),(R (R Z6352 u24 24) u88 88),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2187 u74 74),(R Z7360 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z335 79),Z5700,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,Z6566,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7585,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5807 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6795 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2668 u36 36),Z3632⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6091,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2025,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2025,Z2025⟩,(R u113 Z2940 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5272 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R Z6388 u24 24) u88 88),Z1168,Z1168⟩,⟨(R u44 Z2248 44),(R (R Z7490 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3199⟩,⟨⟨Z380,Z5751,Z380,Z380⟩,⟨(R u90 Z1433 90),Z6615,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2505 u108 108),(R Z7766 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3357⟩,⟨⟨Z689,Z5847,Z689,Z689⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z6887 u24 24) u74 74) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R Z2698 u100 100),Z3691⟩,⟨⟨Z951,(R Z6139 u74 74),Z951,Z951⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7133 u74 74),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z2990 u26 26),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5466 u36 36) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u90 Z1268 90),Z6424,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,(R (R Z7513 u24 24) u88 88),Z2344,Z2344⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5769 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z6667 u118 118),Z1492,Z1492⟩,(R u49 Z2544 49),Z3488⟩,⟨⟨(R u15 Z726 15),Z5995,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,Z6931,Z1808,Z1808⟩,(R u63 Z2826 63),Z3756⟩,⟨⟨Z986,Z6194,Z986,Z986⟩,⟨(R Z2130 u97 97),(R (R Z7204 u24 24) u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3045 127),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5151 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z6238 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2153,(R (R Z7310 u24 24) u88 88),Z2153,Z2153⟩,Z3108⟩,⟨⟨(R Z295 u102 102),(R (R Z5653 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1367,Z6535,Z1367,Z1367⟩,⟨Z2381,(R (R Z7554 u24 24) u88 88),Z2381,Z2381⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5794 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1532 90),(R (R Z6750 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2622 113),Z3585⟩,⟨⟨(R u79 Z757 79),(R (R Z6046 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6979,Z1977,Z1977⟩,(R Z2906 u118 118),Z3832⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5240,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u22 Z1085 22),(R (R Z6363 u24 24) u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 Z2193 44),(R (R Z7399 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5709 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6578,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7595 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5811 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R (R (R Z6804 u24 24) u88 88) u118 118),Z1606,Z1606⟩,(R Z2673 u36 36),Z3639⟩,⟨⟨(R u79 Z794 79),(R Z6103 u74 74),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2030,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2030,Z2030⟩,(R u113 Z2952 113),Z3882⟩⟩,⟨⟨⟨Z139,(R (R Z5276 u36 36) u100 100),Z139,Z139⟩,⟨(R Z1179 u88 88),(R (R (R Z6394 u24 24) u88 88) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z7498 u24 24) u88 88),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,Z3213⟩,⟨⟨Z392,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),Z392,Z392⟩,⟨(R u76 Z1437 76),Z6628,(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u49 Z2518 49),Z3397⟩,⟨⟨Z705,Z5864,Z705,Z705⟩,⟨(R (R Z1737 u33 33) u38 38),Z6901,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨(R Z966 u81 81),(R Z6147 u74 74),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2081 u100 100),(R (R Z7161 u74 74) u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u90 Z2998 90),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5470 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1316 90),(R Z6444 u118 118),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2349,(R (R Z7519 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5773 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,Z6691,Z1496,Z1496⟩,(R u49 Z2548 49),Z3496⟩,⟨⟨(R u15 Z732 15),Z6007,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6948 u24 24) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z2841 127),Z3763⟩,⟨⟨Z998,Z6200,Z998,Z998⟩,⟨(R Z2135 u97 97),(R (R Z7208 u24 24) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3056 127),Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5117 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1006,Z6210,Z1006,Z1006⟩,⟨(R u44 Z2140 44),(R (R Z7214 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3068⟩,⟨⟨(R u65 Z232 65),Z5593,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1325 90),Z6467,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2360,(R (R Z7528 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z5779 u36 36) u100 100),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1503,Z6706,Z1503,Z1503⟩,(R u113 Z2570 113),Z3512⟩,⟨⟨(R u79 Z745 79),(R Z6022 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6953 u24 24) u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u127 Z2852 127),Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5156 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,(R (R Z6294 u24 24) u88 88),Z1065,Z1065⟩,⟨Z2168,(R (R Z7319 u24 24) u88 88),Z2168,Z2168⟩,(R Z3120 u108 108)⟩,⟨⟨Z300,(R (R Z5667 u36 36) u100 100),Z300,Z300⟩,⟨Z1382,Z6548,Z1382,Z1382⟩,⟨Z2393,(R (R Z7563 u24 24) u88 88),Z2393,Z2393⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z5800 u38 38) u102 102),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1542,(R (R Z6765 u24 24) u88 88),Z1542,Z1542⟩,(R u113 Z2634 113),Z3614⟩,⟨⟨(R u15 Z767 15),Z6067,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2006,Z2006⟩,(R (R Z2911 u88 88) u118 118),Z3849⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5259 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1096 22),(R (R Z6370 u24 24) u88 88),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2236 u108 108),(R (R Z7404 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨Z357,(R (R Z5714 u36 36) u100 100),Z357,Z357⟩,⟨(R u90 Z1424 90),(R Z6594 u118 118),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2465 44),Z7646,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3317⟩,⟨⟨(R u79 Z658 79),(R (R Z5816 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z6837 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2686,Z3647⟩,⟨⟨(R (R Z913 u81 81) u86 86),(R (R (R Z6116 u24 24) u74 74) u88 88),(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2965,(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5283 u38 38) u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1254,(R (R Z6400 u24 24) u88 88),Z1254,Z1254⟩,⟨Z2326,(R (R Z7503 u24 24) u88 88),Z2326,Z2326⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1470,(R Z6648 u118 118),Z1470,Z1470⟩,(R u113 Z2530 113),Z3420⟩,⟨⟨Z713,Z5962,Z713,Z713⟩,⟨(R (R Z1762 u97 97) u100 100),Z6917,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u113 Z2745 113),Z3732⟩,⟨⟨Z973,(R (R Z6163 u74 74) u118 118),Z973,Z973⟩,⟨(R Z2107 u33 33),Z7173,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u90 Z3007 90),(R (R Z4867 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5136,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,Z6222,Z1016,Z1016⟩,⟨Z2146,(R Z7255 u118 118),Z2146,Z2146⟩,(R u44 Z3085 44)⟩,⟨⟨(R u65 Z239 65),(R (R Z5610 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1335 u74 74) 90),(R Z6486 u118 118),(R u90 (R Z1335 u74 74) 90),(R u90 (R Z1335 u74 74) 90)⟩,⟨(R Z2369 u38 38),(R (R (R Z7537 u24 24) u88 88) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5785 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,(R (R Z6717 u24 24) u88 88),Z1510,Z1510⟩,(R u113 Z2577 113),Z3538⟩,⟨⟨(R u79 Z749 79),(R Z6031 u74 74),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R (R Z6958 u24 24) u88 88),Z1912,Z1912⟩,(R Z2881 u24 24),Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5161 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6328,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7340,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3124⟩,⟨⟨(R u79 Z328 79),(R (R Z5678 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,(R Z6562 u118 118),Z1390,Z1390⟩,⟨(R Z2398 u102 102),Z7578,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R Z5804 u38 38) u102 102),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2647,Z3618⟩,⟨⟨(R u79 Z787 79),Z6079,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,(R Z7065 u74 74),Z2015,Z2015⟩,(R u49 Z2920 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5269 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z6375 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z7413,Z2241,Z2241⟩,Z3195⟩,⟨⟨(R Z377 u24 24),(R (R Z5718 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u76 Z1430 76),Z6603,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2501 u108 108),Z7755,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3328⟩,⟨⟨Z671,Z5821,Z671,Z671⟩,⟨(R Z1656 u88 88),(R Z6883 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2695,Z3665⟩,⟨⟨Z948,(R Z6131 u74 74),Z948,Z948⟩,⟨Z2065,(R Z7118 u74 74),Z2065,Z2065⟩,Z2986,Z4836⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5454 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 Z1264 90),Z6416,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2330,(R (R (R Z7510 u24 24) u88 88) u118 118),Z2330,Z2330⟩,(R Z3228 u118 118)⟩,⟨⟨(R u1 Z408 1),(R (R Z5766 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1482,Z6662,Z1482,Z1482⟩,Z2541,Z3462⟩,⟨⟨(R Z720 u74 74),(R (R Z5975 u24 24) u88 88),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6926,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2806,Z3745⟩,⟨⟨Z980,Z6176,Z980,Z980⟩,⟨Z2113,(R (R Z7188 u24 24) u88 88),Z2113,Z2113⟩,(R u90 Z3011 90),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1020,(R Z6228 u118 118),Z1020,Z1020⟩,⟨(R u44 Z2150 44),(R (R Z7307 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3093⟩,⟨⟨Z275,(R (R Z5614 u36 36) u100 100),Z275,Z275⟩,⟨(R u90 (R Z1340 u74 74) 90),Z6512,(R u90 (R Z1340 u74 74) 90),(R u90 (R Z1340 u74 74) 90)⟩,⟨Z2377,(R (R Z7549 u24 24) u88 88),Z2377,Z2377⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5790 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1520 22),Z6730,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u49 Z2598 49),Z3575⟩,⟨⟨(R u79 Z753 79),Z6039,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6967,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2885 u24 24),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5192,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1082 22),(R (R Z6354 u24 24) u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z7386 u118 118),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z340 79),Z5706,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,Z6568,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7586 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5808 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6796 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2669,Z3633⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z6095 u118 118),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2027,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2027,Z2027⟩,(R u113 Z2943 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5273 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R Z6390 u24 24) u88 88),Z1171,Z1171⟩,⟨(R u44 Z2254 44),(R (R Z7491 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3200⟩,⟨⟨Z383,Z5752,Z383,Z383⟩,⟨(R u90 (R u76 Z1434 76) 90),Z6619,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u49 Z2509 49),Z7767,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359⟩,⟨⟨Z690,Z5848,Z690,Z690⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6888 u74 74),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R Z2699 u100 100),Z3697⟩,⟨⟨Z952,(R Z6143 u74 74),Z952,Z952⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7134 u74 74),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R Z2991 u26 26),Z4855⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5467 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1273,Z6428,Z1273,Z1273⟩,⟨Z2345,(R (R Z7515 u24 24) u88 88),Z2345,Z2345⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5770 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z6668 u118 118),Z1493,Z1493⟩,(R u49 Z2545 49),Z3489⟩,⟨⟨(R u15 Z728 15),Z5998,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z6932 u24 24) u88 88),Z1809,Z1809⟩,(R u127 Z2834 127),Z3759⟩,⟨⟨Z990,Z6196,Z990,Z990⟩,⟨(R Z2131 u97 97),(R (R Z7205 u24 24) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3049 127),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5152 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R (R Z6240 u24 24) u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2154,(R (R Z7313 u24 24) u88 88),Z2154,Z2154⟩,Z3112⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5660,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1369,Z6536,Z1369,Z1369⟩,⟨Z2384,(R (R (R Z7555 u24 24) u88 88) u118 118),Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5795 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1533 90),Z6752,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2623 113),Z3586⟩,⟨⟨(R u15 Z760 15),(R (R Z6047 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,Z6981,Z1978,Z1978⟩,(R (R Z2907 u88 88) u118 118),Z3842⟩⟩,⟨⟨⟨Z88,Z5247,Z88,Z88⟩,⟨(R u22 Z1086 22),(R (R Z6364 u24 24) u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 Z2197 44),(R (R Z7400 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5710 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z6579,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7621 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5812 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R (R Z6805 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2678,Z3641⟩,⟨⟨Z864,(R Z6104 u74 74),Z864,Z864⟩,⟨Z2038,(R (R (R Z7088 u24 24) u74 74) u88 88),Z2038,Z2038⟩,(R u113 Z2953 113),Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z5278 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1180 u88 88),(R (R (R Z6395 u24 24) u88 88) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,Z3215⟩,⟨⟨Z394,(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),Z394,Z394⟩,⟨(R u76 Z1439 76),Z6631,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3412⟩,⟨⟨Z706,Z5914,Z706,Z706⟩,⟨Z1758,(R (R Z6903 u24 24) u88 88),Z1758,Z1758⟩,(R u113 Z2738 113),Z3706⟩,⟨⟨(R Z967 u81 81),(R Z6148 u74 74),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7167 u74 74),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u90 Z3001 90),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5471 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),Z6448,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2351,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5774 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R Z6695 u118 118),Z1497,Z1497⟩,(R u49 Z2549 49),Z3498⟩,⟨⟨(R u15 Z741 15),Z6008,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6949 u24 24) u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u127 Z2846 127),Z3765⟩,⟨⟨Z999,Z6202,Z999,Z999⟩,⟨Z2136,(R (R Z7209 u24 24) u88 88),Z2136,Z2136⟩,(R u127 Z3057 127),Z5072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24231 ok24231)
