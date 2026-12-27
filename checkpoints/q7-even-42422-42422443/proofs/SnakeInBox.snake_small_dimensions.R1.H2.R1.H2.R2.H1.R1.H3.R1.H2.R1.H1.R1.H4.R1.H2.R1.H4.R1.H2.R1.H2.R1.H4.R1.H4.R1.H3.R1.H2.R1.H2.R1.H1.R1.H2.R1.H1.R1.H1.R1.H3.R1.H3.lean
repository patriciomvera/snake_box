import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878301994170105896) (lf 1062950674377801784) (lf 90117)) (node (lf 11289668611578869858322) (lf 9297978760649094119464) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136354006221012) (lf 118760074805268) (lf 136354006221012) (lf 136354006221012)) (node (lf 2072701) (lf 118757188206612) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 16644595832) (lf 990910679236706384) (lf 10403094675)) (node (lf 138001260109995) (lf 113256140750892) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1098983323848310826) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 118758664650788) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319055) (lf 100059182366744) (lf 1319055) (lf 1319055)) (node (lf 6912860231) (lf 12483035194) (lf 6912860231) (lf 6912860231)) (node (lf 16175177957) (lf 1062972120760156228) (lf 16175177957) (lf 16175177957)) (node (lf 3506491) (lf 972878685722312742) (lf 3506491) (lf 3506491))) (node (node (lf 31338833158153) (lf 1080959575597105180) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 8855401038958056620110) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 828737101985251336) (lf 139104933028053) (lf 139104933028053)) (node (lf 3178869) (lf 990895278289027120) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630814725) (lf 107214597963820) (lf 9002947960054632546364) (lf 4630814725)) (node (lf 93694038668630720082395158) (lf 981877084186689576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 105015977410596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 7674674278363839266836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14228299922) (lf 1080966176089964602) (lf 14228299922) (lf 14228299922)) (node (lf 68723839311917) (lf 1135026961187029036) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 129755190755376) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 846777889042399268) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 14227767320) (lf 4362346521) (lf 4362346521)) (node (lf 7046995977) (lf 138552290541646) (lf 7046995977) (lf 7046995977)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023)) (node (lf 3375433) (lf 828755793683021866) (lf 3375433) (lf 3375433))) (node (node (lf 90068884532267570048622626) (lf 927847081589604380) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206032956583854226) (lf 1080983764853325914) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 6936741458422261956616) (lf 16712130803) (lf 16712130803)) (node (lf 3383707) (lf 1062958370958917680) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677795335) (lf 11678277678) (lf 936856481612562500) (lf 1677795335)) (node (lf 35737953558553) (lf 1135002771930857516) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353237) (lf 860285396503117862) (lf 16980353237) (lf 16980353237)) (node (lf 1056891) (lf 7748524305053594992660) (lf 1056891) (lf 1056891))) (node (node (lf 10330320810210796666888) (lf 981901280086278228) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 7047274537) (lf 122607492726834) (lf 7047274537) (lf 7047274537)) (node (lf 3260709) (lf 1098981670956531748) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 16912449632) (lf 15906513093) (lf 15906513093)) (node (lf 132507124990160) (lf 118761350226002) (lf 132507124990160) (lf 132507124990160)) (node (lf 3473751) (lf 7305793452179133595690) (lf 3473751) (lf 3473751))) (node (node (lf 59927477755949) (lf 138546787385372) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311307530389) (lf 1004393985495842824) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710259417144) (lf 7305739390291907379208) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 117660831105048) (lf 134154915053616) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 13892706439) (lf 14228414548) (lf 936857581124190278) (lf 13892706439)) (node (lf 136351858475176) (lf 100062001020972) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 1099000915765919782) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9003074038853966594068) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 229400) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 8855419035764380090414) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 1062954528037240892) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 1062963868517138468) (lf 3211569) (lf 3211569))) (node (node (lf 8486285992611741450374) (lf 1080956277062172700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 9150666024534118629430) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 1062947375842476080) (lf 3162467) (lf 3162467))) (node (node (lf 1071961176664260750) (lf 95668786282536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 860278798225293332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615731) (lf 7674737322161552801800) (lf 8389615731) (lf 8389615731)) (node (lf 113260637044764) (lf 7305793459875714990136) (lf 113260637044764) (lf 113260637044764))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870334661230632) (lf 882808888037507132) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 7896071247040891846696) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 1062954525352886292) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 846758097833033748) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 990906274210873424) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 981901273039798316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 105015977410608) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 1098971775351734308) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 117653515894808) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 113262583201856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 936857586962661446) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 846767996390572070) (lf 3375425) (lf 3375425))) (node (node (lf 57728186064937) (lf 12885426204) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438002440724053245970) (lf 9298239990318203011150) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 936823494652755976) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408249) (lf 891820483057057840) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2617368583) (lf 113260637044780) (lf 1062952873401057340) (lf 2617368583)) (node (lf 101717107957927) (lf 1134999473396383784) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 108864469516324) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 828743702276407316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 954868679756505152) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227884572) (lf 1117024657037197356) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7449944167) (lf 860288695843356722) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 118759604289572) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 16643981336) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 131955623329876) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 945870283775557712) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342667) (lf 936842186350526506) (lf 3342667) (lf 3342667))) (node (node (lf 102266259726498) (lf 981897974504865820) (lf 102266259726498) (lf 102266259726498)) (node (lf 64327672045651) (lf 9298276025712291807322) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 765686710423339016) (lf 16577880279) (lf 16577880279)) (node (lf 10938974232) (lf 118761215098928) (lf 10938974232) (lf 10938974232)))) (node (node (node (lf 11275411590) (lf 864786790463569966) (lf 9002956971651933814852) (lf 11275411590)) (node (lf 66524279136281) (lf 13825065004) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 882810541465698342) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 9002902902068126203924) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345582600) (lf 1080980471888609364) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 7822284274044454305838) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 1004410481391730744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 990899676335603748) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952419553314) (lf 116554675683352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1941713) (lf 7600923349557583544374) (lf 1941713) (lf 1941713)) (node (lf 1990771) (lf 122609640210514) (lf 1990771) (lf 1990771)) (node (lf 3440987) (lf 7674737340853250474026) (lf 3440987) (lf 3440987))) (node (node (lf 26941189316623) (lf 11274649640) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237829) (lf 882810539452432392) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775325369) (lf 7305757404690416893960) (lf 136905775325369) (lf 136905775325369)) (node (lf 92369915805724) (lf 129749620686896) (lf 92369915805724) (lf 92369915805724)))) (node (node (node (lf 14026924169) (lf 14631329882) (lf 9002956972751445442630) (lf 14026924169)) (node (lf 33539064487979) (lf 864793387331960876) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 860290894329774122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 882796790993436708) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958042) (lf 783718697226534936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 134154915053604) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 105557411594268) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 8855365002464456196160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 134155384815720) (lf 2007157) (lf 2007157)) (node (lf 3178857) (lf 909828284765110320) (lf 3178857) (lf 3178857))) (node (node (lf 62125695688749) (lf 9297942731852075089960) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248573974) (lf 105013292957716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 909801898499457032) (lf 8255332411) (lf 8255332411)) (node (lf 119857706909724) (lf 7674737348549831868472) (lf 119857706909724) (lf 119857706909724))))) (node (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 891816087292264508) (lf 1335443)) (node (lf 1089973376620322978) (lf 9150449844055423057960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 118757188304916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 1080971125167358006) (lf 1098997070428012626) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1135023662652096556) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 122608834625584) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 108856349163556) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 136347495268376) (lf 1826967) (lf 1826967)) (node (lf 5436399685) (lf 131954281152576) (lf 5436399685) (lf 5436399685)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 7674737338654227218470) (lf 3506497) (lf 3506497))) (node (node (lf 101166412513416) (lf 786460) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 1080980466318442580) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 1062924286098178056) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3506553) (lf 990899676335603760) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208302727) (lf 117658683621420) (lf 8117459212916736180292) (lf 11208302727)) (node (lf 135802102669479) (lf 819750793317302316) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 14497079332) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 972880883537641492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 105564055797824) (lf 5838921751) (lf 5838921751)) (node (lf 138551351550138) (lf 102266258800686) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 891816085010481188) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 963870381587218456) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 131955757547606) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129454063665) (lf 990906280049344592) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490127) (lf 1062942977795948586) (lf 3490127) (lf 3490127))) (node (node (lf 26941055131685) (lf 1117009263874179100) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158293) (lf 122606687084582) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 882780298319101960) (lf 16577650871) (lf 16577650871)) (node (lf 13086588952) (lf 1098992666072973360) (lf 13086588952) (lf 13086588952)))) (node (node (node (lf 1171471) (lf 12215148598) (lf 1098997069488488516) (lf 1171471)) (node (lf 66524279021593) (lf 786476) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 945860936248999974) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 972892978165727252) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 119857706958938) (lf 6107144219) (lf 6107144219)) (node (lf 96716463925156082222497824) (lf 9150449847353957941294) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 122610043519032) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 118760543928356) (lf 3162411) (lf 3162411))) (node (node (lf 96218610196615) (lf 136347495694360) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941725) (lf 9150449851752004452406) (lf 1941725) (lf 1941725)) (node (lf 8255332403) (lf 120960776134748) (lf 8255332403) (lf 8255332403)) (node (lf 3318163) (lf 8707800044979138199594) (lf 3318163) (lf 3318163))) (node (node (lf 91277957943850287122169870) (lf 927833887449907240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 936853734980976648) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 8117414143935113560072) (lf 141303956054201) (lf 141303956054201)) (node (lf 107214061027356) (lf 7674692309255023198258) (lf 107214061027356) (lf 107214061027356)))) (node (node (node (lf 14027071625) (lf 1597536) (lf 1098997069622706246) (lf 14027071625)) (node (lf 94905178124558541550600218) (lf 927847081589604396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 909832139498405930) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 91266444738596) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 927833887449874456) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 119858981978166) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 1004418178778546244) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326259) (lf 134148204068900) (lf 3326259) (lf 3326259))) (node (node (lf 31339370061863) (lf 6442811420) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 8855419045659984740416) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681428) (lf 7231790284410349322248) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3244397) (lf 990893079265738800) (lf 3244397) (lf 3244397))) (node (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 882810540257738772) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 990910674404868104) (lf 16980599019) (lf 16980599019)) (node (lf 131952334995484) (lf 972891881070002232) (lf 131952334995484) (lf 131952334995484))))) (node (node (node (node (lf 2483101701) (lf 1335340) (lf 972891881338437692) (lf 2483101701)) (node (lf 1499191) (lf 954855486422417448) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 14965669924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 1098959680723877908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 954870335869190202) (lf 1062970465587101788) (lf 46731190542357)) (node (lf 33539064438813) (lf 1135024762163740716) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 14497079344) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 120952453464100) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1080959575597105176) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 119860592590926) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 1062972120894373958) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 8707800042780114944038) (lf 3260741) (lf 3260741))) (node (node (lf 101166412513416) (lf 1080963973643681820) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 9298239993616737894484) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 8117315064743311228936) (lf 8121147479) (lf 8121147479)) (node (lf 3391869) (lf 936857579513495600) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 131948912074796) (lf 972888583340376132) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 954858784151683116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 14966128676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345000124) (lf 7674728321559367811092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 954876383787122766) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 118760075051058) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 118759872757796) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923201055662114) (lf 927847081589604376) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663173) (lf 136354072559706) (lf 1663173) (lf 1663173)) (node (lf 111225898279995991730552880) (lf 1062963874087403600) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293523) (lf 7674692304856976687146) (lf 3293523) (lf 3293523))) (node (node (lf 59926403964965) (lf 1117012562409111580) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 860268901815189512) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 74773770403848) (lf 66528306077753) (lf 66528306077753)) (node (lf 107214597963800) (lf 1098993765584617520) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 1171591) (lf 13087801408) (lf 909835983359918150) (lf 1171591)) (node (lf 136901614297257) (lf 864791188308672556) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 105014501376038) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1098997066267262996) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 131954482479200) (lf 14698373275) (lf 14698373275)) (node (lf 106115557171361) (lf 8043735274921919152174) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960235) (lf 1004410481660166204) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 990902974870536228) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360903) (lf 864783491727163420) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 954863183003811894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 134155385634932) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 882803388063301680) (lf 3473761) (lf 3473761))) (node (node (lf 131403384971407) (lf 92365419544616) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 105012488110088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7674728314962298044424) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1597468) (lf 1062947375842918450) (lf 1597468) (lf 1597468)))) (node (node (node (lf 5570207763) (lf 16107724912) (lf 9002956974950468698186) (lf 5570207763)) (node (lf 103916399583387) (lf 1080969471201902636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 1004423674591936554) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 846770192460890148) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 1116985074618007576) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 138550679928886) (lf 15369674949) (lf 15369674949)) (node (lf 13429734148749317144620) (lf 1004423676336767044) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178809) (lf 828753594659766310) (lf 3178809) (lf 3178809))) (node (node (lf 57727112241161) (lf 864786790262095900) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 9150666030031676768320) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083)) (node (lf 3457393) (lf 882808885621522480) (lf 3457393) (lf 3457393))) (node (node (lf 11215908654132681343016) (lf 136350717116456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798002144061472918) (lf 936853735786283028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 1062924286098735112) (lf 16846315707) (lf 16846315707)) (node (lf 107213658357800) (lf 990910677626093624) (lf 107213658357800) (lf 107213658357800)))))) (node (node (node (node (node (lf 286725) (lf 864783498371137576) (lf 7305793462074738245692) (lf 286725)) (node (lf 11289920813158002606098) (lf 837761896110571560) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354006221012) (lf 122610043224084) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732019293) (lf 1062930883167944724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013707411) (lf 16912769148) (lf 118761215295568) (lf 12013707411)) (node (lf 138001260109979) (lf 1080977167783411756) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 990885382684229668) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 105557411594264) (lf 1564833) (lf 1564833)) (node (lf 5302181895) (lf 131953878499386) (lf 5302181895) (lf 5302181895)) (node (lf 16980517101) (lf 1098986074036666436) (lf 16980517101) (lf 16980517101)) (node (lf 3522875) (lf 828753597881057318) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999397) (lf 1135002771930857500) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 981897974907617358) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 846751500763168776) (lf 136905641205973) (lf 136905641205973)) (node (lf 3277173) (lf 103361072824368) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1105927) (lf 102265520603180) (lf 118759873118268) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 8855419032465845207080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 103360468844580) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 7748461254658811691028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14228299922) (lf 1135014320964337722) (lf 14228299922) (lf 14228299922)) (node (lf 68723839311901) (lf 131948912312364) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 129757338239024) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 882806686598234148) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 14630469656) (lf 6509830169) (lf 6509830169)) (node (lf 7047094281) (lf 117661971955796) (lf 7047094281) (lf 7047094281)) (node (lf 16040714415) (lf 111063493050442) (lf 16040714415) (lf 16040714415)) (node (lf 3424585) (lf 846770192460939306) (lf 3424585) (lf 3424585))) (node (node (lf 90068884478223274941366282) (lf 105559559241756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056095482002) (lf 1117012562409160794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 7231889363602151653384) (lf 16712130791) (lf 16712130791)) (node (lf 3441023) (lf 936859778536783920) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1677795333) (lf 13087653934) (lf 9002947964452679057476) (lf 1677795333)) (node (lf 66524816023607) (lf 12214255660) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944788) (lf 1004400584578973734) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056887) (lf 972886381095862292) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 116554675683363) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581247) (lf 819750796135940142) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 1062954527366152242) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 891820483057057828) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 1135012667535654936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712325) (lf 136355548954736) (lf 1712325) (lf 1712325)) (node (lf 1153054011731837136) (lf 990907379560972370) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3539287) (lf 7674728333653995716650) (lf 3539287) (lf 3539287))) (node (node (lf 59927477723173) (lf 1135039055815114780) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470319301) (lf 105012487651336) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710125199416) (lf 972878683709046792) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 119859854393368) (lf 120953259130928) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 13892968591) (lf 14227767363) (lf 8707800060372300988486) (lf 13892968591)) (node (lf 1116998273120780456) (lf 1080963973643681836) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 105014769352746) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 91262686642212) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962132) (lf 105557411463192) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1153027620231119008) (lf 1080959575597514798) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 891820491177246788) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 1062964968028782628) (lf 3244337) (lf 3244337))) (node (node (lf 8486322021408760414342) (lf 1134999473395925020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 864793389479493690) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 129755190755432) (lf 16846315699) (lf 16846315699)) (node (lf 3228003) (lf 846777889042399280) (lf 3228003) (lf 3228003))) (node (node (lf 1071961176664227982) (lf 7084333443002902364200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834291348) (lf 1004393986301149204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389615723) (lf 972886380290555912) (lf 8389615723) (lf 8389615723)) (node (lf 113262784528412) (lf 7674728341350577111096) (lf 113262784528412) (lf 113262784528412))))) (node (node (node (node (lf 1204359) (lf 963877533915988008) (lf 8707746011679214305340) (lf 1204359)) (node (lf 133602945163411) (lf 8043645199630836695080) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 1062972117538930708) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 882786895388868628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 1062963868517335120) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 116554675683372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 107764957872176) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 101158828245028) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 119852807585816) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 116561118134336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 1004417079401119814) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 8707709970787567370278) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128457) (lf 13825064988) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020455122562727954) (lf 8855419056655101018196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 118756382900232) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3424633) (lf 936856480001851440) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4765048839) (lf 113262784528428) (lf 7674737355146901635140) (lf 4765048839)) (node (lf 101717107957911) (lf 9150666016837537234984) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 122608834625572) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 8707691946493453205524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910023) (lf 963877535526600768) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472891) (lf 1135039055815114796) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986815079) (lf 882810542271004722) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 101162049536036) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 16912449560) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 136353669906516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695729) (lf 1004418179583852624) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359055) (lf 118758664699946) (lf 3359055) (lf 3359055))) (node (node (lf 128654538793122) (lf 113256140750876) (lf 128654538793122) (lf 128654538793122)) (node (lf 51132995624981) (lf 1117024657037197408) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 8707628889501600137224) (lf 16577880247) (lf 16577880247)) (node (lf 13086457880) (lf 990906273405468720) (lf 13086457880) (lf 13086457880)))) (node (node (node (lf 2885804043) (lf 878307492130979886) (lf 990910678431400004) (lf 2885804043)) (node (lf 35737953443865) (lf 14227767340) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327)) (node (lf 974959) (lf 9002920916466635718676) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8043645202929371578414) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 1004411580903374904) (lf 7584161833) (lf 7584161833)) (node (lf 3227943) (lf 107759119400996) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 1080980466318344216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611397) (lf 7896071254737473241142) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 1062964973599031378) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 891806191687614506) (lf 3490139) (lf 3490139))) (node (node (lf 61026184060967) (lf 819747494782402600) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007239381) (lf 1004410478170505224) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303956283609) (lf 7453331357280361742344) (lf 141303956283609) (lf 141303956283609)) (node (lf 107213658325020) (lf 134148204068912) (lf 107213658325020) (lf 107213658325020)))) (node (node (node (lf 1319049) (lf 786467) (lf 990910678565617734) (lf 1319049)) (node (lf 67624059232307) (lf 102261024309292) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 936839987327189028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020038606868) (lf 11274616856) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 113261912113206) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 936856487451033668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227955) (lf 120953259130916) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174565) (lf 113254932512796) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 9298086860234290741312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867109) (lf 1099008064269221996) (lf 68727597867109) (lf 68727597867109)) (node (lf 3211625) (lf 936849882931986480) (lf 3211625) (lf 3211625))) (node (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441748167) (lf 860285395295158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255266875) (lf 972891877848776712) (lf 8255266875) (lf 8255266875)) (node (lf 119859854393372) (lf 972886383511781432) (lf 119859854393372) (lf 119859854393372))))) (node (node (node (node (lf 1597587) (lf 95668450738220) (lf 8707755018878469062716) (lf 1597587)) (node (lf 1089971177395601554) (lf 9298023796645367906344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 122606686879780) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 990873288056373268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 120960775422044) (lf 1220629)) (node (lf 35738222026797) (lf 981902372551442476) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 114362027737136) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 114354578391076) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 138546786959384) (lf 1564815) (lf 1564815)) (node (lf 7047012421) (lf 136352327729216) (lf 7047012421) (lf 7047012421)) (node (lf 16175194347) (lf 108864469794886) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 891803992664358950) (lf 3522881) (lf 3522881))) (node (node (lf 12349415590) (lf 16107044892) (lf 12349415590) (lf 12349415590)) (node (lf 133605361361107) (lf 1117009263874277460) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 747672308155727880) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 107759119401008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 117660831105068) (lf 891820485338775620) (lf 13355786375)) (node (lf 135801968418983) (lf 837765192095219756) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 14967046180) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 846758100785922068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550138) (lf 105564793733166) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911047) (lf 909832140035276850) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 909830483788398628) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 100062001020952) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 136353804124246) (lf 14027415749) (lf 14027415749)) (node (lf 111225898279995991999184976) (lf 1004423677142073424) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162451) (lf 972878685990748202) (lf 3162451) (lf 3162451))) (node (node (lf 33538393350187) (lf 1135023662652096540) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045637) (lf 107764958093380) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 891787497708060680) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 95668450738200) (lf 118761349333040) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 5301723147) (lf 13087719478) (lf 9003002007648207601732) (lf 5301723147)) (node (lf 11511308769138242289688) (lf 16107044908) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 9002956945263654748180) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 119859854442586) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 9298023799943902789678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 122607895380024) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 990900775847247908) (lf 3195179) (lf 3195179))) (node (node (lf 127005338443943) (lf 1117024657037197336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970472298791108) (lf 9298023804341949300790) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7718199347) (lf 14967046248) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 1062968270724628522) (lf 3375457) (lf 3375457))) (node (node (lf 91277957943849737030778894) (lf 954855485616783400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 1004417075240370184) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315284696) (lf 846751503716155400) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 286748) (lf 8117414167024857743410) (lf 286748) (lf 286748)))) (node (node (node (lf 114359947870344) (lf 16107044899) (lf 1062958370959196230) (lf 114359947870344)) (node (lf 103916399648939) (lf 954868679756480556) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 945860936517435434) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 1062940778772611108) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 954855485616750616) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 12214599734) (lf 1728707) (lf 1728707)) (node (lf 68726792429613) (lf 118760410701892) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 1099008059235991588) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663433) (lf 131948911886364) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1080969471202164800) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316500) (lf 7305577260705321746440) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342701) (lf 101162049536048) (lf 3342701) (lf 3342701))) (node (node (lf 62125695672361) (lf 117659019165736) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 118756383457288) (lf 16980599003) (lf 16980599003)) (node (lf 131954482479132) (lf 936849884542795832) (lf 131954482479132) (lf 131954482479132))))) (node (node (node (node (lf 4630585349) (lf 548908) (lf 8117504244514963456060) (lf 4630585349)) (node (lf 31339772796967) (lf 8855392010868080934952) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 105015306240036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 7231952420594004721684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981044251920580612) (lf 981886984287633466) (lf 1099008059235991656) (lf 10182981044251920580612)) (node (lf 68723570860077) (lf 119853210615852) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 120959097602096) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 6979715108) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 12214255640) (lf 2214830105) (lf 2214830105)) (node (lf 7047012361) (lf 13825212494) (lf 7047012361) (lf 7047012361)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 118758396723238) (lf 3293509) (lf 3293509))) (node (node (lf 12349415560) (lf 864793387331960860) (lf 12349415560) (lf 12349415560)) (node (lf 8929206034056162730178) (lf 981902372954128470) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 747672311913824264) (lf 8121147447) (lf 8121147447)) (node (lf 3416479) (lf 118760543928368) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 131954482479148) (lf 909834883848290372) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 95663954444332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 129757338239012) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513899808129212) (lf 972885281584218132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 963883583041880142) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 11677728814) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 122610043469874) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 990895278289027108) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 963875879145439256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810635) (lf 138553095848026) (lf 1810635) (lf 1810635)) (node (lf 111225898279994892218925104) (lf 1062972121565462608) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359063) (lf 8117414162626811232298) (lf 3359063) (lf 3359063))) (node (node (lf 59927477723179) (lf 1135026961187029020) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510599237843) (lf 1004384089891045384) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259515496) (lf 1062924286098276360) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107215269134360) (lf 120960775323696) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 1433743) (lf 13825761358) (lf 8707773038774536716358) (lf 1433743)) (node (lf 136902151184553) (lf 927841584031383596) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 122606687420454) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 9003001981259928535060) (lf 2056431) (lf 2056431))) (node (node (lf 119859250946194) (lf 136352529055840) (lf 119859250946194) (lf 119859250946194)) (node (lf 141300197728441) (lf 954858784957300782) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846266603) (lf 909832140706365500) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 1062960569982205988) (lf 3457327) (lf 3457327))) (node (node (lf 127005875364007) (lf 954855485616750620) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 963870382258569270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 122610311299164) (lf 16443662515) (lf 16443662515)) (node (lf 3490145) (lf 936846584397054000) (lf 3490145) (lf 3490145))) (node (node (lf 131403384938639) (lf 1080956277062205480) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 122604674154504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315055288) (lf 972885280778911752) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 107214597963804) (lf 7231970454783723536440) (lf 107214597963804) (lf 107214597963804)))) (node (node (node (lf 3422773267) (lf 16643981347) (lf 1062960569982451786) (lf 3422773267)) (node (lf 138001394393259) (lf 1116998268757737516) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 105014769811498) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 882798990016725028) (lf 8658034753) (lf 8658034753))) (node (node (lf 86441664369572614215221262) (lf 1134999473395925016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259650) (lf 105565599039546) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788191944845590572) (lf 107764958167108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359035) (lf 936839987327270950) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061861) (lf 927837185984806940) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712335) (lf 9298239982621621616704) (lf 1712335) (lf 1712335)) (node (lf 136905641320661) (lf 747672307484622856) (lf 136905641320661) (lf 136905641320661)) (node (lf 3482023) (lf 891816085010481200) (lf 3482023) (lf 3482023))) (node (node (lf 91882494649641645491191848) (lf 138549740404776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798001593970114710) (lf 1004417076045676564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 81367081975828) (lf 16846250203) (lf 16846250203)) (node (lf 878297596123529256) (lf 118759604682808) (lf 878297596123529256) (lf 878297596123529256)))))) (node (node (node (node (node (lf 548869) (lf 878307491728326696) (lf 7674728343549600366652) (lf 548869)) (node (lf 11289920815357025861650) (lf 7600923341861002149928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16644776150) (lf 1004423673115541524) (lf 16644776150) (lf 16644776150)) (node (lf 68727731888189) (lf 972870987932844052) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14161191059) (lf 16913031292) (lf 1062968273274765392) (lf 14161191059)) (node (lf 138001260044443) (lf 1117005965339246636) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 105015306240048) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 93465468026916) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 113254932512792) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484325) (lf 1099000917779185732) (lf 16980484325) (lf 16980484325)) (node (lf 3277117) (lf 7674692302657953431590) (lf 3277117) (lf 3277117))) (node (node (lf 57727112224777) (lf 12214255644) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 1080977167783559246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 882780298319003656) (lf 139104664461525) (lf 139104664461525)) (node (lf 3252619) (lf 1062952873400696880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 105564055535660) (lf 990895279094595644) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 9298140890235679752232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 107764957872164) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 972878684514353172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14228299922) (lf 927847087293972544) (lf 14228299922) (lf 14228299922)) (node (lf 68723570745373) (lf 136347495694380) (lf 68723570745373) (lf 68723570745373)) (node (lf 134156258156740) (lf 134153237332016) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 891813885987192868) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 786456) (lf 6510092321) (lf 6510092321)) (node (lf 1477237857751449608) (lf 119860995244116) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 8855513644349823500462) (lf 122609103339594) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457353) (lf 882798990016774186) (lf 3457353) (lf 3457353))) (node (node (lf 90068884532266470469812234) (lf 1080969471201902620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 1135026961187078234) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775)) (node (lf 3506559) (lf 111057654333488) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2751668233) (lf 878304193596047406) (lf 972892981386952772) (lf 2751668233)) (node (lf 31339772715033) (lf 12482723884) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 860288695038050342) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 891794097059708948) (lf 1056879) (lf 1056879))) (node (node (lf 10330428896601853558792) (lf 116554675683395) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564859) (lf 9150404811357684154414) (lf 1564859) (lf 1564859)) (node (lf 8121032805) (lf 1098983324385181746) (lf 8121032805) (lf 8121032805)) (node (lf 3326245) (lf 936856480001851428) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 113256140750872) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611409) (lf 138554572243056) (lf 15906611409) (lf 15906611409)) (node (lf 140753663541456) (lf 1004423677276291154) (lf 140753663541456) (lf 140753663541456)) (node (lf 3359067) (lf 882798992432857130) (lf 3359067) (lf 3359067))) (node (node (lf 1433647) (lf 1135043453861691420) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 860285394489851912) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554777) (lf 828737105206640648) (lf 136905775554777) (lf 136905775554777)) (node (lf 131954482479128) (lf 1062970465587003440) (lf 131954482479128) (lf 131954482479128)))) (node (node (node (lf 1171593) (lf 14228676692) (lf 972892981521170502) (lf 1171593)) (node (lf 136352328261800) (lf 1116992771199516716) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 860285396771553322) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 828753594659684388) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 6442680344) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 565315) (lf 9150666020136072118318) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1004411581708681284) (lf 16846250187) (lf 16846250187)) (node (lf 3309873) (lf 14496366628) (lf 3309873) (lf 3309873))) (node (node (lf 8486322024707295297670) (lf 95660598984732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 9298023806540972556346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 129757338239080) (lf 16309182643) (lf 16309182643)) (node (lf 3260771) (lf 882806686598234160) (lf 3260771) (lf 3260771))) (node (node (lf 26941189365801) (lf 783718700582027304) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 860280997248581652) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 891787499989942280) (lf 8389615707) (lf 8389615707)) (node (lf 116561319460892) (lf 972885284000137272) (lf 116561319460892) (lf 116561319460892))))) (node (node (node (node (lf 1335431) (lf 107213658783784) (lf 7674737350748855124028) (lf 1335431)) (node (lf 133603213598867) (lf 864783493874843688) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 1098983322371915796) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 936830091722620948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 1098992666073170000) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1080980466318344236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 122608700391472) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 103358119936036) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 6442811416) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 119859653066816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 882796793409601574) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999369) (lf 14227767324) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 9150566961834990714964) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 990866690986508296) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3449251) (lf 945863679390810160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 116559171977260) (lf 7748524331441874059332) (lf 9597689991)) (node (lf 135802102669491) (lf 9298239969427482083368) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 114362027737124) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 7231970434992514236436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 981890282822516800) (lf 3691192343) (lf 3691192343)) (node (lf 12886450362) (lf 1135043453861691436) (lf 12886450362) (lf 12886450362)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 1062950674377408548) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 864791188308672536) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 138552693194836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722499121) (lf 118761216008272) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440975) (lf 990885382684278826) (lf 3440975) (lf 3440975))) (node (node (lf 128655344099490) (lf 1080977167783411740) (lf 128655344099490) (lf 128655344099490)) (node (lf 64327135158341) (lf 1135039055815114848) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 828737101985349640) (lf 16577781975) (lf 16577781975)) (node (lf 107213658325016) (lf 114356189265968) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 2885902347) (lf 927848737299611694) (lf 118760409989188) (lf 2885902347)) (node (lf 66524816023593) (lf 14362001452) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 1004411579695415334) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 936830093333495828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 1080981571400237142) (lf 1946378259) (lf 1946378259)) (node (lf 35738222010417) (lf 864786792409727022) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032745) (lf 909832140437930040) (lf 8121032745) (lf 8121032745)) (node (lf 3260711) (lf 1062957271447273508) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120682653817520134) (lf 1080981565829988376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810629) (lf 864791190456238134) (lf 1810629) (lf 1810629)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 8707755008982864412714) (lf 3539291) (lf 3539291))) (node (node (lf 25841409253391) (lf 837761893560320040) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510599237781) (lf 891817738707189768) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956283577) (lf 7674692286165279014920) (lf 141303956283577) (lf 141303956283577)) (node (lf 10939105308) (lf 1099008059235991600) (lf 10939105308) (lf 10939105308)))) (node (node (node (lf 1712265) (lf 1335392) (lf 118760544206918) (lf 1712265)) (node (lf 32439015923739) (lf 1080966172666970156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 118758396182564) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958036) (lf 819747494782369816) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1004417079266902084) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 1062970465587003428) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 117653515894812) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 8855401031261475225664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 1099008066416705644) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 945857082320945200) (lf 3178861) (lf 3178861))) (node (node (lf 62125695688745) (lf 105564391079976) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415315) (lf 1004400583371014164) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 936823496263729160) (lf 8255135803) (lf 8255135803)) (node (lf 10939531292) (lf 891813888269008952) (lf 10939531292) (lf 10939531292))))) (node (node (node (node (lf 106663500726406) (lf 107214061027372) (lf 7674755365147364638780) (lf 106663500726406)) (node (lf 1089973376418857106) (lf 927833888658145320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 105014769303588) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 81370840170516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 864793393975787578) (lf 129756868477032) (lf 15944596496403)) (node (lf 35738222026781) (lf 117654187327532) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 122609505796144) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 115454224236580) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 11677319192) (lf 1826959) (lf 1826959)) (node (lf 4765294601) (lf 138551351017536) (lf 4765294601) (lf 4765294601)) (node (lf 16175194343) (lf 122608834904134) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 8707755006783841157158) (lf 3547567) (lf 3547567))) (node (node (lf 11342758024) (lf 16643981340) (lf 11342758024) (lf 11342758024)) (node (lf 120410819158163) (lf 1135023662652194900) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147507) (lf 6936723444023752441864) (lf 8121147507) (lf 8121147507)) (node (lf 3219847) (lf 1062957271447273520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 131948911886371) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 864786790262095916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 122610311200804) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 8707709960891962720276) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 16912982202) (lf 113261375242286) (lf 16912982202) (lf 16912982202)) (node (lf 16040911015) (lf 936853737799548978) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 936852081955274788) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 1080963973643681816) (lf 1466531) (lf 1466531)) (node (lf 1712331) (lf 14630518874) (lf 1712331) (lf 1712331)) (node (lf 111225344864161882050265136) (lf 114362027933776) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3227987) (lf 8707691958588081111082) (lf 3227987) (lf 3227987))) (node (node (lf 59926672416811) (lf 119853210615836) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995510293) (lf 122608834625599) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 936823494652854280) (lf 2039929) (lf 2039929)) (node (lf 107214061027352) (lf 990907372917112880) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 5301723143) (lf 12483584058) (lf 1062957271447568452) (lf 5301723143)) (node (lf 106115288719529) (lf 16643981356) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695248) (lf 118760074952742) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 990910675210174484) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 927837187193028654) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742763) (lf 1062954527768805432) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 108858631045156) (lf 3244331) (lf 3244331))) (node (node (lf 100616656707719) (lf 92361929850908) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 927841585239539766) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 129756869156972) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 1062942977796407338) (lf 3408225) (lf 3408225))) (node (node (lf 96218744414351) (lf 963862685005742120) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 122610043125768) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 8707709954294892953608) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 1335324) (lf 8707755013380910923826) (lf 1335324) (lf 1335324)))) (node (node (node (lf 1204243) (lf 16107462768) (lf 9003074066341757288518) (lf 1204243)) (node (lf 103916399648923) (lf 963875879145439276) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 118760074985514) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 93461709930532) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 963862685005709336) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 122610043617348) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 6936741474914936373286) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128487) (lf 138546786959388) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192783) (lf 1116998268757999680) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 7674512142180183867400) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3285391) (lf 1062950674377408560) (lf 3285391) (lf 3285391))) (node (node (lf 62126769446957) (lf 11275075624) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 1062968268442927112) (lf 16980598971) (lf 16980598971)) (node (lf 138551552344092) (lf 8707800052675719594040) (lf 138551552344092) (lf 138551552344092))))) (node (node (node (node (lf 2483200005) (lf 1597484) (lf 936852083566051388) (lf 2483200005)) (node (lf 30239992635415) (lf 9150539916047970631720) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 122607894986788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 7305739396888977145876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 1080983764853276716) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 122610311200816) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 129749620228132) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 12885426200) (lf 4362346525) (lf 4362346525)) (node (lf 7047094341) (lf 131955220676686) (lf 7047094341) (lf 7047094341)) (node (lf 16040943791) (lf 936859785985917002) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 990883184466690086) (lf 3342661) (lf 3342661))) (node (node (lf 32438747504683) (lf 102261024309276) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 1080981565830070358) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 8707610875103090622472) (lf 7986798647) (lf 7986798647)) (node (lf 3539325) (lf 990900775847247920) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13356032135) (lf 138549404860460) (lf 9002920942854914785348) (lf 13356032135)) (node (lf 1515577) (lf 1080959575597105196) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 134155384815652) (lf 139103053766869) (lf 139103053766869)) (node (lf 9335178535360133824700) (lf 882786897804951572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 1080977173353726030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 990896933328093234) (lf 7584161895) (lf 7584161895)) (node (lf 3195173) (lf 103361072824356) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 105559559241752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941707) (lf 16107044960) (lf 1941707) (lf 1941707)) (node (lf 1153054011731837136) (lf 1098992671106433104) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3408215) (lf 846770195413827626) (lf 3408215) (lf 3408215))) (node (node (lf 33538393350181) (lf 131948912312348) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307530437) (lf 105012487553032) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259515448) (lf 6936804508817045258248) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 113262784528408) (lf 14496366640) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 1695887) (lf 13826023502) (lf 972891882009526342) (lf 1695887)) (node (lf 105565532897448) (lf 954863182198259756) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450596896) (lf 1062954526560845862) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 1062930883168501780) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069845) (lf 1117024662070427760) (lf 51129237069845) (lf 51129237069845)) (node (lf 869299194305118368) (lf 8855392014166615818286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726091) (lf 118760075132988) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 118761215098916) (lf 3506479) (lf 3506479))) (node (node (lf 6715398561535624495238) (lf 981877083783626780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 1080963973644025910) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 1062972122370768988) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 118759201587248) (lf 3514795) (lf 3514795))) (node (node (lf 855780147877691534) (lf 1116985074618040360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1062972116733624328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410180837560) (lf 882780300735184904) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 102265520603164) (lf 972880885953560632) (lf 102265520603164) (lf 102265520603164)))) (node (node (node (lf 5570453523) (lf 16644333688) (lf 972892982192259152) (lf 5570453523)) (node (lf 138001394393243) (lf 1135012667535654956) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 1062954526829281322) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 891806189405683748) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 95660598984728) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 122608700686404) (lf 16175177963) (lf 16175177963)) (node (lf 3391803) (lf 118758396264486) (lf 3391803) (lf 3391803))) (node (node (lf 26940786647049) (lf 954858784151683100) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 8855392031758801862734) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 765686706262540296) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506545) (lf 936852081955274800) (lf 3506545) (lf 3506545))) (node (node (lf 11216124835161333678120) (lf 7084369471799921393704) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136903762043093) (lf 945860935041040404) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846119099) (lf 828743699055018004) (lf 16846119099) (lf 16846119099)) (node (lf 11275624488) (lf 1062968271664152632) (lf 11275624488) (lf 11275624488)))))) (node (node (node (node (node (lf 155659) (lf 927848736896958504) (lf 972885284268572732) (lf 155659)) (node (lf 102816619585683) (lf 7822284270745919422504) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644776148) (lf 122605479460884) (lf 16644776148) (lf 16644776148)) (node (lf 70926889558125) (lf 828743699055116308) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 1098997070293794896) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 1135020364117164076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 105015708942384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1062942977795899428) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 116553870049304) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 138550948364346) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135039063399416036) (lf 909835989198389318) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 8117414160427787976742) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061833) (lf 12482723868) (lf 31339370061833) (lf 31339370061833)) (node (lf 102157552558725185994768402) (lf 9150666037728258162766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298276040563618513108) (lf 891787497707962376) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3375481) (lf 1098981670956531760) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4764803079) (lf 107215269134380) (lf 8707854098070271393852) (lf 4764803079)) (node (lf 93696104730988573316399126) (lf 1080956277062631464) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057755) (lf 122608700391460) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 8117396136133673811988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1736853) (lf 927848738507571264) (lf 1736853) (lf 1736853)) (node (lf 11658900736126696767532) (lf 138546787385388) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 134155384815664) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 936849882931986468) (lf 3490073) (lf 3490073))) (node (node (lf 1581217) (lf 16107044888) (lf 1581217) (lf 1581217)) (node (lf 1477237857751433224) (lf 14227865684) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 62129856913457) (lf 1098989372571549770) (lf 62129856913457) (lf 62129856913457)) (node (lf 3244363) (lf 891806189405732906) (lf 3244363) (lf 3244363))) (node (node (lf 129205167055019) (lf 1135012667535654940) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 9298239996915272777818) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 7674611221371986198536) (lf 16712130743) (lf 16712130743)) (node (lf 3539327) (lf 945870276460675120) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11342520455) (lf 864786796906020910) (lf 8117513256112264724548) (lf 11342520455)) (node (lf 66524279136297) (lf 12885426220) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 8707754996888236507156) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 116561319559252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 7084387489496965791790) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 882810542673657912) (lf 8121098345) (lf 8121098345)) (node (lf 3162407) (lf 118760409694244) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 1080977167783411736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810641) (lf 138555109113976) (lf 1810641) (lf 1810641)) (node (lf 140753663525072) (lf 115461539561554) (lf 140753663525072) (lf 140753663525072)) (node (lf 3391835) (lf 8707746001783609655338) (lf 3391835) (lf 3391835))) (node (node (lf 26941189349415) (lf 783718697226567720) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319253) (lf 1004403881100640264) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 7231970428395444469768) (lf 136905775554745) (lf 136905775554745)) (node (lf 136352529055768) (lf 1098999263142838320) (lf 136352529055768) (lf 136352529055768)))) (node (node (node (lf 1712271) (lf 14362894422) (lf 8707809067571555745862) (lf 1712271)) (node (lf 1531963) (lf 1135007169977434156) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 860288695306485802) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 846767993437601828) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 92361929850904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 129756868476964) (lf 3162419) (lf 3162419))) (node (node (lf 1384489) (lf 360476) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 927847082797678656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 134153237332072) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342691) (lf 891813885987192880) (lf 3342691) (lf 3342691))) (node (node (lf 35737416622125) (lf 8855220874082240544808) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1004396185324437524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 8707754990291166740488) (lf 8389615675) (lf 8389615675)) (node (lf 117660831105052) (lf 882806689014251576) (lf 117660831105052) (lf 117660831105052))))) (node (node (node (node (lf 1597575) (lf 1080971124227833896) (lf 972886383780216892) (lf 1597575)) (node (lf 837769598262853778) (lf 8855301938875533361192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 945837291111579668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 107214598307894) (lf 118761349513298) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 1117009263874179116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 108864469516336) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 107756703318052) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 131948911886360) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 12885688384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 122610043633734) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 8707745999584586399782) (lf 3473729) (lf 3473729))) (node (node (lf 101716168335497) (lf 14630469660) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 9298140914424935563348) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 74773770305544) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3473785) (lf 118760409694256) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10134560903) (lf 116561319460908) (lf 972886384317087812) (lf 10134560903)) (node (lf 101717107859607) (lf 11677319212) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 122609505796132) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 7674692292762348781588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 981891934036115520) (lf 5838675991) (lf 5838675991)) (node (lf 138551351550138) (lf 100067235512366) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 882808885621522468) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 927841584031383576) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 14362083414) (lf 14698537163) (lf 14698537163)) (node (lf 70926084153393) (lf 122610043715664) (lf 70926084153393) (lf 70926084153393)) (node (lf 3457359) (lf 93465468076074) (lf 3457359) (lf 3457359))) (node (node (lf 1053944579064422562) (lf 1080980466318344220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 1135043453861691488) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 846751500763267080) (lf 16577781943) (lf 16577781943)) (node (lf 10939105304) (lf 1062963868517138480) (lf 10939105304) (lf 10939105304)))) (node (node (node (lf 5033517067) (lf 1080971124630487086) (lf 1062968272469459012) (lf 5033517067)) (node (lf 66524816023577) (lf 14630469676) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1004417077253636134) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 9002947938064399990804) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 1135024766928781398) (lf 3959660571) (lf 3959660571)) (node (lf 70922862567473) (lf 8855301942174068244526) (lf 70922862567473) (lf 70922862567473)) (node (lf 108807751488355205487820840) (lf 118760075100216) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 936857579513495588) (lf 3309863) (lf 3309863))) (node (node (lf 100617059377319) (lf 131948912312344) (lf 100617059377319) (lf 100617059377319)) (node (lf 1941701) (lf 8855301946572114755638) (lf 1941701) (lf 1941701)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947)) (node (lf 3277149) (lf 936842187961401386) (lf 3277149) (lf 3277149))) (node (node (lf 61026049810471) (lf 864783491727196200) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 1004411577682149384) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 972880882732335112) (lf 136905641107641) (lf 136905641107641)) (node (lf 13086588956) (lf 972878686527619122) (lf 13086588956) (lf 13086588956)))) (node (node (node (lf 1712289) (lf 786499) (lf 1062968272603676742) (lf 1712289)) (node (lf 67623924949035) (lf 1116994970222805036) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 990883183660941348) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 864783491727163416) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 62129722712109) (lf 945863686705791044) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309875) (lf 129749620686884) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241189) (lf 119852807585820) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 6789068426640514777096) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3195245) (lf 118759604289584) (lf 3195245) (lf 3195245))) (node (node (lf 62126769446959) (lf 113260972589096) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 860290892853379092) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 8707800026287440527368) (lf 16980599027) (lf 16980599027)) (node (lf 13087014940) (lf 972888582535069752) (lf 13087014940) (lf 13087014940))))) (node (node (node (node (lf 1409359877) (lf 360483) (lf 7748569363040101335100) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 12818186276) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 1062930883168043028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 927848738104918074) (lf 134154915053672) (lf 46730922074131)) (node (lf 68723839311931) (lf 1117010363385823276) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 115461539381296) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 14495907876) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 864786790262095896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 116562057658446) (lf 7047094343) (lf 7047094343)) (node (lf 16175194319) (lf 1062958376529264710) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 936839988938145830) (lf 3178821) (lf 3178821))) (node (node (lf 101166412513416) (lf 16912449564) (lf 101166412513416) (lf 101166412513416)) (node (lf 133604958691475) (lf 9150666041026793046100) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 972868788104249352) (lf 8121147495) (lf 8121147495)) (node (lf 3375485) (lf 1098986069003108400) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355835527) (lf 131952334995500) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 927837185984806956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 12818645028) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 7305793440084505690132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 16913006781) (lf 116559910174766) (lf 16913006781) (lf 16913006781)) (node (lf 16577781959) (lf 945860937054306354) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 945859281344233508) (lf 3490079) (lf 3490079))) (node (node (lf 10773096719422698307588) (lf 1116992771199516696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 131956025983066) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991998988336) (lf 122609505992784) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3277139) (lf 7231970447087142141994) (lf 3277139) (lf 3277139))) (node (node (lf 33538124898341) (lf 1080983764853276700) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045589) (lf 14966128703) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 118756382998536) (lf 70926621122665) (lf 70926621122665)) (node (lf 1597464) (lf 115455700910128) (lf 1597464) (lf 1597464)))) (node (node (node (lf 5301985295) (lf 13087752250) (lf 7748542346939895201862) (lf 5301985295)) (node (lf 136902151184567) (lf 16912449580) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600452128) (lf 122610043371558) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 118757188763668) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268019740704) (lf 9298086850338686091310) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181262891) (lf 882810542942093372) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 1062958370958917668) (lf 3359023) (lf 3359023))) (node (node (lf 127005875314855) (lf 11274616860) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465414) (lf 8855364996966898057270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 134154915668084) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 846774590507466800) (lf 3440993) (lf 3440993))) (node (node (lf 131403384971431) (lf 981877083783659560) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 1004423672310235144) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 7305793433487435923464) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 548892) (lf 8707800049377184710706) (lf 548892) (lf 548892)))) (node (node (node (lf 3422724115) (lf 16107044931) (lf 936859780147445834) (lf 3422724115)) (node (lf 138001394393267) (lf 105559559241772) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 990896932791222314) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 828755793682972708) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 136351656640566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630956) (lf 990899682979577924) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522871) (lf 8707628905994274553894) (lf 3522871) (lf 3522871))) (node (node (lf 57728185999399) (lf 11677319196) (lf 57728185999399) (lf 57728185999399)) (node (lf 7584096337) (lf 1135012667535917120) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250566740) (lf 666607518621007880) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3441009) (lf 1098979471933243440) (lf 3441009) (lf 3441009))) (node (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 990866691792273416) (lf 16846315739) (lf 16846315739)) (node (lf 92369915838504) (lf 972892980581646392) (lf 92369915838504) (lf 92369915838504))))) (node (node (node (node (lf 4630683653) (lf 100066497314860) (lf 8707800054874742849596) (lf 4630683653)) (node (lf 65424633258023) (lf 9298113868637915480104) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 103358321360932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 7453313349478921994260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1220754) (lf 102265520914490) (lf 1220754) (lf 1220754)) (node (lf 35738221912093) (lf 1117012562409111596) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 12818645040) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1062947375842476068) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 13825064984) (lf 6509830173) (lf 6509830173)) (node (lf 5436383241) (lf 136353267253326) (lf 5436383241) (lf 5436383241)) (node (lf 16040911055) (lf 118760813355082) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 1062940778773151782) (lf 3162439) (lf 3162439))) (node (node (lf 58827831894059) (lf 1135009369000722460) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929188018558074372242) (lf 9150666042126304673878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575)) (node (lf 3359103) (lf 108858631045168) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 138551552344108) (lf 972891881875308612) (lf 1122313)) (node (lf 35737953558569) (lf 1116988373152940076) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 105014500917286) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 9002893894868871446548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31337759285257) (lf 1135020368882270286) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 8121032807) (lf 105015306682418) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 1062952873400696868) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1080969471201902616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832771269) (lf 16643981408) (lf 14832771269) (lf 14832771269)) (node (lf 140753663541484) (lf 1099000918584492112) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424599) (lf 8707709972986590625834) (lf 3424599) (lf 3424599))) (node (node (lf 59926672416805) (lf 136347495694364) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771155) (lf 122604673597448) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872496543863466164280) (lf 7231952413996934955016) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 117658683621400) (lf 129756868476976) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 11745222791) (lf 14227767331) (lf 8117504250012521594950) (lf 11745222791)) (node (lf 136352328261814) (lf 963870381587218476) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 1098983323579875366) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 1098959680724336660) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 2953019416) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231151800) (lf 9150539919346505515054) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 990896933999181884) (lf 15906726059) (lf 15906726059)) (node (lf 3178801) (lf 114356189265956) (lf 3178801) (lf 3178801))) (node (node (lf 8486322024707362447522) (lf 92365419511836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 1116992771199860790) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 1098999268176199772) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 97863514603568) (lf 3539297) (lf 3539297))) (node (node (lf 1071961176664260774) (lf 1134999473395957800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 122605478903828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315)) (node (lf 105564055535644) (lf 8117414170323392626744) (lf 105564055535644) (lf 105564055535644)))) (node (node (node (lf 10134659219) (lf 16643981379) (lf 945870277937086544) (lf 10134659219)) (node (lf 102816351084699) (lf 963883575726948396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1062972119015325738) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 936842186350477348) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 360472) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 116560715481146) (lf 5839118407) (lf 5839118407)) (node (lf 16980484331) (lf 1062957277017636932) (lf 16980484331) (lf 16980484331)) (node (lf 3473723) (lf 91266444820518) (lf 3473723) (lf 3473723))) (node (node (lf 57727649128485) (lf 95663954444316) (lf 57727649128485) (lf 57727649128485)) (node (lf 1974481) (lf 8043744299713359953998) (lf 1974481) (lf 1974481)) (node (lf 139104933028069) (lf 74770012209160) (lf 139104933028069) (lf 139104933028069)) (node (lf 3539313) (lf 118759872757808) (lf 3539313) (lf 3539313))) (node (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 14564376788) (lf 1004418175557320724) (lf 14564376788) (lf 14564376788)) (node (lf 9298289549712696230074) (lf 846758097832935444) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 13087604776) (lf 1098997068683182136) (lf 13087604776) (lf 13087604776)))))))
set_option maxRecDepth 524288 in
private def p28702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a28a5c0c322931d5c352c78d0d4907860ae8163096a07828a3c0850149451623b85888deb1e3437a51438a3214fa0edc66b03b6045a8a0c03d09760c3a89fc05f002944f623c800f02c144ee223868108b11d163408433013244b487d87449ca339441d883ad1c75394672883b920890e7e179839ea26b0b2402d90c28e8b047414a80cf01cd1cf633c844b226a0e0c3a287470f421e6c3a9873d08b203c41f351398cf210cc896811f226f1d7c07386b18e2a1ac24ffc12513fd44d606985ed0706103a899c5f505111176223845ca26314542898486a25f1d5c3c5c78d0f1544b6223811f0866116249bc937225a23bc12188eca25b093c12489fc926f0944123824d12590e7e2b2839e91f324dc47c512b85e60bb41ef4fb99f2e38641d78fb8873f023c1cf4f338d0a3ccc890848693ff111c340845921ba42a2145c2c5051524de49b824b048227fa49bca11048a2d4247cc93711f208fc4a05129810a0e82893d121224544962288400a24700c40b1439b889e11441cd5121897212d43354203825e080a88fc2f3010a0e7a88ec5f505153cce3428f32a0870bcc1cf5037a06e40f41aa9042851b0b14146511b858a17d4146511989d206b20f1c2c903c5445e0ef91158a4214742435113a226413418d902ea2270c8418a906ca22344448898ae9049e2bda889c24104922c4a888c9291236090c48e510f8cb2193c2ed510d825a013c0d2510b892a0bda38dc7510e351a7e3a8869ea21318c41e5858a8d431c1c35045ff88ea11dc2ff50ad897642b2883c68705c10b5633982bb024a0a8416a51058cea0b4a881c12705c144062f786830cd5068e02781a28dcf1e4c37350ff811e0e8a111c2bf04453ffe15d8ffea1fb0bbc01b8063061d082e00a90af041608da36bc7a10dad43ee3aa85f18f361ab22f7c5f10bde121a87cc12721ef016c03950f589c214920b0c13102c142b609890ac85c70b0c345825705c543ce16182e2a1d7034420850e98a1e07b429c436988a6018c1b450e78bee0e4c20e50dd8e221d6e3ae875aa173049c0394fff824a0b5a7fbd0bb00293cce289866a8ee3159404782128d2b0ee403b809c8bbb124409e43618a32150a011cffb0046370c754818521ce42e47f784890bba12847fe84d321d204ec35f86950ee20d8486e84f686c317742508ffd06c23ccc7ff45dd80463fdc6e145d98bba19442ec50e780323aa285cd0b906723f92872d0ed0d7d42e601183211b853fe639d87a10d453fde1908fe49f9f061409d4f018d2a1dc427c469982fe06c409d469788e211ac18546918a5613e2011c3611ffe008c23984711d52005434b90e50d211a5e2a5854d1fee023c7e746919d521a44712801d06c23ffc0948489027a1b0434b87830d323f942508ffd1e023f7630583b70ae91a46011847308e200546678cd10d213cce3058f01869a3fe2369c5290d8f134c27c46999d520084094802306c23ffc244847308e20054363871b0d321b0c87346c785ca436c17b8e25075a02147fb469180d6019485d40238d8e3f74239846d199e33440118f3321e206b2011c6911d5200c4780816f21d63ff409580331fd612b40118f6f038e1b4c85c50eb89423aa40108fe48d8f1a440188f0102561224754816f00423f942508ffd21d6070c09c469180623c0434886c6a1e300bc016806b21df09e408b50ed8f0a1dc2363c12b09123aa40b7813c8d233aa401180331fd61aec34886c700623c0409584ad02de052c8768f33038e3dba876c0331fd612b40188f010d761a443638023025605bc0a581c508e611b40d550eb80663fac25680311e021aec34886c7004604ac0b7814d04321d841738361091213b425283171fe243ac23484d306663fba875c00b1ffe11cc237854d04263f3a874c1bf1edd0d8675484a31fca0084094848906c2439e09e90e582fe3dba1b0d0e51c4a128c7f28ffb08e611c42358ccf19a20c7418983211fe23fac6e1803306160d8400a80712175439636186990e363aa42518fe500420b947fd848905ee0ed418e8ff9068e3fc2871c6970f0615d2870c5b1017608da86fc31d1ff543762958f6ea1b7126400f83b905ed43661d880790139435e2d880bb07ed435608f80fb08b21acc3d08752a1a70274868c6c10d3b1dd434e50cf815e1664866c0c70b82432e353875d0f2143261e980a6a18f0de428b8542a18b040407f81e30cc208e2861c51903c5430615f80ad0b3608942e086f30f421e1a85fc5f30839151e85d809e8a8315043298546a17b134c27d50bb810201fc08b50b9836a000a85bc4a11ddd0da629183688c7f0b240f0463d8c7a193c31f50a7826a429a3b5c45306d11c7e348871e8da31e4c36840038006000426a81a28e6f1a5c39b46938d261daa376c6970dd91ba639387850e691b2636487950dd11b4e369814a83bb0b240ee46d38d921e5436950b58f261b1a17dc2ed05f51b563c286d4a16702141e080a4a16302d405c8014a15f02dc059801485c30b0c17050ad807a058a855c44f06f20cbc1b450a985760b522c8c0470029162e2c8846f0b154006298852d2001429e041855b0425429618983211bc5428e114825e827704a409d50a1a14214b42948f82a1433e1429890289fb342847b085311fb1428629685291ebd427e01a8039022d39d60dd81c1038639d284ec12505a5) (q (ReplayFast.packedGroup 6 0x17e62fc80d5041a0a3a8abc6a50185454e06c841e8f3b1ac43ce50d581a617b41384361932a454c8ae85030d0a2cfc440887d06c2108c219842916562ce42f9917d22da44c429f4361967e047c8a9915d0a06460c34290d5052245a48ab8b13055629541bf8faf06c2150c0dc8513035e3ca28b4d16922a5460e8ae91530d0a458c59f517d884610cc31a857d165545ee0548116a2a70adc8c18b3f168e265421a917d22ba1a3452a917b22a63eaa8bdcb3f168e460c4ca811f0ce610d422d915d0d1a435452a87530dae45f48638b1f22f6461c55f80570a2207440dc83511f5d461e346835106c146160188160a30745f48ae868d167e4606863917f86e22c7a863c51700ba431c19e876aa18b431422d517d86fe45728bdca5522a7454c4fc5165871a10628aec99522f62d0c4fc915d167e132c7d6811f22c945ee5a1917986ee2cfa322c0d90bfa107a29dc09901cd14d629d86450a6945de08e91758cfe42a28b9c05100b62afc287819d03a145c602d863ea2df1a04854516d8a0a161431a516993f245745a1837f22d145ae87d80e8a2c70ddc1b88b43163e140c863510b80b6442a8abc6812152437422d50d59252265459f811f13f2455c211843308522cac59c916521a942ae02e90aaa1ab43548b491630a062d0c1bb8e92a2c743542f991630c6a0f3c74b516586de0dfc1bd8b43163e132c33e915d0a1a456c29c5157967e27e44ca811f21aa455c8b28e9922d327e48ae8b4322cf140c2a0516586de0dfc1bd845716862c7c3ac84cb0cfa457428687790a71455e08f863322ae455422b867d06e22d0c8638b1ea2af047c14887550ebe17c4389915716260aac58280cf01ce02642208b2aa2af1a048ab5163a1aa17cc440887d0c6a0d4c2c2857d065e3a4c58f8375168644c42a15161a1f6116a8afc50d05fe0d6a3bfc7130efd45760f98a54a2b7445c22e51598d4e1c42192c2ff0649455e1258714a24f116c88bc75b0ef9435686a82b6a217146431f50d5a1aa1e8a882c5230c7d435611e90d4a1d710d459f50d593f224a4022899502362d1c1488b3f0ce610d48aa87570eaa1a942f880c701ea03a2862c61721831dd43aa509d82f23a6a3a8c51721561d443b54fdd8ec21d4a799c3cd014d24de016802f022d23e607d87648f4f145c1b547a58ece11a23d1c12721e51d4659c83290bca1d423d0c3ad1c151e7e047856504291ab608f86ac8f3704c479941db8592076a105c2c704151e6622390d483c304c40f0473d8b321cf23cac2c9222d1e4e098912688b319e422c478d89263f723c2c24921811e0e49b88f88ef70aec882475d85ca442a0d1c4d703451d4622490ea8e97040c86245dd8252177234ac01f0d291a662488698840304bc1004137825204da16bc2bb05ad074616081d0834304b40d041a5825a069222dc44708b5089615f8224829b04ac0a64149825605220a5c12b0295051e0958146844f0afc1134221857e08820e9c2c103a504f6094813c827304a409c413f825204fa102c12f04091c5615d909c85a70aec16942d185760b4217bc2e505ed0e261758388860b0b9c182438585d60e121c3c2eb070d1046224841086b311341ac46b38e2a1aca389c7150e251c0e38a87028def1c5437b46a98e2a1aa207dc75d01f51abe3ae86ae8e631d7439847078eba1d2a353c75d0d4d002638380088d8b1c1c36246f18e0e1bc239cc7510e711de63bd87788e5f1dec39747258ef61c9236dc77b0db51cfe3c6873e8e471e3439147758f361e623a3c79b0e8d1bf63cd86fc8ec31e843b0468f8f421a3a39dc7a10e751cae3d0872a8df71e8437d46f38f421bca3b3c7750f051d3e3ba874e8e0b1dd438247278f0a1c9a371c7850dc51b863ca86e08d6f1e4c35b444b8f26112a399c7930e6519363d3864c8ecb1e9432647638f4619323b0c79f0c9911a63b284688d731d8c23446b78ec211a235ac76708d103ee35b80fa8d671ae407d469b8d6a03ea347c6b301f5002634d800888971a3c0044271857a09c2207c449081d0f9e22583e687d3112c1f44357889a0d5a1adc44d06b50cb6174832c86570ba4195438b85d60e2a8aac44708b11156223845488af111c22b513b824a44ea899c2c5226542fe22790bea24704c4891511d858a4472894c2f322513ffe3408ffea21b135c88650ff8aca43fa86dc2e521b51a5e0198696a1cf113c87350c38592430a0efc2c903bd0db6229836c835304cc0d441ab826606aa20cc44f08310cc6178833086cf114c1b3436588a60d921b5c45306d508d6163823484730b1c11c423b858e08ea147c2c5051d0a261628288850f0b1414341638262058a0afc13102bd05960988164835b04cc0d6420f826a083a109c13504250e8e17983a2873b0bcc1ce415d82620572186c2ef06190fee22883fa87f311441fc43f788a20fda11bc2c7046d085e09a8216842304d41084215826a08520d7c133035d0c3e177830e86170bbc185430785de0c1a184c2ef06110e8617983a087e711441f943f588a20fd216fc2c305bd0b7616182dca157145c8554421889e108220ec44f0839106e227841a883f113c20f514185de45021cdc2f3073544660999118a1af114486b4771826a1dc2870c2c721c1454e0f281f316862afc8a8c5190a89453e039803502c11ab622384590eaa1e6c356914d819e) (ReplayFast.packedGroup 6 0x8ea8edc1272397096c8e551d9854a06748b151d7854a0a7453651d5886a03a28e9c0af0b320f9a8e8c6c50d69473e7cf83151f25287e21a8a1ea39b060474d51cb8d1643ca8e4d1c923963aac0be8f72a397062c0c28e8aa39336b46e2817f1b01471e3ab87590f161de42e0864b0a651bde22e91bf0dee1d7a8e2c3bf07f53fde0998ff6970f0ddc5c349ad86ee0dc44d651c386ee2e9a8e0c11f01a210a48b5d16b22a90236124808ca37f0924056859b044946f64b78aa1085225d24b7c427086a25ba8ddc4f10c3146e605d83faa36f17945a351b58246031a8d9c5990b7946c617f906ca35f02b40578a5e811b02b48d64089811a022408b51ad8cf20d5e0918356a2ff06ac28d917e970f0dc45c351ab8a46018c1b54b3f81622cfa86ac293033a4352385c27121521bf438551a989be06aa8d3c55b0b19467602f815903c545968b280d7041d464624f85889687148c5a151658ee24594108517989ce06b28b7c5e50c2d45962b1841ca20b081c89f50c58e5e1d626dec431024636f27efc083041d3f6e05d83f89b7b45548608614968f19cc8624b4380c6078a59fc59f04452c4e1b491190ea12c16005809e910322043964abf81ae045a4cac25521e6194432989948f3b1e740744a558f3a18524fcc109083d26560a781e3021e08e243fc4bb007a0c323a8c06322091bb601f81410331014659f875122f22d0c376887f00a245e45a18af716260a8c4ca487f90fe2d1a3a8c99513f22d1c3a8917916861a148ce49f9886a1d46582810100a245e45a18af716261d44376806b14aa079c0f88abf13f2430c0a7825f222236f47ef834d063e3f6a582c05122f22d0c57b8b130ea21bb41b78a5503ce07c455f89f900b6430c039814f031e44442a083511fbd1d4659f9191168e1d444ca91a7162604740288a55053e45bc38886af23522d0c34285030c7645942fa917d160946468d38b130ea2265402891908ea31d4459f4b39821201ca3a8d1a716261a043a88423132a047421f8b3914aa034414f919aa2f345e4376517f89d21daa3a8c995234e2c4c08e8b4722ee1c4438384230dda2cfc8d48b4322fe1bb41b7805d0ea146a61bb86eca34f2cfc376805115ee0ddc5a140c9823e0264064912ca3470f5c17d50eb8106028a376c6ed00a243ac8d19107162629540f381f5157e465c5a151a3a34629528d2c46d08fa16328d1d0eb132a1bb402891071efa0a7c58950eb968e265437680512346295415290eb2035468e4ca91a30dda014452a82a506a2407c0df8eb4a3472654376805114aa0a947be51a18e7e1d5a8cfd0af04c1467628191648e8f1d1c3aa519ba15203a48ccc6af0e21465e28c86850a89465639d875308b91bb61bf86eca3270564103801495ef1a34881492981aa045a376cb3f0dda048c49446ed96862cfc376899515ee2c4c0fa8a5495ef2cfc33e8051220e2d1c21a91730eae1bd43aa877514aa014409382e10ca6441c5a382dd03e607a415284f113f22afc30b805b0c8e2bdc0f146ed96860d1c4ca805114aa464c5a3910716260a7c3765107824e441a8c9c435054a3e028c8c43505463e028c7c45d01934524064518d8ca2196431d518b8a0618ea8c4c19d1e45461e2d4866a86b314441ac455f8abe19aa8c1c51103a12bde11e8141029e2bdc49480ad0449460627381aea2fb033c14a80e8a2ef0a8c33a90a8a2e710d4339845aa2cb014421184290c7617cc59c5163819e179c138515989be06ba8abc4a305f5431e33a8b2a96671a342a24b2ba152185c3ba870a963f1d8c440c73f07d121f68ad853686af11748a480c680a32cfc028835710fa2d0c43fc68522c521f61bb835780a20d5c5a187298a060d861bf854086af0d8452a835703ea2c4c440812721e6095457b823d125201441558b0503d22afc02d867d132a0a443948073031e21ee0ee81e30a3a06b2394c0ad218e047c1bd8b1f08ba1d5c352873f018645a404c8b330d5a2cac2148335167217cc8b24357932a0a4443e899500a2220408f8a5506c20a441558127160a24a4879823d04aa2bdc05683570cfa11743ab87530d4a1b5c0639173007e01ca1abc0cf057a19f408f844710fe21ec1bd8b1f0a1a11743ab87530eb21a94395868f0ef2031c061805300aa14dc29c8043012a13bc18d86ad00120d5c21487290659431e08f84230882116c59587570132455a440ca5500a21a1c58981f500a22654148868710fb1bb45894781897a45ba37cc2d322b2031a376c67f023a45dc25ec7110eb61172113c05706b501465a38995167e295415b82b5044e2d0c1bf80510d1a4602028ca55044e2d0c1b084350ce6047c22d87570ea61a9439f868d024e43cc12a8af7047a24a48638b1f0e5602b415f8127023e111c440887d22d2031c0618b33007e026403990f9165601440848059157e1a3c00a851101a20e441ac8b390652094e2fe8420844f0ddc1488435024e13c413382c30ce6047c22d87570eaa1d6435286f50be21dd43bc86170c32191c32485e30bca178429b8533167207a422780d9157e016c08b80a9091a0b2c08f887f10f612f435b84690df21e043768573044e078c32990f3047a24a404c80c2844f0d840b382910282053c57b8227044a08141298095019a039a8b4c2ff0b3e02c41f4515d829e4442285c6e70d6e080c2ce850b0ec1))) (q (q (ReplayFast.packedGroup 6 0x302460683ad17d211f45e88be5004200140b481b118490abe16282c3055d30de09e86c318531c6c86d4c2589ae04ea604c2c5058e31425fcc2eb19f52f860b48c8a97b30b141638fde97a30b1416481ae9773135c09e42eb858a0b1c7ef82ea8cbf16e42b942eb85d6197c5e8832117712f4618e806d17f1197e1758021000a05bc2ee86c30e36436c010800502de177410b82c5058e197c6288d4c8cbf1b0c38d83af05ed135e90586c285d7085c67782eb000a12bc0b7812b058a0b1c1648fdf04222fc42a4847d003a06bc2ee8c6b0d761adc26a84d719fe0cf467344eb98d60cce0e38c8a800b2f84913800517b22f8490b8caf06660c4c655433397a200146428c290cbe30945ec849109d60d04199813b198632cc35f852b09a63c025e8c65f000a309401083431955197e0028be1242e197c9138cae827304e45e6d0e509f1197e5ec831717c200149138cb4800b30945ec84910252001432f8bd106860ce41a68bcd05ce12b4614813b0d761afc8768c09062e347469884d3217a1adc30585531a7a34a4616c4a307860bea604cbd9179a197c1a1834f18112f3632f833906860d3c5e88005184a2f642488be1242e345c6848d070a52134c27c87730d8a04ec0b3818523d62f32614cbd9184a2f840b3817f030a31ba5e8c4eb0cbd2f260df81b918c513ae17a84eb1849197e0028c2517b212445f09217185230b46718c37179247ac0b38c8b02761afc8768bd10cbd30de5ec8be1242e491a616d245185200146128bd909222f846168c370276059c0bf8c6fa3d62f0a61bcc2517b212445f092170d7e43b418e83131a12323c19a923f0d2130b65ec8be1242e0c741898d090692345a614cc2517b22f8490b8c5f185230b40d8831318dd30b65ec8be1242e0c4c6474c29985a3092002cc25004200146148c2da47a322a614cc25004213ae1a7833909d6490a002c00517c22f646128021242e0d3c6718bd186920c5c675400597c22f6461280210922485c5e891eb02ce04e40028c8f19160d0c18b8c9297a3309400c802117b22f8490b8bd0800b309401086bf21da001432fcc2517b2124467f869109aa134c91c400597b230945f080190042485c32f810b06860ce41a6841f000a2f465e88bcc800b30a45ec8be1242e0b1c164803102ca11dc00284d31a0e0c5c68e4c2997c22f6490b8d1718130c5c69c40058d7e43b435d8be117b2309400c921f003a001424881290d6e15342a98691181235ac6a583c722512f666168c371ac630a4612849717c22f648f5816702721afc87684fb0c020b1c164803102ca129c09492171a260b9c35d86b708ee11ac91486570cca489c65f854d0aa6359c6a385890b1e0efc2ed4c3797c2485c689834f069233ec1888d34985b327c61281b118f52f665ec8c2d17c2485c6898bd9068630da63dcc5f18f530de18c8d34985b491467d4c2989aa134c63d921d1a452f465f09217246a0c6c18b834317a130969158be1242e30dc6148c2506860c5c61652478636338a915cbe1242e48aa922cbe1242e0c8418a8d12a487490c645834f1941490e62f81b1247a0d3c63e5241859a291a91fc4d31a0d48f60d88c5f18d548ee2da8572a47331ac90e8ce6a46f09241278a58a46b338c18d8bc8a467432c06151f1a3e227aa918c5b900a148be1e985daa45b11f42c4522b986e0c4c6145229831e47aa913c2c5058e0b24912c211041e11dc911c00b02c9488616282c71a063144655521fa42e0b1c16484a7095a05940188bcc89d7197c16286690592487c0d484eaa43f0b1416481bf037206bc631521d858a0b2427481aea43700642ee5219889a015c07d50d180ee434290bc2c70592485625d803d02c9484e00e80bf21a148462da8406a41f0fac906c0330619482e38d82f6a40318041594217858a0b1c0478565042d47f65bc8249169d47b62a283490a7d317e16282c90351316653d824114c9304616282c922b12f865f08c1098ab122c3484c518ab60842583c295160d312616382c3188b173c12f4c41a3fa04f261fc2c70586097a5f0d201188a31048f68167058e0b0c62c8491187e312401085dd0d821d9c62a825f0b6a173c62f854d0ae60ee41d283ad17c2451c62852098ab218b42c74c5d9312261c14b8996987f3164248920123da059c16382c3187e097c2da834f18b9119635e86930d7e43b424881bf0a561192868c09b21a2177262ecc5d037e14ac09c86bf0d7a43b4349846589f211942675207803a026c868813ca23f0fac88f52058aa601f41c45203924a248c213892aa403064c8f651ff89460f3c17d51a38946468a8fbc6570cca1752622d1ed02ce0b1416382c304221dc47ef855b18a22f8462f83b1003a126c09e86c10ece47dc2da825f222231128fec57323eb1d9c36051ed858e47d41618ae913d60b248f68aaea3eb0b1c161825d23e947ee2a68572a3f318bc15751f7858a0b1c10885490ab615cc62f51f5858647c462251f38ab244a28f8d1f1047e091448e51f191d609044f651ef858e0b0c12e51ed83d630fa8f5c2c7059200c40ae47a786fa1e9a8f4c2bd0bce1d828f3c6f30e110e6623b830b0731077e099813103bd0e661cc83fa8abf158c2af46178bce185a09bc01d026d47962be85852229478e8aa912f0b850d6602b8358a3c303642fe841ca3bf016400a51dd8b5e) (ReplayFast.packedGroup 6 0x1ccc2a58385071601e460383d91ab6306c5fc856f0b6a305260dc6550cc608f42ea8c159aa60f348924bf99246113c59a80af024619cc8a5915487b335a424c82f70e2e1ccc2a5838b00f2301c0538d690702108c17a83d909320bdc2a587190ece2fc622887358daa15ca000c4d30e6a1cdc3938719065a00043ae405587720eb402a8c068657134c205832a97df0e6c5f5c46f05f52f962e79124972b114422986ca971f0ef417d49b3889e26cc5c7842917292f86227845309d20cc25d9c3111765248e4918d530f1a0f3460383cb1ad20eec6a48079079233f400f83a521b60aa6154871c97b311441ff40558dd63522029c05300aa112a5e8c78b0b812bfe22885b515fd248e6ad88e1889e2494491842911c12f26228844f0dc52ece68a8451089e114c183847506612cae0108c2495ff10146a948f98baa1012424c05723051e3622883ff1aa51ce688b85388e0b00c402446eb88a2113c37546ef8ab20e6a375c08507391b8e17990fe8dab16d420246cb80660c22355c5fd01b20a32348c6750bca2caa2a8c5510bce0812303c1310325116622384310ada116489785bc8a9f02241df90428a1700ac0a544f78cb61062275c7390ddd135e2f9841889a306ac23a816088c3101c2d283fe866712bc012814a857308a40b142b18452084a154c6a1013509be1c4857307ca09b62da8402843b16c48dc41fb80fa081447c813e83971b8c36541a582d204ea09bc6c30e360136010849d05ed012e5fe804d026e012c24e8021074a072c26b81a48397127401083a509ae2bfa0d0c1c71931012e5fe8137009a0e9417581a10396012c2a78cbe80970ccc62f80050592012c6408ca50362071c517404b800a1534025816902de327a0e5cc5f093a00845f284d709a204fa0d0c3a5093a00840d0869118be0aa463e41a198be127401084d7179204fa09bc04d074a2ff41758005058a0b1c1618cab17e213ac10d821d043e331c09b81a108c233fc0e58d030562160412f41cb803a0bac655807718be31ac0dc813f0d861a7c04e809b02361afc37186c10ece1aec37384d505222ecc002812b05720b24161854d040a15d43c6826d04de181c27b80e91916072c42486ab02d2142c0fd4461800a0ccc681854d17c2012a0d0c2c50586126c24b8d0323f233fa09bccab000a2fc4275821b198e01dc00e8cd70e0a2bfc2308463092e33fc6088c6b036e09a409b820502861bac36a81a08e0b335c6558bf100ee00741d282c705861b0c360869f0ece02740708cf70e0a340c12f849b0a9a48ea382c3cb19e513ae0028be1003a01dc00284eb0e092f1624d854d027a080c47cc6e70d751c1638286bb027a118c22f82030d920522382d0b50dce2fe2275cc5f09d5012e00e849b009604f2026cc09009918b62e791088b1f04748cd404b858a0b0c36087670095153e190831d178a01b465a44f78406081410d826d01d246643bd44d183622fa2199c2c5058647e2154c1b11941073603e81cc854f06e4100c49d00421a420e6c553071501365fe804d19ae008424e81a50d861c6c1008ce10eba073462f8c68839b2fbc1008ce1004212740d286bb0da2001409581b9039a336c5ec81a28403008424e81a50d76304463486d1000a04ac64481b1038e068c19e8cda839b0ed419d8cde834b001409e81691911037e002812b058a0b240a286b509a206ba026cbfd05d618b45f882eb1956001416282c9009a31ac13483331561013603b801d243a30445e88ce719fe1344236847d05d2125c57f86bb0d8a1b9c06f86010099037e002812b0592163c681854d0c1a1ad410181451581013600e8bb3092e070c57f86bb0d821afc36886e70e0a43b40268c6b18f62f42026c077000a0ae413484d50342069410282a70552080427b81cf039a01342a785510cfe037c10e88f895ff001409e813f02d206dc62f8c628d23135c09f462d8c5a0b141618aff16160a4c525462d858e0b0c3488beb0772331465c862d188a32a2316cbeb077233141d78cb70ab20ed465e849d004200140b5813d0d7e1af48768693182a06dc60d86010c5a330c27dc4d509f5306e002858b0b1e16d424f8cbf198612bc2678529068e32d260acc5f18c91a460028c1518360ebc1dc83b50d22086c637469198e212740108c671842070c09f86bf21da1a4214bc297148d31c66088c8118e631dc24f9208984335ac66a8d4b1aaa31f42ac85cf18422f42348c4d30d21319e633921d17a2349c68f8ccd08da11f42e7858c98cf31dc19d8c70984311b42c6469189f618043488c8118ce31d42e7858a8d2313ec3008bd108da11f42c78ca50d22359a60dcc5f17c930560db8269058a29125fec2c5181230841758c1b18be3054134800505922ff455846f1840a1bc435a41cb800a0ae40e481cb11f1012e90085748053027434e871905ed0026095804b00520022657c47d0b0d31ee26884fa98df0b1416382c315ce2ba414a8984986f102c1c548ed817e23b25fcc14908ce080a175c2eb058a0b1c1088bf918130b1416182ac97f30b1423e82c9035e30540028c2117f22ff60e38c1697f30b1416482c315622acc14a897697b3071c64442eb83fe0bac24e849b24410bae1758bd917f200145fe8c09186e05a464f4c37804230da604cc091acd303626a84f8977300845dc4bfd858a0b1c108821717fa)) (q (ReplayFast.packedGroup 6 0x117a25fc1bf19190e762a8839b0e92309a1cdc3cf17b10b9617284f4868b19e48e042e587a62f62136c45f04da0d0c22f8317189d09b61898c4a80eb117c18983a500ea1bbc172801d092212fc22f845119e20eac67c8cf517ca33240c1813d04da0c5c6768345191a1194680407585ca007425f83a508be11442278551189634141d88cf105e643fc1ce839b195a01d423b831b179616dc5ef82190e922f122dbcd050caa198c2ea923119911546189845e85cb12fc1728c27077230f2172c2e5097e0e9422f86ef062633c2172c4bf074a0ebc17244bf8aa20e94237839b09460d3425f4551874a0bea25fc4bf1ac20ec46a244bf876e0eac6a7445f88be11442298b9a88bf21f422f8bcf097e1a6c2a585b7178200640c2849108a20e94381813d0d821d9c39a44bf8b6e2f040c284bf09ea2c7c38183d30d62066c4f844bf963e16dc5e08185097e484c5fb87030953173c2a8445f88be12a434d445f88a2113c17990ff08be2dfc5d883a507720e6c5f5874c976316dc5e0818524361b043b387030a9a12445f84b7f89ea3054381474d88a2114c3a64b1f874a21f65ec87028f1b0efc37744bf80f201dc25f8bcf0aca117a2dbcb950b6e01b468545b7972a19541b786670a8a32442988453163a13061b88b3c897f1144227807500f20e8c5e744ab876215ca254c6ef077e1c0a253ca2706e2285a233c00b0425117e22884531809111625684af094e2dfc38184bf0f1a2fec62686b31782111443e84f4888b12b42578bb50d361c0c25f878d176212ac254845f08ce111400b8bb309821aec36186c10e661a7c3b385b715fe2f3a2dbc07907620e2404d838b0ae615d405785b70bca2c7a5dac4bf0f1a12b4257870316fe0f3c5f244c1830a04f225fc4ad095e130425f83a507720ebc34d86ef179d12fe5bf84ad095e1c0c25f869b0b9e12b425785510e0512fe260801f097e2eca5d8c45108a62ed48a08bb0898312b4257870316fe13d45d98c150d6200845e7869b075a12fe22f8467097e13046204c43a3ea04f2605c581056d2dfe25684af16fe1c0a602ccb12282310a5e7c45108a6314c8a08d0c96ff30145bf8bcf003a2eca5e7cbb3095e12b45fb818308be04f4361871b08be19542288663080a0ffc2ea83a5079e0bdc3c64bc188a2114c5e79141178130162288c0507a60ffa602c65508a2198c47c4bfb88a2114c1834bf788a2114c6659141188d2fb622789d713b210a44aa4be7830a486a5efc18f22452ece228845317651ac62e786b0971b34bc18b8d0e8d630f4c89244f5800213d43588c0a8dc708a410846b1971a0d3c5f944f5800213d45fb833506721ac227acbed181e1b8c5f3800117be12440948b7f05d21ae48768b8d17e60d341a18c0517f6182c29484f497db00045c68bed09462fca5f3c4d309aa2fdc5f08be697db2e345f982fb079e300a371c451089e152c2a68bff0dc62fb2632c115020a01ca630c31319e9315e5d389c298732eb4612c371171130865db8c6c98272edc67646b197f60c745f9464d8d6219322b7c60b0add2fd66098972971b2e341898bf4974f2e9c2148bac9837140c15b4c13889e2a8c2148a9c980f020c04f43cd879a2f625fcc5b914f52fbe257802502f2052a5f1c4911f9d2f6e248813a9777137c0d64bb786420c4c18e8d0b172a2f4a5d9c4af095a2e6e609914118552e4e092868105ae437489d4b8d972a0c845dd4b7f88a2114c25784ad17c645045fa49b1971a2e4c21489b095ff0ef45f749239ab216e4668487d87a22f623c6c45108a612bc256874d98964504672474982fe3232381c45108a6315c8a08d0e8d67063c382469b88a2114c63091411a351a5601980488aa31144202453d972a34421c3c4a105f50e161d382e597b233d20e6c4df0a0d04be33e887c80ab102c0e640098ab6020c10a400180aa33f43c68009124611446a983bf07960f4c6a48d5b180e10142e78cd3017e2f6c09780330002345420583111a4a0cd469b412f80121e346a983d3180e248c22884050b9e334c05f8bdb00aa33f422983091a2a01b41888d36800300243c68d5307a6301c4918451080a173c66980bf17b6000422784530066345417f8b188003000469283351a6e01545d98cfc8003015467e80090f1a354c1e98c070796356c1df8d4900f20e94228844f08a6102c1c38b9b16fe00046b2834906e234da02ac78d00120f3c6a940099ad2199c32e8655089e002467e8d53069a356c3c683bd1a920d0c69b8339069e34946b286350a7a102c30591c3174900266b48009074a0152004c009004230e2004cd6909320bdc38c87670012152c57f857280a744bc2e0400980a635a424c82f70e321d9c38b86e70e3a248c5db8451088a113c6a482f321fe33040048c07182a354a004c54d0d421264172869500ee15d42b9811b01a215441028203085e103c14e80ad0e921d3437a87030d6646fc004916280a735a424c82f70e321d9c38e86a10e2e1b9c1728923176e114422783851a920bcc87f8cc1025e15345fc8d5b1aa63054603869500ee15cc08d80dd0406014c21a857480a71144222844f08a62e6c5c180b123a6014c39f869a982b0f043754bf99ad21c643b3849917f2180460a83bb1aa53056227844297f335a4228844f05e643fc66083d98a9a15d21c2cd6909320bdc38c87670e2e) (ReplayFast.packedGroup 6 0x6d451584a31d5e39e40d581d7032618241908cb11d6928ae16682b9195a06d40e0852b08da194c33085d51d823a8473c85b9031206ac5158a6983ae064a508cb11139b01441278926859b194c15c82df08da273450884a31d9a3afc75681b303120b3474381ab03ae064c50785311dc20c840368d909423273432982b905be19842ea8ebf1d5a3bcc0d98189059a16e47438a1116f2064c0eb81f503d22b42511ca2b03ea28424e6c65305720b7c75f8ead03120b344e78a79033614c47708cbf1dae273425183131d99273675686530cc23bcc2ea8bf89073075c292476f898e0142307ca6f13b5119e0438212878302bc1ab42b988de11b432d865308ce14c415c860f0ede07040da8e790356148c18e8eaf09460be41a683390c6e3b0475d8eb30c162e645c483b707520d5475c8dff1d6e0f04758460f8a6211b4235865b0ca63afc3b781b31d0e06ac29181d7032a0c7476684a3069a0ce431b8ef31dda3b6c3078b8906aa3b5c41ac03306150ae623382b90c1207043b7c53114a51826236876f0c120d3419c8a228edf14c423589db02ea062c7338d83197a461473c81c509aa31543b686d1025a3acc19c8609863a3aba15cc5311d7e0ae40d98e87197a39cc0ba89f685733afc32d865313b605d40c58e73139a0ae42bf86368b2b153403b820488cf11b464084670b2a1dbc0e081b51cf20d0c75781ab0a46075c30481948edf32042ca846708da3afc1a181b31d9a3a1c0d581d70edd1e362918bb08b2b165423346b786f6149234bc35f176116562ca816708da196c329834706860cd431d86b70a561e3455582670c223b2476c84d318aa1db436890b5221a0c847418d8d031e06ac73781c50a462dfc34b802b1da51ade1a18ecd0d6e1dbe0ca8313197e3b5a35bc18f14d11a4e18d8ed68c131a5c1898eb08c070dec0e285248b2b059c11e84890cb6194c284834706860cd431d8ebf0a5620e441a8aab183e308c75d8eaf1d66182c301860909a631543b6876f0d260c846c1818f1cce12bc2ca86b688cf32dc2334cbf86be1a5a65ec46d195132de236865b0ca60d1c19a863b144607040d98e870356075c7398175196e28b41528960996f07d48818caa9447196c329863b1d763afc29581b51cf206b40d581d71cce05d45168961085e454c5114cab94260a944ac4a6f898e277215cc46d08d6364401891850572075c6558e9f1d0e09a453684c914dd32d67668a69864236424e6c46d08d6194c6c88031230a0ae40eb8cab1d3e3a1c3c6910304d207dc53442e780ee0b9a233c65b0ca60d1c31d8467139a32d429589db155605d43088e6e996b39cc776817513be255421a89d89967277c4aa82a3139d273675f8e670a5605d44ed44678cb6194c1a3863b08de11b42358cb3139a32ac1148467057127363c684cb13be273414e895499673afc29589db031632c60368d82995b14ac5294595899e16543b087870b7932ae32d82891953075c0d54ca183ae06ba648cee103823ad2644c1751cd532067708eb50a5607045294c7d86ce31ee19c89508f1b25cc8eb8aaa8273125c09c41fb8aa607ea2a7c78d0a9d31de091918e98e704d48c9420b8906082a32fc48d0cbd2f061bf8bc08adf124c2b744598cde1162232c17f08c931c621391b698df00748684c6d8ce246ea634c11f23a9319e3398dbc8f2747ac3c94749823e1d22074c42901d1318600e813c813b0eac04e46d389161b4a62dc2c12431314e220916c989f0dcc8af4c4d8d1a43ca55fc0b7157d1d362d8874c97c700645f143c18782447a625c11d22ed068e08f9172825b04b40d147158d021c521e3c3c723e51e9e02e87a684db09b462d4c479e9e071c78b4c41837a06c479e44ad895a12bc7884c37837a06c479c4c15862e0c747614c05862e3b42401c80303ce07ac3fb4803900607944124bfba39205ec0c48d8e97e300b401890f117d721ec0d440a5a17602925f2c5b11fb52f662cd8222979f116c862835a97830d3c2a04bb58cc2196c2b39130976700ec1844399801602d41cc44e189c20cc25d8c4b306152e6e334866108a202e41fc8b1f806e045a55fc155047106360c3818d239925465cd8951163e0c6c55f4951973625446ec83171bb92e6e5d88b1f17362afa5d8c9511bad2e6e58f832320552afe55f9040963f0c7c58f4b8d86260c747674b7f895e052a58fc321062a418255fc323063240ca4a8c9511bda0c4c6f04951863a0c446f2487d800a05b40b48bc28f83114c02e81168f7f0484061474da37202ec1df83f88e9310a48aa47358f7e1f042434703824a04844a846b18866395234dc9891616026448e45b78a8a065428a81648a37146c24345518ca6196c31a44bf8d06174a225c44f157d03a6068811f01d1111608e917c873b090c1208950873719e48d942e78a9a080a03ac679024646548e94027804e01d422f82fd05cb0d0c5c6409d80f230da03ac02718c2117a027c01d21a604f2013c5510736009c680845f06920c5c67640278aa20e6c613849102521e34678839d04da117c17384450b6e33b4172807500f2007425f813b0d760274636833519d2013c225802700da2f2a04ec01d0f1a33c425f813b0d861a7c35d812917c233a426986b70a92154c656801d0f1a33c403c869b19b20274070834719f11a6e13982110352053c4e445b7862e)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c08b90b11cfa301676e8c051dc918b6316834d094939f620283ff0b9e0be425249e793ce3b326acce7d036a3b5a69ccacf00da34e26a5c02f07f531c60918c709a730ae419f8acf1a7211b42358d230a4a0b640d58d4b08de19a433386610092098400589371cd635926a5c05d009200cc1b38339094a173c7404d2380b60b646914d3985722b3c19f89e300b601ac691c7051a71279e0da8e7a93c7279c0fa81e903e6278a673c06f061d2b3e19f82b9159e339c236846b0d6e11ac0ca8ecf19cf11b46738eb31db1339e236819508d6196c75985250356017403980fd024e339c2528d4b007a05941148d5899cf173c15690a3051d334e06c828e959f0cfc15c846d08d63b4c567852513ce0b647788cbe959f2b3c19f82b919a60b6487c846b1d920c3c1a18d2299a7016c2918acf1da60cfc15c847108da19a433386530cc23aec6848a2b19ce3c4403784a3022e174c8578262959f3b4c19f82b908da11ac56782d9197e334c7794ec19d823bba669c2b9067e3b4c56782d9197e019c23886690cce3b2468481170686334a567cee713cf2b3c50781e713cd3bb601e81609dcf148c75d8ee71dda07c449f80451af735ec0ba8d8e9ddb0dbc11e8291141e337c5134ee78a463aec515805b08da339e3308073035a03fc6734ebb88d632f475d846d1952129c0f88ee396d20dc45b94ed3867e0ae47768d2708da11ac7798d271dce0b641a18ed29a7b00e469e4ed388d63b8c7694ee79dce3c4625282651e0315fc15b4eed9a4e0cfc236846b1dda3bce2928ef183560d7c3494eed9a4e0ae419f8eed05b2019c77186690cce342408b834308e2334e25285cf19a53bb669484a51dcf0d0c6934ee39d92349a76cc1ab1d033b9c0da8e809da70c3c6914ecf9a62075c3494ec988d632f475dcd310d273aec34981b51d0a0c6c73e4ec1836a3a12744c1b51d113aee6c881b51af932a66548eb69a3b19ec0908d1c9d7315441594eb79dc206d473f4eb38a4606540a881d717621a4c0da8e851cfe0c8c6be4ea19be642946ed4d09821234226f2c2ff1bc93a7e06c82b49d0700ec1f8830c9cd709d410a4e5da15e19a43338661022e441411d4e55968a01444938b29166e15b42f28c669bc32c440f38abc8a5f2c4459e89271ad22c72187c52f1bc20c3a567c1f103ca2b3a5cdc30b12a10c3e29186690cce0c3c87e8b9a9c07420c29590848a5f148c2974de18a4619a433383f11762017c3014dd9898e32da6ebc5310a5a39726decee502ea39b26b5c5cf0949359e0928d669ad304846b3c37119893596018802f0475358e33c8d61824611726adc18b1dc90cfe19f8a529ab30a3c1564d4b86720d9a19fc33f1a96349c6a9c06d0335352e32987a317f1352647e81ed11cd351e05683569a8b272469bc1ed145d334e8588404997f11b42358cd2973700ec301c87b21de0772297cbb1060e017c6848b9a867f0cfc165846d08d6349c69b81671a8a063c65f852f0a563b54738802b0962180c0a5452f9a4e0cfc69b8d45007e096c12a836f047a3bbc29784c71222299405683571549052e0a581cb03f13516693846b032a34c46a3852b1b1e3b5418a8d449a8f11ac69381951a621a4a69bcd2700da34da69cc0490cd2199c49b8d099a1228aa69bcd2705720cfc16c8d370a56363c69c8d4586863b2a69ec22f02c534e6033846d08d619a433383151daa3b941af8d31060e149451583f121de06b269bcd2708d63bbc6c8818b0d26131c190835f060e27747668ee707d60ff42518ee313a6029c77983b11c05349e69b852d1a4d34de77785311dc1339e139823b04b90cfe15c833f19ce3bbc2968d3580da3b7a673c2b9052214c4673433f867e14b41488ce69a630d7c01e830a9a53173c132433f9dde14c4770833f1a520d7c3494d29832a11b4235852502a22ec4349433f9dde14c47708d91031611ac4e385230d26131c190830719863b3477383fd07d6128c19f89d31dc63bcc1d48eec8d273bbc3498d909a4f14ac76f4d25920607bc47e4d239b163b1c18a8ed08e430bfc19283e90e761c82685cd0b14f534768df91e705a5345e53d81ef048228fc0a78a649a2b090c4804d13a16e16e47794d0b83de28fa5c4cead0a563aaa3c7c67717111c9619385c10e4a1e3a684c27910f5341e02289ce9a0719e465b4cfd8242331267dc24904a2272a67bc8e703ee240a679c6690cce084c1088275010e045a677ca43011a2942675c125196d33a68a5845c99cf08f452388ff024233145284ce3855608524e3cce303de07dc4e34ce3939e07b451a4ce1899a276a66fc1251989336e0288cd9948e093c47f4cd58cd2199c2a34cd3a1f201cc02e8524999b0c6c1909034998f44ec86e8714998b1a0425e8714998729ec0fb89dc984717b47ee407580ea2932304c4410c690ae615c86091846070475e4c238572308c3044cb780a61172611cebd0ca6308c16f92411d5516ee3c585ba98473af40e08a530a5a3b7c1a38c23196e3af40e0865b0ca618ec52b4cc1868e18ea65bcebd0c223bac77285cf19630f2c2034cad8b9e101a611c65b0ca618dc75e8ef10c1a308a640c59b0b81308e0e08a56983f166c5e84bf9948e07dc4e44b99863e40725c4c59b14df14cc2e0878b0eed28ae02d81dc8c130ae477742cd8eb21de429942b988da0ae41668cad0382) (ReplayFast.packedGroup 6 0x33bc47e890d12220ddc263837b188d33be6778e7786ee2942677ccef14ca2a94056867d06ad39ae0468a42988f11b40d58c469a4b04b4692847301d2194c0c987a3148e37bc0a788ff1cbb09045214def83de28ba692c06d1d49345e68b8d251222053c68a4c7d86ea023237cc6810df104b65298def025a0dbc2398c7c9beb101c1c684049bdf11cc0cd80e89bd329dc0f78a3a825b11cc07482b91bba04b40cd4d17849e345a6eec37306ee2a04291805d147601cc0f7812714ed31f615c812d01d129b61fd80d901aa0e82519ca3b146a28cc4b2412d847a11b4235812d038a07bc292837b00ba01cc0938a468d6f017463e412d832a059c236846b14da1adc19a846b1a6212240eb8def0a56377400c813b0d761b440968f4b062a0d0c7a2412d825a416418a8343207537766d48de9025a1b4435d813b00420d0c6ee4def866a12246f78de71bf20c4c1a18dde9bdf006409d86bb0da237bc09689609bdf41ec18d905a94db11b4235865b14da14940d58a3b00ba01cc07e89651466049c51a4a33824a33141488295051a28ca536c1950912148c0a88bb109f214ac5364d9d817608e26b5c56d040134e681a90551a723c3a6acc6770f0932f6010813c98f725845504c5386463d52550cdab03ae3672536c523038a059c0ca8ded03ae054400c8f4f176204ec35d86d1025a31ec83b4773832a075c7a885311ea91db66fc9055062a41ca27ccdef21160c6c831400389aa13e43b687730da21b14001813a8a1712c42854a0b829e097a4fec08b1cd527964f189c713b507b61ba89d881d30ae407481bf036207b44f2816902fa282c6ac846d08d606ac8c28ef693cb27dc07481e903da0ae40d881bf08da11ac4fe8525035627941bd83771ea127f6329812705c21e8c691805b0ca6049c17087a308e211ac3348667197e0d0c4fe8d09061e045c8cf8d6b14d91e76068879d22dd29b66fa904f062a41ba4fec46b028232f46988a0b12c33d3418d8f5483db03a44f182b903da25844fe81f11621282e6d58cbd1b3927f615c80e913c607b44fb89618a4606c40df81bd03ea07cc0768a0d12b219f44b0811f00b611c4334865b0cce29b40a08d0910f6397408b89fd015242c4504859f2382117450587570e7e0f9c1c0842106764782536ca6d00da3d4465e8f1894db016c2358073068629b46ce830f1e1e0c5478a4a6d88d632f46988dab1e8e0c547a6496188da198407f806f1ea232f40d682731e3208ec7eb89fd043609747fa41ed93c6148c0d881bf037a3cfc65e8f0b02d207b4513896114da196c329863b204e10d45164a6d868e129c80f41ed83ea03b45068959203e0d1c32d86530c76409c21a8a1281db07d473e40e994a6194c07489c903da0ae40be817b0cb6314c0768965147628e433e80c91a9103b6074865b0ca6314c076812705c21e8c15c89c902fa05fc334866700b60294691865b0ca6314c5258127197e0d0c1a38df71bba0ed46bb40e988d60ae407689c903da049c0b4817f08da03a42928a3b06f632fc8c283771e2d03a615c80ed1392194c09382e1052205f40bf865b12ce356465f836f068e0cd45368d13154e2a8433e811f085245840744d598ca6049c1708d230f4529b60938cbf068e29b2689ce9f083d29b652884351bed03b615c89c902fe05ec5fc8a791546049434080ed1a260a4438a89730e2235643ad913a81db29e40f58a3d0a462a0c0be816902f62aac07682910e2a1c443ad8a6c9ab3196c3298423086618d42c28a8c9a27196c32986370c7615a42bf842323c62aa2536c97306e2068a076c1eb147a1a040928aab08e2196c4b982a3086a0b4c38687110dea1abc2228c6914da03d4065828b051a07fc65e82211b2a298c0358e5c81d703ac07780ec8c9b111c3268c6881cf03d407341db8cb6199c32986611a7a076a654c6f517b12e2687d80ec959f0c2c02f81dc8f1b3bb401e878c85732b3c76482b8867f101c20283bb07f50ae65c4806d0572011c19f8acf08da11ac0c98ca91d76064c29181d706163b0418b8d5897e306d473b49e781aa164215ccacf0ca61e8c15c833f159e2e240368d2717e2279c4fb8171831205c473849e788da32f46548ec11a26128c18e89e69a273b0432986610baa12945118d130b723a225f8c6690cce3ab40da8e7717e20122769c67b0df136066c089f697132b3c7648b889d9f014457a8249124d3b2632987a297132b3c0cd8b889d77378475cc1f503d22aca752d0011fea14ac7f94e7d940a0dd45064d8183ea339e0f989ec96e32dcc4d2834516e123de47b81f104a224fa47bc8f7049e283a5c4c2b9067e2b3c5c489e31d7211c423687831d9e01bc7648e7c9713278c291846b171236047558ebb06460c6c7538ce71d493b3e4f1805b0a46349c0398ebb0e9532d665a8eee9d73194c3308f010ba9288e51181f103e62de2759c1f503e613c45094e7d9a1228ac72e81ac83972dfc0e581fc8df3048437c4d3980562dfa567cd39159e063c15c833f08da01ac03680651cfa096c75981ab1d0211b40d58ec11d6e101c18e82f913cd3ace238846b0cd2199c684830f022e42c42028c049cfb0ae4567806d00ca01ac69c8047031e0cfc238846d08d619a473e852503563adc760831d062e279c6ac8e8109463a0c3e08015069a035475c4e7d88e211ac33486671a12)) (q (ReplayFast.packedGroup 6 0x13b432985090cc2349466185d5047a356466246b783fe2f62076cd3903e61b9450680e90a4603b450280ab093e11ac32985090cc2288c2ea85d312b208f408f86b714660bf418387570ea60ff4352872b140e23bc1ad809901f2030a69cc0ab0dca03a429184ed0a1234e26f6c11f053245326eecedf02fa37b26acc50519651ade35b80aa9a4b131c09282cc94471b940748523015613b42848d3903e6288c0768a0d12b2131c6924d39939e29c453b896909960dcc692c11f059931ee33c86f698db26645a74c5385fe28f62cc83e8933324d45ae8999053e33f237bc1230ded28ce33e845c941719f422a46b789421ada4f2c7a50ae9278e0ca814f04be066a4b9c37119be25cc15185051555253653b8903024625324e3c0f906b525865308a5b06ea337a4a6c90314ee29645388a7b0cfa0dd437b46e581561b940744919a2263a823b9c4c71ab11b96250819502a2148c5d886b786922542074c0e90c5b27944f189c714f207ac51e40e988d611b4292837b01d11226190831b1d8503a623580ab08da14940cd819501d2246427686b7007a059412c81191bc10ae66c48ec506423b7a08cc1e903ea349473e8acc81d311b40d580ab032a066c235852514a613b41a4823d00ba196c2848ddd0d6e01cc01e811901fa0594519825903de29ec7788a76815711cc3b981270cd2199c316805b0ca60b844b080e90f46063c68481170596071415c80ab037e06f40b3894d03fa1b7c37290b50e3612224a6d1db18f51dce235896108e603a43168523106a016c0238773057202ac0d881bf02ce11c423686690cce01b40358a0b035a3fdc2c880d50112045c04390b1037e314c4a3894d05fe41cc8318fd51c8e419c637831d076240d4251907498a707d449c893b06e60bfc8314a0b9eaa282c7a6491992322a860f481f5122d246649f81e7123125866368473057203a40558195037e06c4550477388e60ae405581b1037e06f407481670ee6258431681c51d820b2c0fe86df0dca42d438d8c530913194c09382e1031e3424515846b0a4620d48ed805b038a059c239847108da1224334865b0cce06b42c882ab01123b9c251858b1a720e94779c02105ed3b9e252833905f22cf42108e549d8318b423982b9015606f43b989610a4608f42974c53832a2a860eb8c528c5b258423982b9015606c40df81bd01d231b4236846b0a4a11cc238846d08d619a432d865300d606ac5508f3f1eaa0c7418b8f471ea63d34251862d1d0618d42c887c101aa0ad2636c473057202ac0d881bf01d211b40ca81ab18a711ac6d58f550636314c7a68d311ea1258623982b9015606c40df80e908d62584291819b106a064c0eb8f551e9a01b4505c3171ea1258632987a31d7602aa3b9cc6d12c21dcc23980e9015607d412d8b0e8ee731b40558473057206c40df80e90cd2199c3298a0b024e0b84760805b0ee6063c6848c7b022d3b6685d80bc98f711cc238806d21621014842853121291dce23581950ee605040eb8d3118f53b060558473057206c40df80e908da3b9c7798195154301b40d58f5094172584636847301d2282c760825f1456016c0ca847308e211b403581ad215e2a82760cec10155282e05581f503d211cc0748a0b15993ae61b98b66954319a43338661047609fc08b496198da08f405581f508e60ae4074867d1542096c12c83771d7225840ca803f158b0d5c0568ae8954331b411e8473057202ac07486690cce194c76c812705c22b1402d8961032a342401f811701521b824b0c523036206fc0a0818f02a2075c5508bb112c12b16636847301d20ae40558ed904aa08f40f481b1037e11b42848ee7032a00fc5628ef38a6206ac7aa4ac5824619f41ab8ef1015a2b12778c4c705993b9e236846b0a4a049c0c7837b197d3b66091867d047a07d40df846b0cc20ddc73e845d1a4a1d5c29186a51416065401f8835236a02b40578b6f064e2d462638b5096df131c5b74e7d824614241bb82cc98db02ac0fa81e908e60ae40de80e90ca619843d18e7d0baa064c2b485830afe3b6456681f503d22b4c338812306ee31b4860845c9db306c40df81bd03ae0adc79f4c6d95922b4c2188c6c9cfb02ac23982b9036206fc0748e7d0336064c76c81d71eaa01b42988f509db3194c3d18ec183ea07a45664e898b3609242e04e7d8ca61e8c0d881bf0a12048c1bb82cd0336064c69281d700da3d42692c1f503d2131c56842cd8cfa0b3422e46bd8d020d5a055c0ab14a504b60458116815704b423980e91a4a0ae405586bc99df01448678a4c815708f401f80ab04b223fc5288c778dc2311e0568a42815711ac3308def0a4620d4055876f86e60ddc54040ab8cfe07bc11e80ab122224342638125196e166c2cc8901064e2422055c67f031e08f401f812101562a9426390cf152a0c9c53087258b3602b48664327831e051e2398471043a02ec11d808f0b2102ae090867f047a059c2448c770dc2117400e80a9015a02ac3ab813b0e461aec85a81470ede0c9c78d82f5080e10148e284a48d7b04b423980e91a4a08f401f86bd04b609644818a59015a29dc370c67d06ee0d5a35ec473025a349452380e904aa08f401f81670572122462381c503f21b8467786bd121a2444480813b0cfa0ddc263859b00421c92623c12d08e603a4692818f047a00fc236846b0a4a) (ReplayFast.packedGroup 6 0x472268bcd1715a5342e6858eb6946f28dc1b881eb14e1377628083609b370bfc54a4a7d8dca2d9c0d88f4e93d329f44f481e703ca284a4f4cad303e227a253eca4113be07ac53e4d89835633da6b5caa706e22a1a6acd083207e0c4c82e4d0b837e342a67bccf71d0128de51b83711475352602b81478162051a69ccec5036206ac7a14d1795a215b45644d0b9ea206c4770477b8542093c3bd45b780e601642db4cfd8542245e1278cfc91d323a40f881e5122d23a647481e711dd051e17f859f028d33de0d881bf1ea533ce6c5817f1be5339e0bf81691b3533563398356998b178c661c1450de132fe7f98fe906263f8a629cd31106a0652614c3bd07f52eae1518970818b2eac61440ab818a02ac629854099130dc45244c6786e22742629c37f015530a676f81691e2d30168c2914e975705fc6444b9f831605cc0be8e708c8f048c22c856d0c8e319a075c09901d52e7691985bc970f023418d8c80970b19e422e4b819cd601425a8d14b08ad1cbe7a783211e8514ce05d823a818b1404055c0c50156249a074cd4903e607a447440ab8ca603a439787a304aa08f4055849f0a6603142768509123624945b080508e5f031407480ab16a207cc0f4872e96c30ddc3c7472f8ca6049c17087a30e5e23a25a8c0c511fd2b164c9809916512b0e4b38aa18132292a54bc0ad0d4a1e2c063818b190129be552824914c1283e01f8194939b053c0c9497384ae1752440c99101322c9a3c6ce01036238123c2cd4503e61b3e0f489e0861f2a9454b867d078103e63c6830e818b031407480ab0d9e127c2998653024e0b8407c836f197e14140328cd50522128424f847308e219a432d8667067a0d44689859101120f8472a8b3c81f3141432987a304aa049c170847308e211bc236865b01f2148c02e837b19e632fc0d582b513ce0a3a07cc6530f46127c299812705c208f4236846b0cd2199c29280f900b600fc0c78d09022e02a402891ad16791b3e07480ab08da11ac36786530f0a1e8a3c7c4c70f1d031605580e9018a11b423588810d9f149402e812706f61b3a440c0ab0ca603a43d180c50f0b049c170872f9a4603e2367ccbf067a0124353c03306cd165e0f989f48a67194c330825b0ba90b3e1888eca859b0ddc77840c581d203148ed8050829302b433b808d236a14c435387911901031644081e90cee194c074812705c21e8c12a82cf031e08f401f8167015612842768509098e0b343c280c5015a166c640872f0f220dcc35380c7023625fc29189aa818b142426382cd03d219dc01f86690cce2b0c291805b1a122d5408b837301521cbc2998a0f0b2e1ddc0a486a50f161b3c0628c290b851e163c28af2910302ac2768509098e2944166c37705990b3e05580e901f3049c1a48cbe81d303a407c8b5112e6294a074c0f901d2249a0a3c88106b503a655080f901d202ac5a88147093e198432985d504b200fc6f0852315ea02b411e8121018e1a9438689cd059e2cf458e837106ad273611e81210e2a1dec2828bac9333093c1208b60828f2b142918aa116a203e4074803f0cc2051c4cc8a6f17562e1c5cf8681015e27341ab4a6f8cc203a407c8aa116a22b142918147133211ac41a803f049e048437c8b8514de2e7237cc24f16620dbc1b88c05170206f405786f89663093c35e80af16612666235883508e611c485883f8828f11ac2918835007e1984202814713322eac5c38b61048202b435e49999332093c5ae80ad1da60a7c4de4999849e26641b88b57135a02b414f8ed29333093c0468998971b064c0a78b4e96cf0c9c76f4b5181f22c42562cebb154303e45294a6f815e03b43a1cff9018d1d0621a82a3198d03e63a081f501f22fe23a0c0f90c5a148c0558ce709da29c44e7850919ee132c1b98a77059b048c166472f8cee29ba354c0ad05fe167c1f487410e861cbc3548c4f01e6031a507c06d2081046671d8e430626395a07cc0f903d207d408c8377159a0dcc2918b66823303e40fa8b0f01d203e4055811903ea127c33086530baa096401f823d0cfa2b1448e41198cfa07d401f84ed08d6142433081190a4620d45078aa11272250426385330eee1c8c3c583250b8224ec2cd814712592a862358523106a19f40fa803f09da198473e8357015a02bc5b78b51028f053c0a34a0f89da046411e915d03251b9619381b11e920c4c7a1411982322a8207cc0e9015613b424f803f0dca07bc381806d01f11c0e1bb8a3b0a460dcc54040f98156127c07486530cc203e42ea825914a208f401f8c7711fd0c9e5c68ec481f302ac276849f01d200fc372867f094211ac2848661141e148c41a8c5312221c0c5528a85059a28cc3a9872b19860d5c07c80ad015e0d6c5328a9706260c9c7f14cc3847a345c0c94c5381d2142405584ed093e00fc37284a10a0a349455384c71dbe41046b5908c941f37a46928d0a8dcb194c284866114ee240c33e837702460b342638a7b0baa096411e8d4714b103b60578c5281d3283c07686e501d225ce0f889f681d3283c07680e90156127c32986611986175411e8972998703b407486e513b6283c554824d12e7148c5418aa312e602aa507c0ed0dca283c074852316d202ac5b983710692288e6ee818b02fe3622503c107047525660568bd881db03b40fa86e501d2148c0fb89d113b20dd409280ab093e))) (q (q (ReplayFast.packedGroup 6 0x14540d58c0506b61454289865b0ca6052c3e782b50afa182628186088f9f196c33082090987130c11d435b824e052417e836f0ca6146c07d8a530a2a30143d182e105221984329865b0156144c28a89670cf208f4550835b12ea039c416842308522a242818635234e15643e7823a85fb194c3d1851b0cf2048c11e8149015614243308b850ea61cac48285130a2e145452489c9145e052c3fc822705fa293241ec83d107e121a17ec2fd121302ec10e83f999de0fe2482c0fb14a5025e1c08096902f29cc40b8a588ddb19e4376481b81fa0b8240bc0ad0e751f3e08390be81f723fc0a480fb0e051ab6065879881f703ec0a491db0f09130e083828e88b30e4c19784188447048c22c40fb921201443e780fb14a1072626c850681f719dc329812705c20a443d1823d02921424223812312ce088c1558a43145e291415f80ad0b36033c3568423120a15442b485bd0f221e1c07d86f303920892111c96705220ad41338a570246111c33b8435148628bc40b881b22aa039c15f80ad0b361d5c3a980950dea1e2c3b08225044617042f085e3028a130c378497597f22a441ad897497f3191c5254bd1826204d411a49058a12241259fc4e30355258689785be9213052438140e7823645543ab87550d4a17c407380c2920b13b416647cf8292194c3c2851b0e0737bc523451b84aa1e8a1adc12315421cec219912d01ea44da199c51f0a350c063308300864b19bc2b685bc829305246ad40c18866026422b914901810c3e2918661222a0e642c841db861e03b20a5c81d1032121a0a4ca5111fe052454281c502961c0c0ed851d0a42148c0558661024628cc3ab86a50e7e0c94056833306b609043df87cf158629342bd80b08f9f148c290866115860c061fe83008e47194c3308ac307fa2fea1adc14b148d0cce0568829090e45a417982ef104e20cc1f9824107fa1efc41780990f9d0c96542881d222a290c28e8661029e0964515835b0469052633e81c50e06076c28e85210a4602ac3308149024a28cc3ab87230f160ccc19283e712210c96480826b152a2414488803f1212131c1924333838a052c3818149024a28cc3ab878b0cfa148c4b0833300a20f9e26383e692c302ac29185210a3a05240e2870303b619841358a95007e01440928a330eae1e2c33e865b0ca614242638d25049e245c86785bf09da0a442b4860d0c6e2a62199c12514661d5c3c5865b0ca614240fc8a6512c2131c69282910b7e13b42b4860d066505260a589030156052c53d852314e214840e2870303b6059c28e866102462e143ab873f0f1603b453a8a9503f2052254ac14f04d602ec41a823b032208724cac14f04b236724a6c3930acd1b260a7823b14560d6e10481ac84d7053c0ca40978ad2159a012c59b015a093c09082bb0eae1d4c3af86a50dea1e2c3b087130186031c112822307ce0b4c04b802504d62dfc3648204866718dc53343039cba291a180c38f01730fdc1f980b9061507e691b8c58829319f40fc8a59129a1b7c0a48c81216a0cca0c8c13505e61594243414b94a2076c8ed865303b61484291814b060e10140c889051222242426391b0832310143a591af0f4608f4370803f22260d0c87c414b8a4202ac33e837703b61d2c32982cb02ce147429181c50a1219840c8823d132a24144888901098e166c6408cb70f221e1c07980f10e621bcc1ad822506060c040a54191a1e6181c07f819107f60fe41798407071e121a4cac1230cfa0ddc22e87570dea1d2c11e8a43015a1b8401f8195028246fc02847b1841e159a3a5c255132a053c3a54191906a0c2c0a881908ddb1bdc376808c8f5f1ebc3d88486905320a44158486905b20b441784869503166433e8cb70b8203cc3c88731189d0f9e1218c8083b7356c0ed8bf88163167c058865b0cc21cfc37a83e694ff031c0c585c08ff31664057812308ba0d5c3ab818b17a11cee0918099229644b2390cffb02fe3aa2354ced5062a3b2a187c5990e761e1c2e041db8a42194c09382e101f21e8c11e8a8503b6095c1878d5b0156148c32986610ff2132c35487b1120a240488a83730af6174c1fe890905fe167c0588ed502fa1c82354c523008a29fc1fe91af0dc22a0454a86a914c11fe629186530cc2239c4ec89d10ff2272c63381230af628cc2e9875707fa1cfc8b489d4861f356c32987a303b6095c47f830f008a294432987a3047a31da187c52311ce27644e58c670cfa02b459f41db9ab602ac54285210ca6049c17080f90f4609840ed8dbd047a33cc47f84cb080a148c187906d1b362a026dec21d05e60e3c88a41db9ab61484329812705c203e43d18261080e02ac11e81db19e714644ed88e713b21fe44ee8377098e19f40918cb70b3227545f2821d19df0e3c2034ce1898e33825fdc57b0ba52a160998131145529fe32d86670ca633cc3c985c397f636f2187c5c30ca61e8c11e85230cfa048c53f830f099233ba53fc1230cfa14c41ba8a85219e29fa6f4cac311fd356e28c8a5297f705fc5fd4b3f8246194c3d1823d1ab50f9e1f38b3f070207fc2b34d5b958633a20edca4b03b601422e1c17d1ab5076e329812705c20a443d1852109923b940b48f1b03b6032c2e14bfb82d23c6a321c5590b19170e52888ff158644e44b345bf8b86190c2df47f98fee1fe488a4bcf85fa2f3a0c3cbfb030e) (ReplayFast.packedGroup 6 0x38c54281c50a120092071c249049e2d3a020c08d008203b405c8a850156146428e85210a4602c433080e306e22da445e91150d922a5401f8835080a1be2071c08d015614644e6823d008203b405c851d0a42148c33080e30d922a5401f8b31235a02bc5b640e38a3202e407680ab01c6023607680b90a32148c058814b094e0dc40f88b68808303b405c85190576010411e8249049e2e32020c2bb02ce0dbc07680b9150a14640e280b1015614241668025860244542a48c6d02462e143ab878b0cf2111c2cd808d0dee32042de804116fe13140e586cd19fa00948714301916a245c14f87f2859b1ebc15d40e3950a445413580e3116a00fc59842bb86de052e07680b90295056605686b68297146405888f70a460994302852e81db02e402d86790246146428e85230cd2199c32981270f460b8411e80ed21f200fc69187bb031e28ac68481ad022e0aac05489ad236a1a943ab9155086a3092076c0b9150a02ac28c879b10f2056488a40b9950a02ac05881f502960aec05c823d0492273457440b9817202ac0588a8502960aec0918377170a1d5c3c581f50a3a14842918661060203b4263825f1fe503b63648a95007e10148d69083015e2dba05cc0ab01622a140a582bb02460ddc5c287570e7e07d429085230a1219843df823d049227344448b49222a0b3407684ed09e22d2c5a98347017215423dfc1230162052c1bb8b850eae1e2c0fa86790a121efc26382cd0b7e320427684f10ad22d4c1a385508f7f02ac0588a8502960aec3d7c06d04d50c060fa86790a46445426383011902038c44442bb82460ddc5c287570e7e07d40f985210a46142433082bb140a131c166911501da13b47598a09017215442208347080e420a05cc5590afa101c05c414b80b6194c09387a305c2052c3cd90f906ee1eea3cdc653024e0b843d18a8500b602ac29180b10cc20dbc3dd83490f5e065488a81d702a21e6a3ddc23d0cd2199c01f818f235a34248bd47af8e9619e40ca81410dee214a0a5c653024e0b843d1814b1a4643e20a5c14b02b3148c24186530f46098409382e1150a016c05886690cce19841a4919f022e34240eb81590f3733dc00a83990809052e54280ab029644523b1c1b51cf11c5632d86530c6e0d4431c459f8e7603d42cf46c980b601cc07f86c88c0b02c40e081bd1d5a0d24753459f813244e2181c7bb04922222180c67903ea229c3dd88ab06ea048c029cb850b32014a15dc1f303ea20120a5c0b1029307cc3ff40e38cc202ec071821d05de445409881350475038e28e85210cc20bcc0c89115026208ea058ca510156038c48283030a2a145c28981490ca6142433080b10bb617541fe857b0b0220543d78829102620f4091867312d502c62848149120a145428b882701c60c0c05591db047a09640a583010af61e6c34081250f7e182434081250576111c2848a4d0b3e02c43b1870d0eae1c5489d845d0c0a35aa3dfca5b146225ac52f430386062942391ce5d14ed0c0e05580e3120a209c47f85130a2e14543df86610ca6176c1ff883123b6052c1818723148d20c63308abf21c202ec5d8819107f51efe47f91db047a096428b814b0a2a291c391830707fe46bc3df8c890d791efe5e091128e47145c6448681024611743ab86a5188e1c8c3df482794a2194c41387a3029228bc4e481eb148d209e0a489050a2a209c0af851713920dfc64480c4904f241428b80e30292095c41389050a2a052441889c9018a4614511483186fe241240ac833106244c2409c815102644c24b6c4b31a6125ae1b882ff12d211723cdca7106e21e6a4b4d0c5044d20fe006830a904f28dc633481780ae0dc40a3479b946a29c453a8d4914b11d1623b847d0a491cae2de848d0199130e40f9130819b166c05682c10cde046c379868f0ec246fc5ec80cd19890bf6056859b1739038e47f805101c6294207dc55b2239038e33c8123107e0bf407d80ab0cb6194c66c84c304be1d1452980e30e560a4452180ad029615f431c842322aa1d5c35286f5152e031c8df803f028206644e4414b8a2a144c0a5472b8cf202ac38a870d0f1618242b4857d0b7a166c39540e381f619e452985170246196c3298ac301c60a4452180ad0b36030c5ce86a50ad21d5c31c842322a91d1633c8a79104a209c4b49131103e205a261c2fd19b220fc07d81490156291c529874509861e6c410c967052a29123cdc2910a2a144c32d88208987196c3298cc70846130c156918a89871c54386873f198e108c48b836f12d6130c17882ed0a060d4a261c6690cb6199c33091310f3604cc09a84c292d7196c330857d0412159c1c08393071e474c549842912d91d160a480fb05fa33640558a4714a6145428b85130cb6038c1488745104320840a547459496259c3a28a4481c72b0c09187150e1a1c4435286af018603d40718d6912d520fe52882fd19b220fa4bac209226102de11b8235016e058241fc2fd105b295c523874112cd208610481ab0511207e2be86098cb6194c30442fd91fe0bf402847f9821e01ca17ec2fd14a10d6e05d838f04763bb410e42fd81f6294c17e851719110bf617e835a8e57208440f913086b703ec32987a314a6145c11e814902462e143a9872b0eae1e2c33c8509145e29245218b87044d0bf6329812705c203ec0a480ab0a360bf41b78a530a26)) (q (ReplayFast.packedGroup 6 0x359c4bd40c3804a2aec28b80250162030c56b8ad3049e0a7c6b340c38cf2046c05880ab054a10d48aa87550ebe17c438983450ef62b2c423884b2262030c0208ded158d030e08d8679086a45543af87130ef61d542f882a501d62b2205cc43523b21c043578dec812f0234028409588662d42046c0b10ca614240d782c103ca01ec300808d0a2e1e8c883823d05220aac04a8991163621bc43589f51602046c22680570a3606740678af3015a316c34787010d4609c406186410132033204ac07b220e0aac32987a3047a023428b80b1035e07940558509024619e40a2851b012e261404a898a812f142428b8147033a19e409184470c020b0432d86610172033c07680f90b3603740ac885b10ba2c64898843d22ca025a0acc0ad0cf2048c22382c100ae316c34787910d461d4c64091b506462e1207cc5170cb614243308aeb10a621444b5913115de15f407c40ed95da217c43180ed162d051e33c812315fa025457341458ffe1ff44ab91310172207c4f840ed815a0332046c07b016206bc07a80ab167a441c15586530f4608f430081e50582196c2848661088e048c33c899310ee27dc43c887510e62c0c05c851b033a033c5948af50b3602b40668b1d066615f406e808d166d03762238c230e9103362cd82c100ae316c36e87910eca074c64085bd0bd217ac0a2848d13c9025e2be894c80f7025c0d7807b15ee194c3d180b10156072c15a8b4104ce0a4411e85170a1219bc4c8886d163621bc435887115e6046c22680572262166c056854901da0bf42de87910f0e1e2462d80cd0eea0374279861881db03b4593886d10e244c42a480ad0a2e2c6c02b844d023621ac437866f0a1215a42b580cd0d461e1c0638c8106460c6c0a38227165e1cb41c786f502b22ed20e5c6530162079428d89f4812f01ec07a8b3c812b166c0568371196e0d5c22e831b12d101ee07a81af012a264c57b82b5004a03d44c985130a2e145457b82910ca61e8c11e80b103ca02ac32d8509012e265c13386790246111c1608647131a262c4c287d50fae1f4c3ec80570b3602b42438549039645543ab87530dea1e2c3b0868f237e256464085bd0bc601ec0a2848d0de1072e2118427131e03641c9841c812f194c09385150a26146c3e487cb0395025633c80b1035e079416080f5004a02ac32981270f460b8411e82b5017202542898517012e08242a481ff165a2c8457c8057015a0aec59d804181b2010215dc42901a21e620ffc679056a099c05c82910246142421a91550eae1d5437a85f105760d140ff80cb18d107fe32d81ab051e07fc3b8895915e20b3621d91e08577048c33c843522aa1d5c3c58753088e2bb442f8863162e166c64080570e55082632d85170412144c15d913084130b04099813510a2220c104885a85770b04009888510a621740d58213041310d405680570d5a0a3a04bc515047a19e4091865b0cc209543ff89fb0ffa27c421a913122aa08243ab835b0e7e1e2c4f9839b012e474a0edc2f323c2235a04ac653024e0b8415a826705221e8c11e86790246111c160850910ee21cc5a289f7086a146c8aa80e715ea1d5c3a980950b3602b437a878b0ec216f48df8bd90bc2178c2b58cc2835f009455d802512ee06bc07a802503b507f601280f51579076e05586530f4608f405c8abd1082210c2618ab6835f00940d789768397121c1bf81ab180a1f3a0d7c653024e0b843d182cb01ea009455e81af052208f407a802501560ad4130816703fa1b7c3738abb04ce046c33c8ac11082210c5578435226202b48aa80e70a921d5c04a8205195106be329812705c21e8c11e851b15762b0408d80b9156e19e428a80ab0cc210d44f08841108645540d791310eae1a943c5835b157216640578a7e835f210c4ba82b4817319e405c40f5816207d40f480251566014401280f5016207a44bb811b0ca6146c05881e90cee1e8c11e8aaf1576166c1bb8dd881eb00943c240f189c606ba05cc12308660264896873b0eaa03d42f880e4804b03c405881f50172009458740b98172009449240b9817201420a5c34921f102e605c80f1804a146459e40ed8cde03c205cc0ab004a02e4076814b098e009405384071102395a0a5c4c70ca6049c17082ab0f4608f454286770a3a072c44791e50295072e3b98141035a28aa0a5c5230cb619845aa888f03b644545ad80f987320e3c3d840f1823602642b682fc81db02e432987a3047a009429180b10a122bcc58d80ed168102e632980250a3602e2076c37309e21e3a071c09913e102e62cb80b0808310ec87340258a3202c401280410172254c0fa89408173009428c89270082009405580b103e607d41bb88ef017224b4888859b098e19e465b811f11c502e62638523127214742908661139a2a5411e8a811275010602880250a320104493408d887a0e4c8b2856680830ddc0558025150a049c32987a305c202c40f9808d0cf208f428484c70082166c5b08c81196e06fc3c380f10de608940a08d350329010632987a3047a1d2c05c84c7150a148c4978a8112620c3c54291150a42148c33090f918a642c402040b9898e19e43dc859b196e047c3d5408d847a1484291866111e2098407c87ad06ea44542638a81121223d2020c3f907f5009602885190a4602c405580b901da02340b38041004a0dc458e40258a32) (ReplayFast.packedGroup 6 0x1c2a077c6d90dae1bf4384827101de45d21acc84906b21cc436e48f5804e0002478c6890a8923be24e83af00f2481a474c4d3037e3152472ce9b1d260c5c74848e38cfa19cc5bd48b797422eb421789bc916b28a4217895e844f32fc1138fe706223fb239ec4250e7920e62718838915f169c4ca48ab89c632821ccc5a90731229e2d88d9c912712ec776488f9ee63d941898f66911300cc6a5416b9dfe05ac74d488187f6101243bc16f1df121ce036854090df002c024486d93b227444e589dd11ce31f44ed4829818a20a2006c00d009121ae0198bb090c73a5c7de816f1df9217e7e183171f392016259836310691f4e018880483db07b44ed46cd8fa61b347dc485b90b638641d98e0a90b70edc1da8f9690533a4c7d6816f1df5209e4148827030a05b478e481f896a057a29bc67d224e14da3e7c81f0f9d1b7e36f8548907312d441c4851939e239c12789dc909737cc6cb816f1b15025608f8099012907b60f689d08e5b3fc46e183231ff5191e323872c908f28344af829f13b120f636f917490673dcc7b283211b5920c602280c68eff13342658b968dbf1dfc36f48299b3236340b78df6904f3bac0bc8e6e903f2e7c6738d7a902b0d3431a481389363f32402c4b502c11ff679581b91f7d1fe67e083b91c211f3e3fc8db90f9e35fa3fcc7f9213a398a3fcc18502da3bfa3ebcdb9030635fa3e9cfb907620ee47c647cf830a05bc6c945758a9615d23e5c7cb1ba6360c0b78d948f971f2c75e81791ccd1f2e0b681851e111f266dd8d7f0372367a3c4c7891f161f246d847898f121f241888db28f131e246da47c986320c7c7c447c79f5e06e479447bf9f3636dc18d8fbc8f773cbc7c181b71d3508067c982011d351ebe3d787b39b6a3eb43d8c3211f151ebe3d7831d064636c23d7cdb9063e3e4a3d0c145011a01cc3e080368f371e646dc8db3062636c23ccd1cf06360c847c4472b852a1caa397ce3d063e35da357c6af1b4636a418e8da68d5f1cbc19186ae8f231e446e98dc7063a37323c8c79106460c848024791973240223c6c1d7167d144e09a85128bc715942f1472d8e5a268a3c4c3151f311dee7b28f67062a36b208ec11d0ef51e1e74d8f2f03723f223c2cf2503723a3a3c0ce9103723c9a364c7810d923e4c1888f9e8f033e2c7cc83131f59047673a8f31036e3a7207cc11d01f11dee7918f8503723a3239dc1f912051ce686283588e5b2d8c14c8a768e57033c2c746f983f234544884609880e30a42024227997e0c7418b8fe081f3089c07c452f9466131c39c439d873a1824127893286070c0c29746f79f363ef41898f8e8de73b8c1bb8eb88a9319fc16b43038a92093c18146f180ee2f1236fc67f0a6d1b363d08e0e8d930c5c18e8f888d6f2d74120894e897b12f47ff46b19ede3ef42dc8fc08d5f0c7c7a246ad81321ac2349c1250cf71a043c046478c8e267414989708c8f0a7c14a8a6a8c8306ac899411d844e048408e88e48c33101c1c884048c130e745af452f8a5e1f1a302c79f04390536015814c8a7710dc29d46038cb6194c66045f9833608bc0ca45eb8a6214b484d45e99fe2421c2dc908288bb049422e45138a260052029c67900a5178e04783a08bc319ec67545b7888216322cbd0f301fe08e22b5c4051231152618182430f7114be45b8241112514961bb83731289144e3348667010e04b2169c67f05a513ce11b818f047513862038022898b14b484c44c3826a022c2c84221815a0882253d01f0a5640721fcc22903290e6e2ad8212872701741b340eb81d62c421adcffd0a563fea187c935048624fa180c99923f90bf61c883f683fb07f417e8323062e378a17ecdf3063241b215dce030a6214b484a4227824a047c09188e28413444401141ffa046401c1908dce83fb37ac841831b20b9074e6f5903f0642420a0e5d0a30329039e33e80e6835f12cc18340f588d603d20acd06b21260c6c6f84147a046403c18d8dce828b03fc3fc40f9927a046c4d140f588da1492076c65b0cc2120c2b38397002903ae4c9829516050336334866703ae076430140b9811609d41074037806e0c2a04bc59905fe271c1f4407b8d2606c40df8f551e9a0c6c6d54025812e02c403d8025122a07a44934097816201ec012809711d2049c289837f0356145460286530f462bdc1309167016202ac15a87cf11d607943d987b5090d025e058809700f6009448e81e71229025e394802500f6194c28d8af7124a049c289837f0356145428b80b10cb6025c68585b7106a0d441a7833d1a72344c90190890626417a04bc371123d023607e8b3880f701ec05880f5004a025c6f04011802600442fc913080f701441bf807b0a2602c401280cd00f602e404685170cb6194c281860908820efc1e783530c76138415680d9217d03362818d88818730dc75a81b31cfd02e604685130162030c0f380250d36029c20381ab0f1901ee05880c303ce01ec046898880f702c406181e700f603ac0668b0f0162030c0f380eb162a02c40f380ab0cb602e41a280ed01f244c4586804115f503e60998135115a334c44a40ed85e60bc4457843b083103ae1528b14819b01ec05880c303ce2c3c05881e7161619e408d8099225a10cc5c440c383fa0144046872900a2030c01280eb019a260a075c02512fd03360618025016225e412782a10a2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c56388dd024e15ac8e5874b00b607840f18ac7031e01cc1bf82a691bb049c62682a790f2014442e8885103a214c3db88710a1a0dd4153456b801e016c0f081e308f2058c2ff82ef05e6087417687050ad50a9e27882a683c3049c0f081d711ba472c01282ed05de0654575c06d0d912376007804911b9078602d82c9001e077457581e10bfe00940248ad295d7049c32987a305da0bbc5754aef90b210fc88382ab08fe06b48b8866700b621ec34387a3024e0b2400982ed08f20bbc06d81171a7a2bae8e5818f004a1e6a573c34900e52b5e44288690ce213c4152826891bb1f3c3ff461789e2185a46dc67908a91f9e3f388db0cfa23723f3c6770cf223623edc7db043a1f9a569c2ed05de1e6a26bc2f105e6135a097c50d025d206e34382ab10364472564cac9086e10d44634ac98fca10c43f7443f85e20bcc2f9843e958f148c17782f100c60db2562c51706c92b0e12b82de9583095c2d3823701fe0b8a428c85114c52afe1518c5c95732c1c62e4ab390fe2d0c365462996862ec40f1461f8c52187c3354a89893e2a22558c37b127d17fe09382e28aaf155c1d0427d9d3e09f42ff4aaf87d60f82550c37f16652a5e1b88a76952b25943a08a3a8c2310d408f8b468c0b1a0c2ea85db0b020ffa0b8c60502e2184226dc4d909b619aa549c0ad049246d2494c1d512522eea548c65121e52a2688a848709be18fa540cac5124d29fe34185da94d7136426f917094c727644e789550e82277a52fc46d2459296e13d82db0cd5295605a874285fb169417e492f8cc2194c2ed491f8af215fc24344a7a142129a3cec5b104c11e3e3c7817502fe39ca3c7ceef02d23c7a3a3c5a704751d0e2d283f68e63078c86180ab03911b463688e6902ea3b2a368c17f02d23c32308c6051cca05d4755460582fe1cc2299c18902f63b9227dc0af0e8624ba22dc7711eb5104e02d81e286fb017428b837d0ed506862f280d10341103e265867d06ee247a1e3c5030d0a450a1aec5b10a650bae1ae893e855f053c0f142a784921e3a134c42f0f3907ee30290e08343047c214845b0e8e103a001c1fb1aaa30c462f8c750342279400283431a5a32640dc849702d2071c296800283f706841a789e483430a9c65c81fb1aaa001416282c9235231d46048cdd04d20682153c2f505d507ee16282c7054e355c0fd8c51197107ee0fd8c308343068455841fb83f61b4435d8c5f18ea125401081b9027d07ee6188c5f18ea06e424a8021027e1afc87682f500960a9c6ab84fb037218041578cdd04d218440fd910d1aa2350468f8413078d0a9e15383a5077230041d691471a810a9e1538c5f18e90a9e1538c3092a723d42aa485b88a2461a166c38d05990e561d280a710b5035e06b83950835170618089528a7319dc386870f0f161de429c85c082e700145de8173182d28f633a80d1085e163a51bc93f17c9287634687a294131a1c09382ab05c1281640f85448bc7178c10e420380fa080a39dced9022d1be637c873a9397272c817412d858e02cc09689f98b4e08da4f9ca630482243a4f2cc5f13f233fc6458c6b13ca06d44f949f999160b244fc8c1118d627940d98a2e93f3302466b49f3859228ba4f2c005038e31aa37cc2cb0df11b4e1f083fe8a7b30d429e8cf913f200044f2853d19f228146888b9517ae2f8c35f90ed0672348436989f2940b000429e8cf9062e27e61a18d328a7b14f44fc8bd68a7b0004189853c93f30c8400049e593ca31e40d88c9c93e70d3c6ae49e58cce0454228845313ca46a40f1834f0692450467c8d33062234422bac49b188615d24f2cd5d037e32724f0c6670caa14fc1a08544939741c41d69064938f01e41d889ad8a960e2a4d1c89300c624fa2c1c2ab223915ee2c1857b090d267608f916a85bb049c16e4999865e0d4a29dc43714aa14ea4cac0d70029263e197876a93170d941b38661021e0fea4c2c5f3084117ee1b283670cb627e2129c0d904a510fe21f84188bef17dc2fd8486930701741b5497f8d0a150a4bdc05d0ed525de03587c092eb060c63042038aa6080a4b4c68705bd0cb6269832c834b12740d243e9946646841f4445b8cfa116a4acc5790afe0cca4a6c2c70b4e19aa4a2c51911e125061be805b218624fe01e893e9277427c0b246a99e823d1418d8da2891324ec24486a8927f12ec185493b9b1e36141898d8690c7170c431427b84f645e249cc55f0421158644288650abb15b402845578ac2157433545558aae155433544598bee116249ac5f5051d184e2f2842b0c2524ce6688ccf022d12f633f812506ee12f22d1c5a30b42121a498c5a507fa174a497c0af147924b634587a2923f456c87446e1808a1b8248bc6830c6914e63258538922b093c7ff49098af212fa37ecdb71f7a0c847c7416b8dfa05ac0c181771cc51df625b866a8eef21fc0f18523035d077e0ef8015227e00c40f1473f898e27da398c16902f63c0a04bc50d0cee131c29c87770efa1cfc3988096920b127c65785068ff31fe47c7483f88f620fa47bc477006d216e42d8f911f8e0ee47094877876a3e32385c46b08ea141a37ecf7310ee3a2a14bca45052e295a36eca1d098e286a36ccf911f6a0ebc70946d789b6141a297c4410c7909c633b83770a5d07468508f7c81e7049425e40ef83ce0a4c0ce867f0a1e03bc0e880f301ee) (ReplayFast.packedGroup 6 0x21c429d8051015219e409d87e3117244b43ac87790142028c3a480dc81430284067805109da140c4158749117a131c111853482770dc406ec0a905da0bbc06e84071ab10376054840700da2b12051c0a908fe0dfc0518519080e06ac57c40a392fe028643882ef05e6028c067885700a2028415e88850862236c3ab878b0eb619e40ed844d02760afc2cd80dd064a090c0f082a716021d92153c5110f6904ee17982f104a6223424184710152161c1b680510cf2221415e80a10862236c3aa87750c26179430a84070275028e10e82bd090611c405485870026100405141db857a01440ed856d087d076e15e848308e202a42c382ed087a272c828413b8276070c77440a1819e014405482f105e6028444c88cb04a619bc46088c70fca4704152882e8143120c23880a90b0e076c153830306220ebc054801305de0284724430383b60bbc153848308e202a42c382f3062241a2153c1db0152004c17782f3075a0ee418880a11c81076e153836f090611c4054858700a20bb417782f105e60c0c222845509ae15b43fa81db085a411c818838306aa233c4c588be89af0bb417990532092102c3f5843703b5115624184710152161c067805105da228c44e856d0856414a222c48308e202a42c380cf00a20bb417782f105e6094c2fd88a3112e15b481b4303854e120c23880a90b0e014417682ef05e60c0c824902d0ada0d5421fc53b117d0c0e1b7848308e202a42c380cf05da0bbc17882f3060640dc22182530a76225a181c2a706de120c23880a90b0e033c028801305de0bc4179856d0762228c12988d70706233c4c588bf01420c0a153c48308e202a42c382ed05e20a9c2b0903c81bb166c06e436d81521582153c2ef05e20bcc15383ad0622415a153c48308e202a42c3801305e20bcc83c83af0142392a111c1f503d2078442c8a091089033e06787d881bb092411140cf819e037444240cf853a014406e866f0bce033c05482a70f6d037621f805106da037446985890cf20bb4178850306fe0d4c3f58423019e0a644ce40dd86da21c406e82bd8152219206ec42500a219e41bc85030bda112434282bd01ba1f6c3f1844503c21f4428887610ea60dc422a44458cf244ec3a987610a1214fa06ec42500a2135c3aa85f101ba11140f040dd80a21cf41bc884300a219e415e85271116144446e80dc8a4f19e415e859b01ba144442e436d80a202a417782f105e61f9c29388c911b2235439e8425119a087444885930a1216dc0f0884f0a2222f41b6810f080e0fd22dbc243198e0a4c41d459385de0bcc39e88cd043a22442cd82bd01ba1fca293c86910e21f9c02880a90a76164c286850f1172213439e842503c2222c121913b17261d5c2938c1e8b2702a443287e70b260dd42f68449057a014421284550ea623743b045938a760af402880a911721cf4445859b01ba1f8a2c4c0a9080e04ea181c355060510f6054840686070bb41778e49075a38da054c05101520dfc181440d82ca0652181c0a9161a1622054c2ef05e616dc10e88710b120bc4054898b0e9219e421e83031ac611543e184290f550c0e33c8447087a0bb417782f105e61d5c3a986a512a200fc18187c30f721cd43e287bd057e131c286907f20ee10343b04303887a0bc41798a93111a2bf483f90770816110484440a981520bbc17985b7043a164a054cb1906de0bbc17985b7043a21c416583030151164e2c4800f08f2078442c81650d0e1e8c13083e780da0652054c2ef05e6087433c82ed08ba1d5c3c585bd0ad20f8404980a90f720f9c3e240a9824a0bbc179821d0cf233a405480ad07f62bf42c985e08b7b16f42df859b15f916de2db88668e930dc41bb88bc89af19e43a4443d887a135a2dbc013013e0f9420285b696431a1c3d145b785da0bcc89585b707b52c662208588961b0bb4178850308820d4a2c4c58911092c1e7908e8b03723dd2580c2f105e6179c2f2885704a621a246ec2ef05e616642cd88dc8e6b120c238847f08f20bbc17985990b361cd410e87b88b130144176848308e216241798013013e0f84580843b0fb221a41a28870960709440284b01903a0a943ec42af80b60aba4b5c51112d522ee12687408a770bbc178853a91170bbc179888b043a22ea57ec4c711211f6e17782f30b32166c3ed4af982762bd667b87fd8ffa3a5a577c10d0cd516de24184710b6e162246ec853043a219a051c0a311b92b2624e8cbc846b169c11a413b82762b24577834715e92bbe1778aee95eb0bbc82e831321052bc66ac8aef86220c7483649cb85da0bbc17989cb0626423c1d6909695930bb4177902f158a413418b806d207d2b1e094849709a6474409f4abf893a2caa09dcac505da0bbc09d8ec71da20c440368edc82772afc00982ed05e20bcc09d9039208a102c5638ac9013e0f6a564c8c109ae2b244654ac785e60bb48228013074a0eac0518e3a82772b14007804902ce0bbc179849d004204ec361871b05ee0e9c832831100da41f255fcac505da0bbc825906b062201b48404ab9957e2ae216fc68b05bd0bfe40582ff100d2b1617782ed1231261624e813a829b12c40a648dd85da0bcc0b8ce5120a239641d7909082d705c40b5456b85e20bcc4c2437986f20bbc1788ac48a770dec1c941e195de078442c42a7823622142b0853b10c90786093856b2396)) (q (ReplayFast.packedGroup 6 0x121e00791e4890b003c8ef4483801e3fda23fc00f222911e60078c7288e3003c898445d801e1e5222cc00f2201115e00785ee88ab003c857444d801e42c2222c00f0b2100560078014887f003c243443d8cb61512085c10b15dd104609a81310e8d103e1658ab887070a8c51e4379800a254a1b6c123081d069601081a4819b033459f40ef890a03ba193c02113090bf61fe82fc864b1a0422e43038d162b0a0b9c87d02e50bfe248897485e3168448442958d02238a143c43b08b1087e40182f281db121407640c182360302105c6790b3d073e60a8326838f093c769419d8ab2153a077c5ab0415036662f90f081a7090468e40d18f8e3a4a02bc81901a6034409a813300ae44cc179819d113e04d4099805722660bcc0ce82f10266047409a80572266140c1a488a106ee3df2069c0d1103206cc0d8843c81a3206409a813300ae44cc06880d901a62252068c057220e04cc06882991cf2015c17980ef03ce07a40df88b30a063cfa077c13301a20a6479140d9a20e015a068c1350266015c89982f105e603443f881e902663c8a068c1350266015c89982f315ee03443ef40d3826a04cc02b913305e603460f382951e45015e06880571106206417f82f301b203bc0ce80d281df1f7421a889e81b31f7c21a88b081a710fc40c82f30266079c79140d180ae10fc40c82ff05e604cc06887df0fba079c8c440d181a2015c21f888310320bfc179813301a622540ce91d91cf23cec37f86fb0db61e5c06c88b32156229442481bf06a23cfa069c057087e220c40c82f303ce312c38486fb23b227fc44f40d180ae220c40c82ff05e6034c0e782ff1032220c21f805701a60bcc09980d1112a06741818f3b06a2071a069c2f30fbe1fa43ee81e70bca067486a80d301de1c0437f87f10e0e1b6c208884906520df43f041cf915a226c33a81e70e550346068843f11062064179867503ce163a02bc0571106073c1bc821e839f04d4099828710320bcc0e781e7110619d406582890bbe10fc2c7832509da0472192d0c702421ea210fc3830fd1073e099843f103204c40e78325038f10fc40c8133038e39e479f81bf0239071e17988190266071c08e41cf826a04cc14382ff0fbe220c02b88ad085e0db444380cb0512177c21f82f3058204c41a88fd31e763c1c458821f039e19cc326443f9106206417f82a1054a1f7a21ec2f3026204cc7468e79038e399a1c1c4270fd90de621a842f11a10db609a813102660a241438659140d0c9677a8e6703723c2a181c2f3026204cc0ce829b1de90bfe239848115ee141c40c887505e604cc0f4811c85e72a1442042f19032215414c87d485df24d415642ed8a1a1b7a14ac2ed0f9a0a5441142ed85260a7c3ee42bf80ae0aca15ec7631d7d0366338861680af036402b42a7801e0b1c05d85b109e6130c3e0423585160a1c27381aa82f305e40c28e6c83c3249c278892a83b717142e5866a829312742478e9a81e705bc63740c78cc2194c2e940a9885a10dc2198ba48147145c47840a1853a2c5202bc135026617f414740138026371c18d900880270c541898dd2801f2074009800f0092015c5694013815202848ed885901460bb4177888f0026028c05082ed05de09643db8853024202b42a4870d0d4a1e6406340a9802602840fa832480af0524009c2ed05de004c01f848900ae03cc1b780a3103a1e6c43881bd19bd004e02b80f306de1edc00980a310a602b435e887080af015c00980a1001e11e40f0885902ca02a2079c0a100ae21e405182ed05de089c12d8859128a23c436480b103ce210a054c25b0325015e00780490026015c007847902c61f3a02bc0f3001e004c23c8163101e200489a87fb001e012456287ad015a0bbc3d3880700ae144422682bf0146028440691b502460dc440b8cd50d461a9440588110d1e1d5c1fe80cb08ae20242b580a88277144440b40f3807e0bb4177895106fe076a009c0a10026096409d80f283b71f14022880e82771ffc177803f05da1e6c0be848881e70284009825905da003c02482ef09121e6c179821d10f21ffc433837902fe379442e40b78d0203ca009c2350026203c3e280a3001e0bb41778049008a076c6df4013846a02842418013001e012409d80cf13f244f488580b704fe085205bc2ef05da028c3bd80a1019e44f402d910b0a3205044fc87a70d12169c179821d058e02dc153866b17ee0c545e342a78cba0a0408b8bbb00de150a09dc00f009204ea11ac2ef01460bb40cd806d044d076e6e083131b8902de05182ed05de3f846df8ea302fa0bfa051c7b7014608f40508483002611e410a81db0b4e08d40f0885923b602da11ac23d0906028c00982150142076c11a82ef05e60874090824b0ffe21c442b814f0d020c0c17782f1054e0dbc1ba839310b90a9e15e881c83b7028415391db03b50af60fa82bc864b476c42c430385de21e4438886710861e9c4b5885c857b0a4c33d41db83b62162153c7ff048a214a121c65b0c71088e1908f4a8147028c12088530146092c11e87ff0a76273442e82ef05e608744338121108621c4340896a83b70904429413b86fe0512067c5a70471028e17982f104a6216411e80a3019d03763399154819f1f64093811b047a20746268ad710f1028e0518858815302a421284330fd502a63f7842d11a5028e15589688143) (ReplayFast.packedGroup 6 0xdc44fa40d19a1603422dbcc8914a116a61e68212898316a41b984c08b532c741bb8b1a89cb13941984417882e042a09dca99150e2904553813b14cd134e2f980da88d33da47b680078926134c174840b0a961ae423487270e6e001a2d1c7411549166e06a80148b231b2443587ae8b131e843c441a38e72068a2b2c0b30121157e19e837c864b0ddc19245579ac6437448a45558aaa0ddc1b989831429155651383711306285a2a3c2730f3d14f60c380010d2d00e601c8035022d0ac60478565056113d61a1901e89b717d41558638896719e474490cb15251146161823108a112a62d389728077198425b897b06150006000803a891f000425941db8002076a246c0011271120e000892888bf000426d44598002155a229c0010c3d11460008a5a889f000439d412d800204b2216c0010aa910ae000893a87cf00044a640a5800202921e6c0010abd0e16000848281130004044432d800224da172c00122410aa60008792840b000422c40d9800203620c6c0012175061e000866a822f000408b4175847a06340c387d6822300042a3410d86d245fa013c0010262186c31284ff224210fa000c02706de0b945db8000804f081422883ff05ca00042298451021a1b2c189848f02ea13d400f8205007e009c29e83a507960eec2c88d1b1a1a1c5c38e87190a9601e439986a10ece197c154858921b204442b9417582ea08161028d2e85cb009c29e834d021a2e546728001062e08146764175804e0f3429e410d804e14f40ba810d068e2f4a086c175004e14f41a68001021a081601383470a7905d61b78c64822b154c1024111823613ea086c32119d9041624f832c804f04141c2811107ae23d40008027074a043460e8cc90922113a086c11111ea04141c283d3000205dc0864111820a04542288405020a045401384a90001041647081750222198c01386550baa04140008385074a123458180510b72248c61e83bd177234120bac8e109ea041405f8001070a23d40bb8175079e0b945ca83e719ca0c5c0368cec87cf00041c283a5091e2ee421642e580020e141d28bcb177e123c5dc4175820a000447a817709ea23840138385074a1144229817505ca33d41f3859104361c5c85a814d0d96343a172c8e1004e05d40008b9505c904160138105199200041908bc7062610aa082c027070a1954228866308be0412254c92300a1117e1e788f8885b0c4c615442b972a332a1f3c38508460f6c5e48cba822b009c1c286550cc648bc2ea4111804e0e14211865508a2198c2ea840507b90436619838507ae0e141d2813719e90416013810d022a0444082893282eb04540888105021a10aa013c0270d66009c0a0800108be05d418d80270282117c1a1831717a505d601381410002117c18d83131795009e013842d1865009e0008175070a009c1e783e7068634ba1f3c323062e0f9a216c4a902e9009e0ba802702de114421685cf080910b62488385074a2ee467a43e7885a2f521ecc42712b90cb626f862f0a0d001e1968007135909b624d83d882eb09b408a866703c6168c2d48001091a0e141d283e702ea3064646844f82de2ee21f3c6670caa47b20bac26d000205d408a866703c6168c2d484230cba195422783490c6a166c61d852b0c160f9c516459b84da045433381e30b4616a4000844f069205d4036819517da06fc2cd8bdc889f113c8d48c130a622fd461081b1063a309a227c42306a62f84609853117ea113c61d81b118fd16a600084230cba19544f08343069e18d42db85a9185e34ec0df852b0c162aaa2d4c343069e195432e84230c6a16dc08a81050a6201cc5ca8bf5089e0c5c68c444f8caa19742118635089e06fc3058ba70b5116de2298c95194614a43058c388b53108c32e86550c6a30ec295860b1385168e000848d194e30f42d18d0513c20d0c1a78d3f1ada17ac0df8bf48b4705fc1c283a51de6008438e86c50d320c9c64181bf235235b22cdc3211a011646247801f05ed0aa686d801f055110b65ca8d0e885724cc5ea80bf180504de09b8ac8870b168c2159157070a10ac377842d19e20ed40538bfe885b455c215c6550cba108c215842d0c6910ae215859b136510ae22780a90b22109421589c08b23113c05489bb086226d2216c44f0b4616442db85a9085a16f405484330a062e822dec44f06e226d2216c425085610b44e08503137916a62d4842d089e114c4d48433170516de2d18591089e114c2db842d08660dcc5c145b78b4616441b985a9889e114c4d58425135116462de85a90dd616dc1db85908b6f303c69f83b50b6d16f61d483a71a7e16de1a08d048b53353c69583b3068233c22d1c44f164e2c94214898c8b3f10ac59a459b964e113c2c9c427164916466018c0f07520ecc5ff8aff17e514060f7883c891b12342488c3c838f034c0568141141e071a27ec4fd0a0210fa2c7c4ff0a0a14422c4c079075e0e221f9c3f3016a0fd21c6c38d07e900ee01d8b1e8b0f13a40d5406180c200522bdc8930adb0da449f43f387e62f942d48212871701e41c5456ba3c20cec129456183f624fc45340dd8bca109c3b0875301b9153e33086530ba912ce259877c801f003c5444543801e247a29dc00f0af5149e00785f68a27003c4ca41df801e077a288c00f0b4513ce007895889af003c28944c3801e279a199c00f0665))) (q (q (ReplayFast.packedGroup 6 0x150c1c244d78592016c0e282f3088a022402380c3031e104c15b86610156148428e847f09ae150c2b344b582a20094209814f02a62f7c8b880c322220ab40d3868e82a3003c0ca815121f20d0c558841482a3065400786750336030c0a889e304f612d415b46758ea224fc03d44b58d060b240eb82bd102905460ca81510336003c16480c30ce619d420a887f04f6278c30f82bd0b4a12fc15b4415891206fc25a43998b161634155846d03590e16252864c857b171c2e68186817b2e5c4d78b91068a2e2a007c2bd0e9610540e282f30186016c535804723b6049c012841322e2054c5ef800f21e618ac0e684a122e2199c535805b059201b41a8833d0cd60da443f80bd0ad50af60e282f307320e1433d819302a60b2434b8a6b0a0a0af234bc34f018607141798399070a064c5358415029e4444347d17100b601b403582270cd62aca33dc2b701850e661cc8415832a0d3c20a46738ea224fc339467583ae148c5d88673891206c4111466f8a0a113a20ac34908290e6602d81c505e6030c0c784130e6202ac23f862f0cdd03b602381c505e609cc22280ed07320ffa337c4130cb61984023805b038a0bcc164806b088a135c0448566889f071417982c909be075c15e40bd822e100c22780bd01120f82335c1c505e60b240d6844d0cbd199e13c8bba8cbf09e408b46558c4218ac0c3461f8b9217440c34113849224f2081c103022601ca309c07302261e822b6c4c3035114fe557840689b3015c261828c896b1db46668ddf0626379a111c6a9096a088c6d244b586260c546d44331869e0cf41a4897b0661120e30c8880841b120c6e9820d1b99120e241901106324072241c483041b0c5c1918dc88027004c106900289070c6c8064471846a06a21c2c5210cbd0d56342853f0156009423885790a9d0af6326850683830504002811708aa10aa0c8c6830c6d030e0c880c300da0d0c15e81c10c263aba15ec191068601b41c280c3196906ce00581de832306cc25a8b4309061364061805b03c621ac32a80c3070a12d40d9805b03c602ac89a8521057a120c6938b430cb6064443584d903822c7476b83551db512d61c281b309b2030c2b681c11d7a0c7418b84b48adb3bbc18e83171d9a15b476b44d9870a030c64844b59d5e15b47584483870a030c24181c10c3e3af2241cd911dc20c8c777438583660e141a481b309b2120c885806b0cc5120e26c81b3096a120a32ec6590c9e1752241c1df00620d3c164805700b601ac53591711776120c06a844d010e21fc024828b2356054c0c786590c9e003c2ea84050ad713046ac42b9857215ac6c283231d9515ae18e831f1b1d13661a781b3082b0cf41b48331927e25420c8c4e9066215ac20a84e9223215ac0c8828a857b030c32e82bc870b016c1c244b580ae02ac01284d90969198e28c81df05922eec24180d5010e0a2c32785448cbf198432980ab004a13640e485430ba915ae27491190ad60cc227ac033127e18a2267ccab053e0a844b1400f8592127c00786170a0d06f632d805700d6011c26184d70515030e0df81bd018606cc0e2902902fe12443318b431e1612bc02d81e3004a16d433390b50ed2133c32f853109ea402a333cbef0a16375443590128cc706f406181bf205206c479f81b303aa075c32f900b0686197c805901f062e404c49f83390ed5197e18e8321203e01b46ea456d867215b2061c3490185083680883211b91030e0d9820d226a08340d985190a8a193c06181bd069e1e445dd82c900ae00c400a80d50516021c0358482841b06cc02d820d070b015c32f420d8692030c5dd81b309be06f402b866302a605441c28667011a0832333cbbb0592015c03584c3088a120c043911c870b06cc0de80c30cc60d3c3c8833d06d22eec02b8151002a03540e6849f06a2053c1a7805b059201ac0c783850906022416e808707c20a2c32c864f0baa101c26091111fe1198e1a787050f21083688e8505002a083421f417d82fe05f46e9465f8e62078c282802508fe15e438a464d8a22081230bc6250859030e0de81b1069e3cdc1a480c3063a310225ac1c9096a150c38a45f78dd201520dac42d087d06ce30b864d036606d40e085f7068632d22fbc6170c9a06d40e08eef036636441918ee0836b185c75e81b31b0606d41a183211d5d06d630b8ebd0c3e06ce30b864d036a06cc0e08e87035611d459f85871dde01b44bd8ee1106a0c5c76b41b58c2e193475f81b51cf206ac23a8b3f0b0e3af4036897b1d6a20d42fb465d8366070474346558bee3af2326c3490c2e46a41a780c30c9a0c7475e81b31d09193675781b31cf5187e75a83231b05185e0df81bd0c2e01b430f90291baa0d0c190900a8c3f0d2430b440d8e16103230bc1bf037a185c2c391a9167e06ac80f902912f611d419183171baa20d48094617837e06c40de8f3f069e030c79e831d1e6d185611492148c27360c1908ebc8bf70ed45dc45eb806206ac23a85eb035117de18b8eb08bdf0b940b245ed95a207a45bc45eb80ae00540b280d5040e08d22f3c083002900b601686a68bcb115c31a45e18e06294a20ec513083917061bb85e0861f021c05e430186020c3c2e045e186e22d5a2efc1e5156a0dc455d45cb8f023e822dfce991e5a06e47e244b189363182234cf671df23dd409584b11eee11a47b845bd93de) (ReplayFast.packedGroup 6 0xdfc3d744a99f7e070c74b4415862e3dea1c8c391001e0dfc2a0834f0952063c89a91a90f76134425a841489a3117c7be44b5863a3c940db8e8e89530dfc2a0834f001e064c19e837d127e1b2223ec6630bd5117e18e8f78882b003c74981b71e510fbe7de831d1f1d0e461f78391221612a21fac00f0f090fbe036800f0a820d3c281833d06fa0adc1f6c59116650f6e0078b0687230d848d4913507220d3c00787af12821e6a1c8d1a902a6016c26f800f00d601b41a7866b241a1b22167c01f1bf50a3e7de8f9b062e3ea20fac4971025079603581e483e709cc293821082a3069c1398151047507a61c883f483cf0cb402441e580ca063422241cf868e245a0dfc0bf11dd03660d580d08187315c21a8427136d01ee20986610ca6175a008c4eb2409003e061801100f6003c439804900da134406c81e4801f0044032806d00f61a54007833d06ce46a41a78a7d00f6003c2ef85bc8363197c0d440bb8a22174a03dc0c3002201ec05d802500da15145998685056d02ee03d836100f6140c8ed867a80f7003c05d807a817b18bc24f845f0a0d02ee8ed8eba80f706c403d8b21082901ee61f801100da01ec05d813303d221d205dc07b0022011c0d880c3004a01b400781bf03d2342c33980bb0d0e33dc03680bd030e0fbc4c184c0817b0a442f984b481770044032806b001e097c05d80bd089600520dfc06500d615b40d4811708aa0aac12f41b1802201b4023807b001e030c0df86070326073c0f481b1082a07cc76741cf80ca01ac2b685ed035506fe06182b5002219ec032806b0586030c03d806d001e009416d8255037e07a433988750986113408b41bf80ca01ac099827b0ada06ac0c3811708ea11f422685b282e3073c5b382cf1da902f6061829103ea05c40f385ae80f700440238025001e01ac0368065069e1054161807b0c0e1e8c32786870e160d4419e897b002a20d40c68089083202f448283db0326101410e8164817b003c061829107c2101c05e407b882a0b0c1a7800f23520044032806d00d6011c01280c305b601ec319862f0c42061c19e8111007606fc4bd84c10dca420a03dc047069e0194036806b0e1601ec1478351067a25ec15a8111002a20d42618089022e0f8422684010ad506fe20283ed080d06c60df8f3503623ab20dfc1bf17e117ee24f8a5f0a0d134600781a903cb003c0f489f703ca2af2240c50509fe0542147c42d232107ce09382c300ca11540f9811680f71204239850680b3438443f401180f60d8403d850300f6134400791a901860ad4093837f1bba023421e8b3300e60a3c0088059026a0052268c0c3183601ea254c37f0a82040c0468503087a0adc34b81950d1a049c333443d8c9e10f2111c68b095107ce2cd82b480f710542fd800f0d2e01ec1a4837b03e624fc347407b801e10542fd8697024e0b0c1118073069e0164347800f09a2268c03d4699840e121234bc255033517ee2fd8415024e0d0c039808d069e003c34b81950d1d1a5e007921503e201ea0f4c0d11a4e14b429881b11ea905c6571898115c20d1457240bd82e202f40f48adb12fa2b7c1a28ad88d1f1f3c3474675807205722fdc5fb0cea1f3c007868e8447088c00782b90f4206c423a81ab0d5d1a3e36789f68ceb17ec0078893044519ce2028af48bf7003c0ca92150445122606d85ac882b003c75d4223801e122420a81b12352088a2f6c475038107d6061829103ea07a42fd85ed159a0d14565466785ca10aa2fdc1f503d225e22d7c0c305222dc42f641f198be04040f845ad80de019c08b41f1835611d4215400f801e442c2d6800f03e245c45158127097e009429082e317bd16b60078a2b0b5a003c33a45ad869e19ca0a5c151030d003e0a5800f0592030c03580490e0a342419644b5896a0142000c0010611052e0a585ad038a0bcc061805b0bfe00940f184510f46194434382b504e6115411b414b818617ec684827b0b5a052c164805b024e43e40f186610ca614f42d745fb801e16b487c814b215a16be1a184148b5b07c40a583608b571a0c1f341f3868601b420a41f1801e07c20a5c0c3029607cc1558bba83e7003c0a5850303e336040f881f31621052e33d805b0e62075c550805b0e62030c33382c90cf6049c08b800f038a0bcc0a5870b08aa448a24ec2411401058e172816287e712742fd43c78ee20fca007c00f078e19ec0078519154115e642d85ad087d149e23e81ac87db0fb41f04113969a044c5ba44d780a22bb463d8b26897f3b248b844b593262cf41a28b368617123c1854385870a38f46bb83151c890e161c28321062635ca1c2cd71063638da0a8c5af0b5610fa076c279035902ae2938513083d003e0078151096a0e140a8800f018603b426b80ab0326054c13d81c505e60adc1568683034e0d342a1863481db054400780250826054c0a78bdf004a45c4035806d00b6030c15681a70cd603b21c2c151001e0e1425ac74b23b6049c012841302a62f7c3d18687004a45c402d80c300da03b433581a7056903b620282bb1d9e3ff40df8ea881570714179818f082602ac23f851d0a4219845a184d701860adc156854301da12fa1c2c151096a0e1426bc1c505e6030c515917102a6053c5ef80ab08fe153c2bc82b6870b054425a800f059201ac061827b038a0bcc26b819302a6075c15b82ad034e)) (q (ReplayFast.packedGroup 6 0x18ce006862d0162104a30cc5291f8917ae0e686552239176e2359144848f0144123805113d60924475429b99f6091453240e9801e03a44874087810e0a6a29dc00f148623fc056853a8bab003c4e4453b801e272452888ff0dc2294a128c5330a75091e128824687bf29445c088fe87470f7c1f1808908760e8a20bce0b074e383a051c4170145172e12589208b87291c47f824b139116de00685b687370e6c2ad85bf8116021c2ed82108b6f3ef4266c051099a1cfa2aec55d14ad165e34185d48af3198432984d08acf09347b745638e8a10b2292c0b122e218b20c4c525128e0dc44a7417b831205ec76f41b3816206cc316424d849a23ac4f6824f00a1157e2d5825c8a8b029c3564541854a0a7c58a42058afe0812188c3111d4d0fbe1f78fa889531a2c2d384a88a67139c27182bc848f091c48d41e78d0618e20a5c2c7029505c60b881e68a333d947b5831d1ee5145e70683b71f61145632c864f0ba5140e330865b0ace0cca27ec5c30576276a27cc5330e41136e23f81e289670dec4bd44a984ae165a24ec96714ae0a74522445d801e16fa22cc00f0b95009e28280268527003c3c341f1852620820eac1d503e1025e1b98096823b003c08e43f7950a1172020c56300810e7634384da834b003c0d242fd816a0bf216ac00f05a90b960a082e486ff19dc8e340b1801e02c21b0c00f09523dfa1aac137207d08de11b8bd108a90c460bf8ff2831737447c0818b2049087620286190439044e1ce811285532c3c492824115e50a8e1208b588537022c08b40d581aa16b206dc86f0092101419688891bea036a13acf73063a3d920f3c5eb128505c624e88fa82d305c4414817f02d21b441888f128143028457d4179a42a06520a1c44d07ed03be222844d01120fea051c08908b101c62d28a7e801b1ca40bc8a1d001a0a6c0389135014603bc0a7885081df0a6c0bc8a1d01461be40068a6303ce20b40a140a386fe2514038c37f0a8201c409882a30146055c27e815502f203ba051c0a30a8201c40bc8a1d001a0a6c4e788e7112627741278274854701c40519215053605e450e86f90a8209d61a7822680e305e40c980a302f22874006829b10a101a60388069022d028e1bf80a2843f15e40c341eb94ae0a8c52341e7921a240c489874111bd05e61bf85410a0605e411e81e704aa0a6c528829b1059079e006829b139105e61bf829b0a820d3c0f5817903cd07ae2af854083cf028c599825e828729dc5528a610286071a051c5410536028c478834f02f302c42c8414382f229da09dc519103d010613b8210801b0dfc8b3837f001a0a6c09d8142801b059c00681430cc2010457b8127058e01240f38d6504ea0ad203aca5100a201d447f414386fe050c2a0834f12a2059c0f58541067a15ea0f5c7cf02870dfc599804182ce1c140b3804104ca05aa020c37f00821a242a2829b027702c42a080d3869e1eba020c6890a8a145c14d915102ce1f4c2db8828801b00340b384f9001a034c14d81671206296453d8a7706c21334259400d86fe1504281868902ce1a34069814315ee1f3c0068863105244d4020829b14a1010634485450a2e145441a829b016215046ee84fd03d60ff409d82b500821a3c4b7885e83d702c417d85908287151428b829b016244d451a8a5914e2050c54b8efa81a7198c33d836f02ce0b2c13180d30d0a0a6c319868103d6087c1aa865f221644d48e482a90bea2eea340c0b71ee61334552467b81a6059c165866304c61a140b39197140a05aa331c37f0cc5197e319865f0d0228ea331c1670d1a0b2c0b3825d02d5034e0b382cb0cc6098c14d863301a619ec34a8167226a1c148e4469583d60b2c0b389e9147e22ec4b240d38cc60a6c0bc80d28cc70dfc331468f853615042a280b106961642331c1670d1a44d414d86330596198c33dc67b053618cc165868f105a05e2347c2cb056e3d8a346c68922a2281233dc16705960972331c1eb152a27a232fca3b146223f40228d468c67092c11f890081a70a6c4868aa514c2034c0a08143226a28ea151c2a312cd11f605b8a5082f32eac553416d909605e478d816d1dc90bbe17782b688f310142d88608887b3aa47fd81851b850e460a0815f05cb0014172437d9766224c8ee830685d30ba456343619a0e240a14dc3610a060dfc1b0834f0536003c3d7429b86fa2bdc02b8361001e01b421e8479069e0e4414d86c9051a00cc2cd447980da01ac1be8361235211f489a441588f20a2a1c8c37d06fe003c7be8f83082a0e4434a45ed8a26106a2d4ca1f12b50ae64c482a1132d0a6614c8988836f1e4415c81b70d5d0a4e149829f130d0a2614680d50b520a2211dc2c708aa005408b808b047517ae509824516a5177e219843112c505d60ba91c889f31a3413087a287db3564578902f062e4132126c24d00a107a605a81e8849b0944126891c86fb0d8419e837d069e0dfc00783ed09f1176e162811689f31ca415b4425884a26ea268c5d523fe176a0ddc4d11afa06ec6c144d18372070c6d044b589f212d483983231bcd12d618b83191bf10fd600783f4853712d4268899b0536269a2ebc4e7030d16ce49f8307176647722d7ca3706b915b61908dba87eb0fd47ca456b801e1f22275ce8d1f0606146d744d185260a844cf44b5853e0a9414c8b6487230d841c8800f069e) (ReplayFast.packedGroup 6 0x97c2fc826b08f217bc3cd4557801a097c13580510bae155a2f7c00d0bad178e4c880991249131629884c48bc300342f041ff83d607fa2f0c00f016229cc546841303de28e2265c08d0995177e329865b0c6d175e00785e08b7f14cc0d644a58ff20d3428b41d1894e07420dac4a30b9a14cc0da430d891e0c321cec057094a0e720b5c13102d516ee3bf86dc82d705ac3fb4525801a14922dbc5e321c10d160288a51149e0d144b3401383d6004a183cc5f0b92174430f8285060d16a619e87150ed500f6098803d00290b5631a82d50c79167e55184c715490a6e0f58a51053627fc523452784fe149c06243fb886e0fea15cc5810a5d07ae15c81ea847f183c670823e8b37291c4e481f714a5164e73b8a52891707d474e848b1d3516261b98b548a73131c29c447d88fa291a2bec2b7055a11042fa891681e73a5c7ae80f31c2115de0078fbc884f46f42134541821e0244030414982923a3c2488f92878f2f941e342b98a820ae210fc4ff043d12f602888ff14a231ec521431194e6337c545417b897a05ec18844bd9f5a3a4c0c18f6a87b312f41ec8a2889c70b940b2443d8bd20142024c43d0092167c5a044db950a136a0eac10903a9076627181d88ae304d42f34457801a20da081c1030b11112633581aa81bb112406e4151826605420e0c131038106f603281bc887b10f45934427954e2a6c217897086ab115c1aa4299853226fc4e28427137115a607a82428ac7143456a42438486072214dca5712ce10d45284299853610d42148ba88503137c320915884230a040c3408b84260844045911a83e307c457d8299148d07660ec81aa8aaf23fc5288557148d15560a788a6886f194421b45458bde065229dc76b06ce147c18645179c223f041db8fba8173145c7d54041808202e4333452d80c20ccc3b54513802e1bc21d4cfb11f560ea47d3435586aa3b72000c7c10001035616280d489fb0654132406380c648521fbc3b3026d0df61ae837c80c71d441fb405f8eee017c031830889af38e472683211ae90fde1fb893f08d62b3a269c2c304aa132e2158194897b177c1bf429b85362eba25bc4d7124105e612a8178895b1b641d58876895304cc0a981d70c9912362b1858c88df21fc86b921488d308c412f446387d60e7a207c3eb22810fde3a8893f07ee23dc0ee436b94460a0e7498fad030a36d2085c22b045a0a0c08581168143103c0508c5c806b00d41b542438ca6090a22bd081210e0ecc81f4283822e0a0c062443d8b262cb21bfc5a914310a26264837e847308e41088745091908e6146828902121d1411c44378cb21984332821e886316fc109415d82be0b942fa8141000a057c0ae867505ca002c269442580a2294452186ed11fd0a06273828103590f6621b895e862b375418a9012873b115c31b43758c3a076a19fc723121904fe26a813e865b243448888df068a242a183cc5f0bae06b216fcf651b5a0c7c7b542d58bea0ab2166c051161e093c492429b885e2e8a145c43507b109162be8585087d04fe24b8bcd027d04be09791f0847f132c55441d3927e074a11cc0870425074e4538307176612dc11c41b383a606cc6f9831d1bb506ce191831f209906868ce801482d315dc2318570825f04bc48e823f123504be125824515d1036e06d81751391036e06d800f0b6d036e2ec80db025e24bc887817513ea003421189f706ee282c3af8713034227ec31885ab05be47c2097c1b3025e033c21e8168825f06cc0978175001a003c2b4805113ea23ac26689f70cf20ddc0918d6104e21d5c32585ba83bf370c7fd872d06420d0c7f241b382ea003409789c913ea23ac4fb812306ee28cc3af8713034227ec2c089f10a8a255a0d0c2d5125a27b20b8c37b130504be2ec812f087a036c0b4c9dd001a33847fd412f8bb2033c00785d90b6d04a600784bc81d3016c0d540db801e3dba067c8ff16062722062c087042902a619983648147166c1454049815210c4212402f86ea04ba003c00d005e001c16181a0805f001c024803300da324c6478317193d001e0038169069e003c024803300da003438280b113061754062878f0a5a2a8c1b88a82800f01b406d8169009200cc1a7802f001a1c14003892d019e05ac0d991ff0a9e19742aa8f6b069a3ebc7d889171f56182c0b8400781b601ac024832d02d206cc2e485d123fe0d34019806d11ca04a41a7802f00ca0034382833906ce028c1ff83a5077a03a47d38fad1f623ebc7d18fab095a001a074c04902d20034032803300da0ce41b384c081470ff41fd82fb014611bc07a80e910f506ce31c8048834306cc024416981b600343828513095224b411e853b0cbd03a61fe8a6c81b711a406d8049005e00cc03581690c1203a45484169869e003403687050b6e003c27e40e9809200bc019847904c1036e32f800f001a0124019806d0e0a21bc01f80b11306077c07483ed080a036c11388a7053621b206dc06d009200cc32f83ed080a11a43ce804900da003401980b107da101c202800f00d600bc382833f01b60fec1668381077e0e740b489db13be25542aa89d90342275a32fc04900662baa234c00d009206cc32f8513067247fc1a6834f009200bc0198705080e11e413283a5077a1e0c234465f801a01240d98639806601b4147451380da0124019800d03661b22210c5130841)))) (q (q (q (ReplayFast.packedGroup 6 0x46ac01a4181830206fa184c97b01a90b5e1e890ea858318bc2fd4253893e1b5c0e482bd0bf5093e4908051049e2c2a078c47f01e109261328248849b25846b14249849a100401141a388ea11b48d285e482eb011447f40dd8326001a067c65d0c6902be0b3800702e901d62e791a680a723fc09186790b3202bc0068a5300ea0ddc1f483c10636014a03ac00d14a60ddc0068a530b6a033c66d88ff0492290c3a58a2f0a1e0b0411e859907ca048c33c84471ac601d43a983811642295c8f480dd148a293c12989670652068c1978a488217042c21842058ee247848b2413182820014098820484ef3eec3588517136107f613b82b4831b07dc12582d6813f001c06d4083815e20c2040c0a71c2101fe02380068083001c0394001858601bc003800121f20104202840707a225444498261180e0d72020c00700021a2c2e780a707a224c44a88b05024e0b0c184805d0221000600381270586000403381108003027c87c80a707e20f1409382c3031a01fc040808300ba07f409382c30082000452a826087e3001c2ea86fc810b0b0c8ed858b01090bc6006859305e10db600688ff139228bc529836d14a10ac61bd82b087b30f6453c42f185e211f21ecc00d13e5062600681890de609042e0800d031209042c486b6857f0afc02b42f1801a0bc21d3c9e5157e2ff21bfc00d09810df6537890c81eb03d4246416587b20dfa026c3a7009900d690a803502c90a361ae893f0e9909ae084854081e73bf40798fbc846308c40af423587e21012020c89306f9004e020808504b2072c009823504d60034053828d0a0a1104121833d12f6103c0ca428d960a0034206426b832a2c1419e834f02a60da45cd42358082021400981cb23b6096415b84ff0a0a08d43158621160a151211ad1db011a06541568c07095224d20e5c08523b60104037809f014e0bf42be852f03d6065443f820c818f0ddc3234085808202141a481cb032a0d24046834f051a09541358229235208d4207805d0b52031a207c351001a15a4198428d828a023412f809f21f20a320e5c1cb09390f1e2b68f94810b010404281270222027c084810f00b6019c146c127032a05e426984b9078d0216020801304be065413580a7180e0234042828d0a5e11c411a80c6851b0adc17784410519021604f8085014e0f4423781fc80df019c0378110873b08a417742f18162104c2eb42b180ba2d0c8bf4297801e0d120f7c82503de115a146c58706a506de3258d0281ab1dbc52940c78f2206dc14b40418082035412c80c70026065438a8211051a48544a8428d8d0600340a991710cde0e7206ac0c70082004c06a4211869e0d3431e40d5801a065404691072146097c88e81f10a25031e02080d523b60ab42fa868304b20654172821103e60a3417880c7042645c4911428d81aa096410881f3032a01048ed82ad0bea1a0c30f80b1051a018c3cd428d869e2052108c01301aa01048ed82ad0bea1a0c0ca8131011a24d43c6861f030e163c31a8147869a06ca06ac0410026065404681310396035410882ad04be428c49a8155029e08c43c6858712f6005449f81468423004c24141cb811a0654315862105ca072c156825f214624d40a791a88397023409390f909a503560ca81310026023406a8255045205540a7823105de1e342c3897b002a15942078147801a175c23c40d58026051404681950082097c09382db21f2134c3e081790cce12e431185f309ca18241a94041802603540208147024e095417090f921720654046864f244a075414641478082035400981cb03d606540a282b121461d0c06381b3067225ec8a081468397072c2e485d103d6010406a8013032a1e440f5834f0422185410642118422075c25341cb8396035214dc5310c31010606a8013056e0654114812721f2010206ac013001a11ec293829b024e476c12a90f9032a023402884cb08e205043858af501a90a6e293847b002607ac006851303660d3c14d452788f6004c15b8483a1f205e40fe447b802611ec24e834f002600342938482893b003415b870b024e095487c84ca88f7003423d849d0a4f09540f585138432059c13585d71eae36bc7048f870a263a3224ec47b00261274241c48323b607ac3c84483828a015c12f812705c243e485c865102f2120c242449d88f6004c14dc339069a00340ca849d23b607ac14d800f023a3df40ea810d09810a6e0f5829a893b023412f812705c243e43278471046a107c08e849d0689129e0f5800d023a0a6e52984a7053511ee23d8255056d11ee1488013056a0adc09391db05b643e403984cb032a02340a281790cce075423d85fd090a02444a8834d077a0d14024845c842308448b8421f8c56188410f4479828a11e225ec31b1f3111e624187be878f120c0fe40138692004a187c22908610c1e1158527022d004e0ca8ab10025010616d804083ff035402840138026095409391cb032a0d0c0a0836f097a003c3cd41cf878e0c3a06ac00d1486294c3b988fe8027073c00980d50a2a06441a181fe8027065406a8259002612ec741806312da0c1c2d64013839e0d1c1a1863d002503560e7819502620dbc12f85570bf209ac0aa811d0352035400a41cf832a2ac423c85ef056e14540e745ef84be09ac2f787be88f3183c23c46378cb609ec8b8460f856e0ab42fa81ce88f3) (ReplayFast.packedGroup 6 0x3c058836f06720c22029c34f06920ed4717404f8a960ec403c826e809b010419784f6806f003c01b80651afe019c74983231d3500de02680e908da11d402d81a90266003c032805d00ce043c080810902060bec01b87bf096a12141e883bd03860244139820c809b019403380d10ad60c8c149404b83360654029861505dd001617f86c10ece16e41db860b02d1000e1f4800305920b0c2eb40038006001465291ff0095001660b804d17d2007402580050936327c0b785dd0d821d9c0bc8c97042e32142a6804f0ae60edc1a68c9a809f01345f4804f076e326c2da800302f20eec64b404f8b6a01345f48005182e327c0b7801d0bba1aec3738179192e085c64282e70b2a153403b800300960ef436087670d8a12bc24d8177190e04ac16382c9058609b402792070c020a7413181c71152345c35a80df033e318a0bcc005182e327c0b7804d17d200742ee86c10ece1b0c34f86bb0e66000c24d804b0a9601e41d88575071643641948389085e16d41f28c9b0792100a0bbcc9f058a0b1c0bb8c8518a205e20bbc04b02ee468c0bcc23d02f105de002821b047a012c32b866502ee13441ec9231194905de5f4800502ee08f40a082c7033223b45e14179994a47dc918404b809a012a0b5c4370285056e1e1864280eb0f2c03a415189ae1cbc26b83230799052e1df8406820b2e3c235920e81e3041c07f810f010e08ac88d820e81db01340f2406f809a01ba05dc13301e102d624a86c6816704840c640a38c0e05aa011c00d0045014e0bc819a80830cbc25940358a86245a013c581122d008e01181cd006a2c840828023039a01040518027006a001c2ec8c11026646a44e6819322221e347b7821f001e014a020c0230692009c0518035039a01041bf85d90879010626f80e90b5100d601181cd020a028c0138035000e063c1a8824307ed00d660884df026603b4310862b0176001c023803506f60d04034830b0082073c12f881b177501060a580b10ded00d605a91a88047028c1a481050046001c0b384a1004e0d448d4837906a9008e0518027020a11ac250834909be0104076802309be03a46088133024e045c0038167088a064c3d1844d01660d44329803506fe0d52020c349020a056c16e812709be03a40a8804082b7028c08280270046001c0a8c18f177646a40de841280470d242508022820b46a408284df01d2068457380ff056e141415681e302b6075c0a841e38146137c07481a1004e30440f141a1824e2b9a082c105220e46a426f80e903423044051802703c7078c1c080da83c7004c12e41a1820a2b9c07e81a082b7028c0f1815b029e113c13280da834304cc24085051822009c8d48bbb0e2a17ac10381a0820b028c0e68349094206ca05ac007031e0de420980b11f51008e2ec802319b6003c1f740a3814646a402d81e701620cc40f140a3a352028c01381cd09420b2402d8133016a2eea051c34f03ce46a4013806d09be04cc082800700b602c40f186b31642053c0a98047001e0b2409984530caa165c20386f9044e13d49078b1307c217d42b880a2820b1414082428186f624fc3cd41e786920a0428291a90502009c09982c900b62eec1a780b5028a02341a8833d06d2079c2c8841283cf04cc26f8105177617d48d482c9004e075c49f86550bd6079c20a84050ee20fea1c0c2c9004e0e0205ac00700d6130c22281e506a2045c05a80890da50de61bf86b316850a065dd8349039a128438591a90266016c16487af0d92001c26184f51d0625da122c1371f15041621b8511080903ee0178b08804f127c0e6849f09be04cc31280fb087e009c0a0837903ae46a2013c027093e04cc26f80fb048a0bec21f855b0a86001c023810518220a0430b805b0c5202c420386f681f7127c23b86250c360b941f891a8804f127c0e681050266009c1a491a91776023407d847e804f127c0e68c110c2e009c1fbc4df082606aa1f8c05b09b5044e180837702250f4e1fa831d0525060e7b18f8303063a321e6cd77063a35c21dace2d063a38ca1d9c51f12f500ce01983b31c9d00ce0198e3f00da0ed46bc43b380660ecc71f40338686396472f83cd1af20d3c7308e4f0a520ce4019834d1cb6392c1f882fb08d611cc18b8e49241e394c2f6840b07a500ce7278033062e39221f8c3bd1c9e0ce4725834d1cb6394c20583cd1af2397c18b8e4900660fc420d85ed0832042441f865b131d0fc67278e5f069e398429483d3801a38640078a9c879b397c19183431c9d0ed61908e5e87670c7472f43a782ce001a0d2cf8b026e3a4a0b9c3d31959030e06188b6809b000c79983f113ca0f340b98bfd009a32941fb8c9a809b0f340268d5f07e2003c0b989e5074e0e941d683b4809b0fc44f2817317fa0f3400281a50d861c6c00783a7009a0e941d991471a9905ce0b3800702e50fc61f8800307a2101a1f8c3cd0cae199407085d287d319a432b91ec879b0f348f782c7058604bc0028141058618cc64343d9800e0f360028141000631240c943b5a28e350a070c3d1014d00a600683d8803f01dc07083b5003e00a21ddc3bb080d0f0602d804086cb017c8d541d986ca07641b341cb839609920cbc19701b50e06009819a82170f34085405380a229440298a4c81c7038c4ab42318cb2194417282308653152c25541bf87da20d40d9403590fe)) (q (ReplayFast.packedGroup 6 0x2c62882ab04e600c4313861d026a161412f80e702f2138a012c031004a0494116823301cd009602580310c4e00342ad862f0c3a009404780690b0a025415582650162159a04ac13506660854005886f017605840b686730162025a034c08f0c4e00342ad858d01ea092402e8068811f156c09a805b029e121c1248069824e0aac0624025811e00c42ad89fd02620094115806901620a3a012c1310c4e146c02580310c62156c09a802502c60ccc2c284a309c20e7c8758095049d058e1bf802500da3ea2098c3f90335023e02586310ab618bc09a81af06660d7c1b184a306a5012e2d8812500622f9486b879f0c62156c047804b07421914402858d094602c437e404b8062435c2ad808f19c6189c30e8be5039a16c409281350a8e27f42c28487066620d40e9804b04c900c6018855b13fa04d4098845503c504c630e8627006204c43138631001a00c4317861d0ab604d40b1833308fe062401385cf07fe074c0fd88a702560b9487a864483131014203874d039a20d430981d3127e0b6427e413187ce04c2018c55b18a20aac1398631040a429c313862f0c3a0a4409a8c4503124444097857f02f200c20c4cc4507b6062401381c71bd202c4703418987b60d120b1c5850afe101a0b0c2e502c1053e0e282f308fd052e6fd8e170386014a018c193033600c42714131880a16c4092c6270c3a061a090c19b032a076c23440e781ba065a067c0cf059e3a3a067c021003a382a059c683019d025625684170db10216179800f03dd01ee03281948067018c04c807b047a003c00680850bfe00cc1488a51013210cc10580e71551021603d8041801a02c402082af0bad00ce1d2800f0bfe441c053858b0aba00ca03dc23d001e018c03d8c47012901ee0078a5080c7003c47f40598b9e052a024c05900c50106007859a8073071401ac049006a02140208039053e256a01cc00d143623cc50c812100f600e48ba40a5806e01ca020c00d006a012403d80a512962b745c8824b016e2e4c1b88b7d0a4601045c58429135d029601a80b30b960292059c12502422522052c00d006a012403d85490e221d6c1928b26810b00d402489d3001a2a3433f890701661c443ad8325151501ee0078a8d03ee274a024c0350596003455b8049010a003c2f080b1151a054c0a7917103ba2974011807b0282003c48380b10ee62a3c09885c50b8e0d6a03dc085034601ea042c085033632b4052412986861e6a052d1570df90216042805b0d66011c3149157195a1bda042c08522ae016c13a888f1ed60dec27a4085847a27340c6407b8596003400785e1151a2a2c0a7837703ba337a024c035156e0b2c07c819d001a0294094814f00f6003c5468a8b03ba012203dc19d00f604a40a7801302c624fc0428f6b1b5a0c647b34085859606240424163831a0da419c82de8253004c0b140a585e600d455b806b014a00340c68a4b164e04a459440a580b6053c2098661014901ee0ce807b00da004a03dc2cb01f20dbc006807b0622337c00788c5118625245c88f7705a23dbc3868539080e0ffc37a88af16b2153c056800f22e2104c01181411eea0884112849309de47ec2a6859d0f4901ee1b782cb010a15540a7824f07fe01ea042c0850d26003c0eeca5d0482241a0d1ca4b05422cb20cec98d053e292a0c6c92104822bb20b1c05b082629a40ee40a5808e08ea042c2a31291012616980398e221d6c1924035956e2c2c093892105e6016c0528085024e016c8ed80070d160b8431b83c105c624b40528347066a2b9c0c680390826148401a403980b618dc052816305ca00e401a917103b609e448b82b4806b147405880351c26344c024418d824e476c003805b0d160b8c17083c1066a0d0c1a38de901c6003c0c6887b104e0aac3228048831b001c856879a81df00e40b1408596160bcc12181a3010a001c023858b00b6049c2228de90112003c07784bf05ba09ec203819d083a09da077c007008e016c00686b31686104c31480510cc203bc0c64085801a09440428de90b76101c2bb4251824e43dc1b787a30ca6104c0a084b70e96101c06d41a39bd2003c590910705561a1c02d812704a243dc57383470346101c0d687fc84a3016c359887a8487292c00784071c2105a6091816881e3003c27885368007000c078423980060e8a0e5c0030395089e00182528027000c009421f80060c3210dc003060d042e001810a81eb000c07a41b5800606d210bc0030b7d083e0018250841b000c11c420780060dd2062c0030189021e001808683cf000c29940bd800602f2077c00301dd01a600180688363000c0d841e5800612220f1c0030b59058e001816283b7000c15e41d98006187a0ebc0030ce900e60018038839f000c29e41cd8006123a0e3c00303b5029600180a48373000c21641b7800610aa0d0c0030f81067e001844a8113000c0444111800604420c3c003030d045e0018116833b110c19d8420812f27544ed89d1012e27720c6cb291646025c58b417988fe45c20bbc00f1d36070c7e4416f81da001a0b4c271098e0ddc0db412b87fa16da087c6830b0224c2081c00307d60672080c167000e1f3a074d1ab0b0e076206fc87f05fa00f2068c1b91819014e7198dff1c12003c0688e2d00a638d40bf8abf064e0e9423292111c61034606883431c5d034670483b5001a) (ReplayFast.packedGroup 6 0x1aec3d887331f4e00ac002836b1b6a3a4c00c8fb105ae3d6c7998fab075201542ba8fa30c160cdc7d7402b81b600ac70680c923463e2a015c0051d26036c0158fa701260eac075806881b700ac7d381731c1a0ebc1d580eb1f1500ae01580e71c1900ae7d38079000a36d400b802b1ed602fc04d869d0d8203667d68be71d2500ae7d38fad00563e2c74985cf0946469c7ad8553000a36d45f386bb0e660d3419c8fab013a3e8a015c2f500131ecc002c3a7001206940048f8b000a038470683a507723ec42e7840301c238340048f8b075e3e9c1f586c8801303848ff8009069a02e2004c005074e03847068e9323fe3ec425886bf21da1aec85a871f1f5a124400e86b31df612bc0048b8f077a041423684a11f323ebc015814d0a1608640e280d901b616d420183e5060a131c09f86c706b100261d380e11c1a3a4c8ff8fb109621b043b386bb0e663eb42488fa70012013c1e48faa800b038c8ff8fb11d26126c0708e0d1ed63eb417f85b90d821d9c1948fa7171e12847d7800501d70d347d540e181ce3ec40708f8b01d60eb48598fa681d73a4c00380e11f16059c09b40e782e647fc071cf8b01930bd406480e3000e181c07640e385ea1eba064c17b0192383206dc5dd0d821d9c8fd832908b63e9a064c7b301923a4c7c58fa9048a0ebc7d3920f0d91032636484bb01b9031e06380ea818b2c6c1768b3c8177101c04a40b5954629e43a08aaa812f029c15b806d001a07ac02981d11501021e2228065010d025604b8343012a3aa404b8fe51ff602ec7fe8f6f001e13e41ad8313064e3fac35f82eb21da02d47f740bb8692025e7f88f6f0162025c7f28339014325ec1bf4095832602540038dc2812f437c7f84095807e077a047c29b1f8500267d38fb11d260024706408b8ece1b542b740858abe0992020c4cf196500460088202804301047108349011638ac7038dfd001e386c0108e29010a05fc8728bda810b0104710800f0a560212045c04106863882020ce070116386c1b7804081170c747144085816a0cd470f4041808235bc71480070c0e001c023800d1c4214c400783171c4a38740828e23069a0ce471385ed1c3e102c54e40419c520c8c7104033801e01040428033139102160428041024e022c058800f047a023c883809500b60f04209826106de08bc08b896701962724528800f11fe01442648d63049a1d5414485f114ae18346344095801e2724045800f1a6d023e04580410162003c6a2841322e2114413040418082022e0068083801e294a020c04103ee1752020c00f14ee003c4e7808f024619f404a836f14661d5c35280970082003431681c5006a023c00780450192259a020c00f139e022c047804107fa020c53a4097801e170a04ac00f139e0ddc0038a22811f0034007890311ce07dc487408b84ca021600780af1391010600380db04ca0104292800701b602140d681e709ce4464006808b001e0234047834d122e107c15980a1084e062c0e889da810b001c06d86330162022c007808503b60104046808f06720d3448b841f084e15ec0ac40418686001c31980411231021600380db0c66149428a85f50bfa0a1404281e3045e0972042c00701b618cc29280850162003c213808f069a06d425d8158811f001c0d94041808242b2045c0230a4900e601c8100810307141f180348073059c01c90ad000e00cc3df4039811600e40b3868b015e0b64040808f03b2148c09d8033000e42b42608129050502060ae8080811f042432d827b0c7d022e0b3868b007202bc16c80ef0c6e075a01cc68b220500ce0b38033020200e485680b102e102060af81d704fa0e4201cc0b10d16169c1118ac106060f9c09281fc8067003434587a302ce001c3e7808102ce1a2c88182d900ce0dbc007834300de259c019808b0b4a168411885c90b8e08e401c408b8162003c0c3863706d902060b380071446003c06a407b87723e4a03ac02322e101a67b58db51c1a3e2c0c08fa68097038c47540319f1a04dc74a4025a036408480b8eb50013007425886c30d3e1aec3998575138e10bc86c4003801604d488380030afe097c8518265004e08b4023807b00d608ea001c00b0012000c2ad85f50dc60fc48c0811d0061000e001806b0016441c0128683004d0096004800b0c7600940358002804b01d40128146804f428c27e4025800603f407f81e28013000c07f80fd0016156c011808b0452078c883806b0095000e0059107001a156c03480090c4a186c0118025041a000c1148027022e078c032804b832a34a41a781b2804f008c08480c500962b9a004c55b001600241cd80c5045617d408b827f004e012e26c8006804f002c00480730c0600241cd855b018a17d4187800b220e16ac27e40098ab60424005804b2236002404582290102441c013807b04c9012e2ad80690016441c0d581e70096097a040c00b023a00dc10d839a80d30fc402d830e809704d40d48699043500c6883823d05e1009e88385810b9e09646f485251c21009609a833300ba042a005c61d0c5e189c3188031004a009c2bf800b07ce01a457a804a80d3156c13980ba809702c46f48080801700942bf86310c3a18bc01380310ab6189c853846718a2084c3b8874304e6002c10f82fb15ea37a408c40258062156c0128c510556012c2c6825f0411012e2ad80250426))) (q (q (ReplayFast.packedGroup 6 0x117a04fc02305de0adc15680bd021e130c1ca88608127026c0c78001047a024c002409d83e217d40f5409b86920d3c01980070f5d0266590809f125a026400685fa8133181c04c892d033613b400680251642011c0e4870b0a0e0a4426e84b30982026c1a0834b000a17a4055800f155a2a9454f8c711221026e006870b0392141c26e84b3069206fa04cc46b09420d243d18653037e025e19e84b280531b244a88007001a01ac01480972396175a04bc6c90162260c4a88007008e003c006803f07da025c303801501aa08741ef40978052003400085d68127003c178401f9f863e4c7c18f5f1c2a052400f40838a56020a047c00d1621022e2878500810f17dc1954081880a025203fc43b133101ee7e5807b1c2901e60de800680ef04ac5f24073892e0342034c02d000d019e605857c80c70cbc06b82870a590186152811f086a13c407886490c21016e00087a28087048409240398052175a01ac4c5011d005e0f582b7002d00ae000892c805300a401980b10826054c8b88a85005600d4009800113c6079c2a14035809e00ae01480b108261acc590803f001e259c015814100660abc03a81c50072015401a80a711fe02b402140558b0211040594039801e07fa014c0b122e2016c01982af001a003c0148039024e0004012805506de03543b5836509d2112202ac00f084a00ca01cc029001e018c0588033055e07e40158413028200340078967016a1dcc55685a314f500a60318039006602c4209815322e22a140148055041e004a02ac029009f066c019402980da02c420986b3006600e401580ad23b645c41578075001a003c06f80e906fe00a4752833f007e02b414a805506ad00a601f800d154629e401486bc8073029c0e280350066476c01580b10826054c8b88a85001e00e44b38099009e01840da801280c3003c01080558482291a027c413009e24fc1c2404f86f6054201cc033016201d401c4043801e02640108029067e375c0604039a3b6025a01bc4c3089a045a015c03301620abc0078a42804b000416e401d801a2cf2000c001003a476c12b80391391007600e800704aa00fc000800d14a629441bb83de803b000411e8025003a09540ca814103fd0076019801c804b00340b38033047e05d46dc401d801a276447389dd02d2276a000c0250056000401b801d04c100de0008025004600dc015826100862fac4558450808700940118037024e00040158261026609e422a81168003049c0158007004a008c01b8073001e16d412b868b00720b84000827b03e6013c08380ef17d6160c02185c70b9e073c3df4043800e003c00688eb13ee255c4fd84f11b763a7470b8f611f9a010c0fa813d013247d48fd404f84f6001c0398117019a06c413c821703b212941a38343010100ae007802b000a00940118127006e01cc35982b106fd00ae015802500460d84027802b00da0654012825503aa1e34009825b05b606e41cc8ab1024e07a4099844d08920e340d881a703c9013e015806d032a003c43f87be8057003c036801323fe0a040ca4025824e0094015803700e615ac149834306420fd2015c025001e034c012812700ce2b9a012c06d001e00141bf800704b60094015402d826a013a015c293001e0014006831707a6116457a8339020a0d348ff897b009a1544015845c804b003c0028025000e011c093800d05820dfc032834f06a20cf408883930a7614fc1f74025801e049c08e82e100da0cf432980a100090076011825704aa0034266800f02ee3e0a00cce8d1f06060c0c286b31b5d005e00b802507ae014c1e1806100320d3c02b800700da1acc19c804f06fe3f4480b8eb5203e407400290151e0a154c00e800f00590096012800700ae03b2012c055002e0f2400c83a7077a014c1d2837f00da0092030c34f002e01541e491ff0c7a0ef402b800d00fe01b419c85ed05ba07445298b1113262cdc5a2800f0705015600c800d09820d0c80c401986860062016c4af05d100ae06184c70531006600b8057003200ac02a82f906720d34199802d00d20f741cb838f00c214ea034c339005a0f142f3850280ab00ac00c801700ae0ef417c8503000e013e035808680570ce42594019869e005c02b91ff234630b425183d5067200b400c83b3241a015c00a814302d60bf48c68a5e803302a41b385590ab609aa00bc0a700a60e1c8ab8019001e3e141a68211002d006603680a7070e003402981d1151a243c04c8966802f3e1c7c0860b076e2cb2002c0051f510026251815a800b005c0048e0d000a3ec405c83b9069a3e2a002c00523fe1eca00bc0171c1a00268598008802f00146da8fad097a00ac7ad800907d63eb40028db5002e02fc7b58e93003212443b387b3077a100c2da85cf23f63ec2015c00907d600141cf83bd0f65005e0028db5002e002400c869d013601dc7ad8fad0f660c6c1de84631f310066360800501b236d2004c005003200247d883cf074a0dac0d24009803200140158e9300120f4402a8e0c80573e9c2a58019074a1aec360873300560f441e48e0d1f5601e404e83891f460f9419b808b1f5d00ae361871b00320e940028db51f16006c24c82f680333e9c0158fb11d26126c00c8e0d00d21aec36087330ece013a034c0191c1a3a4c0158fb1000a01561b584b0803300146da8e931f5a2f9c7d680051b6a) (ReplayFast.packedGroup 6 0x140cd4031815628941458a20804b009405789f48057005c02e8005001642e2014c08b04d228a2012c02d015e00341bb89f680470ddc4af4019814a07b200bc5bd0059003e00b80191b0600bc6d7817f001e008c6ea8017064e1afc876833511d2372a011c349002d00661a18dc6802f360c006802f002e008c6ea80831b5d005e3c88017069e375200bc02f1b4213546e68529037604e40178da103763734294801702fa006200bc4d50f9604e2008c31f0059001e1bf802c800b00840058025000a0dfc02e8011002e001c0238001005247fc616833906ce14ec01d82b700ae050a014c02100160094002837f000e063c5a1805d22fe01ac0088017003e003401483ef07a6040c2e78cb114a6013421380348023004401280170042002c01585cf07dd00ae0128011002e000c0038001031e0084005825f06ba10141f74011804a005c0018021001600140038001031e08f401f9157234647fc61683a50b0203e412f82191f7a3d740798fb300220c5c27d8050802f00840058025000a007c015834d0672005c2a880a0802f00940158001002d00ae015806b00ca0442015c025003e0084245800b000a001c0b3818f019e00ac035806500d204f401b86bb02662fac373844504ce02243668031026e01f47ac4037819e122c09e8037052601ec1004037806e0c747ca40378d7e43b4294831d00e63c92015ce9b063a3a3a012c02b000e0084005806b00ca0014303844506fe04b40128037242a0372012c021001600141bf8025005500de02e800b162600dc02f402b805600e4010800b0a3100ae01580210016003459080448057001c015800b007200a2015c00b005a0dfc015803900420fbc202806b054d00ae303802d06fe017401c8021007e002c1f78275046a012409382dd0f460684148866d0ca6130c222809712f644641e9802a809300340894045859a027c50840398072001c30380dd069e0114006804900a6294c1808293139a055c0274053869e00847e480070c0e002c002806500d60dcc034834d06723f640b784451f863e9470a80891f6e0eac04340498072002c06e8021000a01941a7831700a614a47d08069067224fc08680488073002c01080050f460dfc329803880a700345088044809f01940358007013606a2022c00b004200341a780651eea00147b980dd0a52294c18b83db1ece0ce4086893e80730ce44bd402d801600b200dc01b03d500be0108f82805b008400240258016260c2bc8028804300e40108001001e028c0328033008e00fc496805b0ca219b40128291024e2c840068a53001600b411b8015005611342028099057500ae4b3800d022e067c0658427065a267408d8a6106fa2a942cf872480430004027401d801600a200dc291013a0642005c00b005e0dbc037801b047a02da00dc01b06f600bc015834300da354c09781d30f35006e005806f005e0dbc05b400b86f60074015801b008a0154341807107fe1184005854f030e17d42b082a9014e01d4010400b8036011403883ff005601541bd801d001a4324029807500420aa40e98561114e438403b883900161aaa029c01b008a01c400e802b00aa43242308683030e081c04e805280e30074015805500e2025415485a70c09015616680ba808b006c1bd801d00560d241a1806d00aa101c0e5825f000616bc022405580360154656802f0159015600e8683068e0152029c05300eb178c59340558692007401582d48037007401583490882006c03a837b003a00ac1a4834300da072c12f8003051a1014022c5b31231006e1a4802b003a015404a8045010211041d2802f0c020d0c03683351ee23dd47b28dad1ed2006c3ae87190e9e10e42058f6d07d61dea03ac6830b020b5202ac055059901be0158b0f00562474015836f001a048c588867d131201bc58580a70d3635843aa85f1086600340158b110cfa0d0c036836f06f62c2428680e5070a03dc5e7406f801a00ac5888123005e00741a4837b16121434138805100cf019c15c40618c7602740294045803a1604341802b0692110416a402f805600e200ec02b007200ac00e8a47003a0114528401d805607ac07c802f00c20dec00e806f16810186017804586de00ac0f58692805f00ac0f582b7008a08f41a4834300da003401782a916ee2dcc1bd84f103a60c54805402f8056023c017802b06de018458a402f805600344d2802f134d01be2788074808b00ac1a4834300da003405480b103c201bc1a382b703d63a347c08daf02963de402283f2816300ac07c836f001a0dec05880c5161d02c61bd802b01f20dbc00680b701f62c42054c02b06de11f2015c025052200ac1bd8347066a000402d8b210c9e344c14b800100560d0c03688330f3624fc0e980a8815b0d0c03686fc811727642788a28805f13c40174075868601b41b7867f011642a441e870f0a121de403a83c70a6900be1b780f906f602b40588061005e2daa058c02f14e102b601789a08157102445a828b0852258a054c199048d022e0458563107901f603e8114813f0ddc002409b8986070201cc00d0071024e279812480f30adc355401f801a0d2404d801f00260d3c0008023011a089c317911b03e21e4200fc09b008e0194035833d01260dfc4bd853b054e000404d825f005a0d440358065022202c43298661069e027c00f8079018e)) (q (ReplayFast.packedGroup 4 0x4009800b000e049c87c91db04aa441c04681950bb606da004c025000a00040098173234600da003c025000a0004009801f001a0d3400485cd000e003a004c025000a009c0068025000a00040ca800b011a051402b80130012097c048815500290036012800500020654005808d028a004c00e8037007a173c00680270121003601280050002004c02c8036800f07ac04e863a800300940178265000e00340058005028a0094017825d0822007c00081eb013a006c00881da800300cc000800509d5004627985de801b009401782ad056e17d4042825d00160014046800102021e341ce40018056005c012801f000a002c02e800113920cec1a6810d0ad600441fa4001801a002c00281450002009400f80a704ba099402584110b4e1a0c030809305a9003601a8001800200344fb802d06ee28a2000c02b0c0200040b2803108460afc00b8025003e002c03182f900fd0006012801f005a0014005800d0002008409390f90b0e2cfc4bd80188043000407c8601008200344fb86710c0200b40058023002e0ddc02e810d00520cbc5104001801a27dc3388601004a00b40008021004603e41bb8a0d108e022c348872b144201e45014037800a002c0d9402f80020092007c02d000a00bc0074035804a007c0338264805f0c8c0174025804a) (ReplayFast.packedGroup 1 0x38005004a0004009802f056e1874001800b011a0654177878d0085001e0048025000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28702 : (runProg 6 (evenMask 217) (s28702,get4 s28702 0) p28702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h72 h76 h82 h88 h90 h100 h102 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u72 (R u70 Z277 70) 72) 102)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4204,(R Z7685 u116 116),(R u1 Z4 1)⟩,⟨(R Z1256 u26 26),Z5246,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6150 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3177,(R (R Z7048 u44 44) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4416 u26 26) u90 90),(R Z7823 u44 44),(R u65 Z437 65)⟩,⟨Z1491,(R (R Z5393 u86 86) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6346,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4939 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1771 36),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u102 Z2791 102),Z6564,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3595,(R Z7338 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z984,(R Z5099 u78 78),Z984,Z984⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨Z3003,(R Z6752 u82 82),Z3003,Z3003⟩,⟨Z3842,(R Z7518 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4264 u86 86),Z7717,(R u1 Z45 1)⟩,⟨Z1362,(R Z5303 u112 112),Z1362,Z1362⟩,⟨Z2347,(R Z6190 u82 82),Z2347,Z2347⟩,⟨Z3212,Z7111,Z3212,Z3212⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4502,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨Z1515,(R Z5411 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2573 113),(R Z6394 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R Z7227 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1834 36),(R (R Z5565 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3652,(R Z7399 u88 88),Z3652,Z3652⟩⟩,⟨⟨Z1045,(R Z5140 u78 78),Z1045,Z1045⟩,⟨Z2134,(R Z5863 u112 112),Z2134,Z2134⟩,⟨(R u127 Z3045 127),Z6782,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3881,(R Z7537 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4314 u26 26) u90 90),(R Z7751 u116 116),(R u36 Z150 36)⟩,⟨Z1400,(R Z5326 u86 86),Z1400,Z1400⟩,⟨(R u102 Z2391 102),Z6242,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3232 63),Z7139,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4656,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2657 36),(R Z6440 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3493,(R Z7247 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z5010 u76 76),Z917,Z917⟩,⟨(R u102 Z1962 102),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6654 u44 44),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3721,Z7444,Z3721,Z3721⟩⟩,⟨⟨Z1091,(R (R Z5189 u78 78) u112 112),Z1091,Z1091⟩,⟨Z2166,Z5968,Z2166,Z2166⟩,⟨(R Z3096 u44 44),Z6820,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4100 u76 76),(R (R Z7560 u44 44) u88 88),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z4394 u26 26) u90 90),(R Z7779 u116 116),(R u79 Z344 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5348 u86 86) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6292,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7172,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z690,Z690⟩,⟨(R Z1656 u88 88),Z5500,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),Z6526,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,(R Z7276 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z966,(R Z5070 u78 78),Z966,Z966⟩,⟨Z2010,Z5650,Z2010,Z2010⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R Z7499 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z5208 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2187,Z6106,Z2187,Z2187⟩,⟨(R u63 Z3125 63),Z6849,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4158 u78 78),Z7643,(R Z4158 u78 78),(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R Z7694 u116 116),(R u1 Z18 1)⟩,⟨Z1274,Z5262,Z1274,Z1274⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨Z3191,(R Z7084 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R Z7827 u116 116),(R u65 Z447 65)⟩,⟨Z1495,(R Z5398 u86 86),Z1495,Z1495⟩,⟨Z2541,(R Z6358 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z7201 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4946 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R (R Z5534 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,Z6574,Z2806,Z2806⟩,⟨Z3614,(R Z7350 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z988,(R (R (R Z5104 u26 26) u78 78) u90 90),Z988,Z988⟩,⟨Z2107,Z5836,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6757 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3859,(R Z7522 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4282 u86 86),(R Z7730 u116 116),(R u1 Z100 1)⟩,⟨Z1369,(R Z5309 u112 112),Z1369,Z1369⟩,⟨Z2352,(R Z6198 u82 82),Z2352,Z2352⟩,⟨Z3217,(R Z7115 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z512,Z4527,Z512,Z512⟩,⟨(R Z1525 u26 26),(R Z5415 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2595 49),Z6402,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,(R (R Z7233 u44 44) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R (R Z5569 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2871,Z6630,Z2871,Z2871⟩,⟨Z3670,(R Z7404 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R (R Z1070 u69 69) u86 86),(R Z5167 u78 78),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z2142,Z5868,Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6790 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4050 u76 76) u78 78),(R (R Z7547 u44 44) u88 88),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4327,Z7758,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1404,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6254,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7144,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4664,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5457,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6456,Z2665,Z2665⟩,⟨Z3500,(R Z7253 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z939,(R (R Z5038 u76 76) u112 112),Z939,Z939⟩,⟨(R u102 (R u70 Z1966 70) 102),Z5600,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2912,(R Z6664 u116 116),Z2912,Z2912⟩,⟨Z3737,Z7454,Z3737,Z3737⟩⟩,⟨⟨Z1135,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1135,Z1135⟩,⟨Z2173,Z5990,Z2173,Z2173⟩,⟨Z3107,Z6830,Z3107,Z3107⟩,⟨(R Z4122 u78 78),(R (R Z7564 u88 88) u116 116),(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R Z4404 u26 26) u90 90),Z7786,(R u72 Z386 72)⟩,⟨Z1452,(R Z5352 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z7178 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4922 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5510 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3555,(R (R Z7286 u44 44) u82 82),Z3555,Z3555⟩⟩,⟨⟨Z971,(R (R Z5077 u78 78) u86 86),Z971,Z971⟩,⟨Z2027,Z5729,Z2027,Z2027⟩,⟨Z2965,(R Z6708 u116 116),Z2965,Z2965⟩,⟨Z3793,(R Z7504 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1186,Z5221,Z1186,Z1186⟩,⟨(R Z2214 u44 44),(R Z6114 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6860 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R Z4170 u78 78),Z7653,(R Z4170 u78 78),(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4252,(R Z7702 u116 116),(R u65 Z31 65)⟩,⟨(R Z1283 u90 90),Z5266,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨Z3197,(R (R Z7090 u44 44) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z455,Z4460,(R Z7836 u44 44),Z455⟩,⟨Z1500,(R Z5402 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2545 49),(R Z6368 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R (R Z7206 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4950 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1819 36),(R (R Z5539 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,Z7363,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R (R Z5111 u26 26) u78 78) u90 90) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,(R Z5847 u112 112),Z2113,Z2113⟩,⟨(R Z3017 u90 90),(R Z6762 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z3863,(R Z7527 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4290 u86 86),Z7737,(R u65 Z117 65)⟩,⟨Z1376,(R Z5314 u86 86),Z1376,Z1376⟩,⟨Z2360,(R (R Z6214 u44 44) u82 82),Z2360,Z2360⟩,⟨Z3222,(R Z7123 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),(R Z4538 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5419 u26 26) u90 90),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7239 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4985 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u69 69),(R (R Z5574 u26 26) u90 90),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2878,Z6638,Z2878,Z2878⟩,⟨Z3686,(R Z7409 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z1077,(R Z5176 u78 78),Z1077,Z1077⟩,⟨Z2146,Z5890,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z6796 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4060 u76 76) u86 86),(R Z7551 u88 88),(R (R Z4060 u76 76) u86 86),(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4370 u26 26) u90 90),(R Z7762 u44 44),Z300⟩,⟨Z1414,(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6270,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7158 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4694 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1627,Z5462,Z1627,Z1627⟩,⟨Z2700,(R Z6476 u44 44),Z2700,Z2700⟩,⟨Z3517,(R (R Z7260 u44 44) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z949,(R (R Z5052 u76 76) u112 112),Z949,Z949⟩,⟨(R u102 (R u70 Z1970 70) 102),Z5606,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u49 Z2930 49),(R Z6674 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3756,Z7472,Z3756,Z3756⟩⟩,⟨⟨Z1153,(R Z5200 u86 86),Z1153,Z1153⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨Z3116,Z6835,Z3116,Z3116⟩,⟨(R Z4132 u78 78),Z7581,(R Z4132 u78 78),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z397 72),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7790 u44 44),(R u72 Z397 72)⟩,⟨Z1471,(R Z5365 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6318,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4929 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5516 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩,⟨Z3561,(R (R Z7291 u82 82) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z975,(R (R (R Z5084 u78 78) u86 86) u112 112),Z975,Z975⟩,⟨(R u36 Z2035 36),Z5744,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2988 u26 26),Z6738,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3813,(R Z7508 u88 88),Z3813,Z3813⟩⟩,⟨⟨Z1193,(R (R Z5228 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z6874 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4178 u78 78),(R Z7668 u44 44),(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7713 u44 44),(R u1 Z38 1)⟩,⟨Z1341,(R Z5294 u112 112),Z1341,Z1341⟩,⟨Z2342,(R (R Z6180 u82 82) u88 88),Z2342,Z2342⟩,⟨Z3203,(R Z7094 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z472,Z4488,(R Z7849 u116 116),Z472⟩,⟨Z1508,(R Z5407 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R (R Z6382 u44 44) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R (R Z7211 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z758,(R Z4963 u76 76),Z758,Z758⟩,⟨(R u36 Z1825 36),(R (R Z5561 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),Z6596,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,Z7381,Z3637,Z3637⟩⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z5124 u78 78),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,Z5851,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6775,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3874,(R Z7532 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4303 u86 86),(R Z7743 u44 44),(R u65 Z128 65)⟩,⟨Z1392,(R Z5320 u86 86),Z1392,Z1392⟩,⟨(R Z2369 u38 38),(R (R Z6224 u82 82) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3226,Z7130,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z556 79),Z4624,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R (R Z5425 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R Z6430 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R Z7243 u44 44) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z886 u26 26),(R Z5004 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z5579 u26 26) u90 90),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2884,Z6646,Z2884,Z2884⟩,⟨Z3704,Z7437,Z3704,Z3704⟩⟩,⟨⟨Z1083,(R Z5185 u78 78),Z1083,Z1083⟩,⟨Z2156,Z5958,Z2156,Z2156⟩,⟨Z3086,(R (R Z6803 u88 88) u116 116),Z3086,Z3086⟩,⟨(R Z4072 u76 76),(R Z7556 u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4380 u26 26) u90 90),(R Z7773 u116 116),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1429,(R Z5341 u86 86),Z1429,Z1429⟩,⟨(R Z2477 u44 44),(R Z6282 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7166 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4712 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1644,Z5489,Z1644,Z1644⟩,⟨(R u113 Z2727 113),Z6496,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,(R Z7268 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z960,(R Z5062 u78 78),Z960,Z960⟩,⟨Z2001,(R Z5634 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6688 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3761,(R Z7491 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z1171,(R (R Z5204 u86 86) u112 112),Z1171,Z1171⟩,⟨Z2183,(R Z6018 u116 116),Z2183,Z2183⟩,⟨(R Z3121 u116 116),Z6841,(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨(R (R (R Z4136 u26 26) u78 78) u90 90),(R Z7630 u116 116),(R (R (R Z4136 u26 26) u78 78) u90 90),(R (R (R Z4136 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4412 u26 26) u90 90),Z7807,(R u1 Z415 1)⟩,⟨Z1481,(R Z5370 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6336,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z7191 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4935 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R (R Z5520 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2776 u38 38),Z6556,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3581,(R Z7308 u88 88),Z3581,Z3581⟩⟩,⟨⟨Z980,(R Z5091 u78 78),Z980,Z980⟩,⟨(R u102 Z2059 102),Z5750,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2992,Z6747,Z2992,Z2992⟩,⟨Z3829,(R Z7512 u88 88),Z3829,Z3829⟩⟩,⟨⟨(R Z1203 u8 8),(R (R Z5233 u26 26) u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R Z6881 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4192 u86 86),(R Z7678 u44 44),(R Z4192 u86 86),(R Z4192 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4210,Z7688,(R u1 Z6 1)⟩,⟨(R Z1259 u26 26),(R Z5254 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6152 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3185,(R Z7051 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4418 u26 26) u90 90),(R (R Z7824 u44 44) u116 116),(R u65 Z440 65)⟩,⟨Z1492,(R Z5394 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z6348,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z7198 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4941 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1772 36),(R (R Z5529 u26 26) u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u102 Z2793 102),Z6566,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3596,(R Z7340 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z985,(R Z5101 u78 78),Z985,Z985⟩,⟨Z2084,(R Z5828 u112 112),Z2084,Z2084⟩,⟨Z3005,(R Z6753 u82 82),Z3005,Z3005⟩,⟨Z3847,(R (R Z7519 u88 88) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z88,(R Z4266 u86 86),(R (R Z7724 u44 44) u116 116),Z88⟩,⟨Z1364,Z5304,Z1364,Z1364⟩,⟨Z2348,(R Z6191 u82 82),Z2348,Z2348⟩,⟨Z3213,Z7112,Z3213,Z3213⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z4512,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1516,(R (R Z5412 u86 86) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6396 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7228 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1837 36),(R (R Z5566 u26 26) u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2852 127),(R Z6618 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3654,(R Z7400 u88 88),Z3654,Z3654⟩⟩,⟨⟨Z1046,(R (R Z5144 u78 78) u112 112),Z1046,Z1046⟩,⟨Z2135,(R Z5864 u112 112),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6783,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3883,(R Z7539 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4316 u26 26) u90 90),Z7753,(R u36 Z156 36)⟩,⟨Z1401,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1401,Z1401⟩,⟨(R (R Z2397 u78 78) u112 112),Z6244,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7140 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4657 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5439 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3495,(R Z7248 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z922,(R Z5011 u76 76),Z922,Z922⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z5584 u26 26) u90 90),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R Z2909 u88 88),Z6658,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3724,Z7446,Z3724,Z3724⟩⟩,⟨⟨Z1094,(R Z5191 u78 78),Z1094,Z1094⟩,⟨Z2170,(R Z5974 u88 88),Z2170,Z2170⟩,⟨(R Z3097 u44 44),(R Z6824 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4104 u76 76),(R (R Z7561 u88 88) u116 116),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4395 u26 26) u90 90),Z7780,(R u79 Z346 79)⟩,⟨(R Z1445 u76 76),(R Z5349 u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),(R Z6294 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4910 u76 76) u78 78),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1657 u88 88),(R Z5503 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),Z6534,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,(R Z7281 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z967,(R Z5072 u78 78),Z967,Z967⟩,⟨Z2015,(R Z5659 u112 112),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6702 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3769,(R Z7501 u88 88),Z3769,Z3769⟩⟩,⟨⟨(R Z1180 u88 88),Z5211,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2188,Z6108,Z2188,Z2188⟩,⟨(R u63 Z3126 63),(R Z6851 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4160 u78 78),Z7645,(R Z4160 u78 78),(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4232,Z7695,(R u65 Z25 65)⟩,⟨Z1277,Z5263,Z1277,Z1277⟩,⟨Z2300,Z6164,Z2300,Z2300⟩,⟨Z3194,(R Z7085 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4440,(R Z7830 u116 116),(R u65 Z449 65)⟩,⟨Z1496,(R (R Z5399 u86 86) u112 112),Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6362 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4947 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R Z5535 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),Z6576,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,Z7351,Z3615,Z3615⟩⟩,⟨⟨Z989,(R (R (R Z5107 u26 26) u78 78) u90 90),Z989,Z989⟩,⟨Z2108,Z5844,Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R (R Z6759 u44 44) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3860,(R Z7524 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4284 u86 86),Z7734,(R u1 Z104 1)⟩,⟨Z1370,Z5310,Z1370,Z1370⟩,⟨Z2354,(R Z6200 u82 82),Z2354,Z2354⟩,⟨Z3218,Z7116,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z517 15),Z4532,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1530,(R Z5416 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2596 49),Z6410,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3451,(R (R Z7235 u82 82) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5570 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2872,Z6632,Z2872,Z2872⟩,⟨Z3680,(R (R Z7406 u44 44) u88 88),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1072 u69 69) u86 86),(R (R Z5168 u78 78) u112 112),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2143,(R Z5869 u112 112),Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z6791,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z4052 u76 76) u78 78),(R Z7548 u88 88),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4328,(R Z7759 u44 44),(R u1 Z206 1)⟩,⟨Z1411,(R (R (R Z5333 u26 26) u86 86) u90 90),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7151,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u36 Z2666 36),Z6460,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3501,(R (R Z7254 u82 82) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z940,(R Z5039 u76 76),Z940,Z940⟩,⟨(R u102 Z1967 102),Z5602,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),Z6666,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R Z7458 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z1136,(R Z5195 u86 86),Z1136,Z1136⟩,⟨Z2174,Z5992,Z2174,Z2174⟩,⟨Z3109,Z6831,Z3109,Z3109⟩,⟨(R Z4124 u78 78),(R (R Z7565 u88 88) u116 116),(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R (R (R Z4405 u26 26) u90 90) u112 112),(R Z7787 u44 44),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1454,(R (R Z5359 u86 86) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z7181 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5513 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6542,Z2750,Z2750⟩,⟨Z3557,(R (R Z7287 u82 82) u116 116),Z3557,Z3557⟩⟩,⟨⟨Z972,(R (R Z5080 u78 78) u86 86),Z972,Z972⟩,⟨Z2028,Z5731,Z2028,Z2028⟩,⟨Z2976,Z6710,Z2976,Z2976⟩,⟨Z3794,(R Z7505 u88 88),Z3794,Z3794⟩⟩,⟨⟨Z1187,(R (R Z5222 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨(R u63 Z3139 63),(R Z6864 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨(R Z4172 u78 78),(R Z7655 u44 44),(R Z4172 u78 78),(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4254 u86 86),Z7703,(R u65 Z32 65)⟩,⟨(R Z1285 u90 90),Z5267,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,(R Z6172 u82 82),Z2326,Z2326⟩,⟨Z3198,(R Z7091 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z459,Z4464,(R (R Z7843 u44 44) u116 116),Z459⟩,⟨Z1502,(R Z5403 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6374 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7208 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4951 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),(R (R Z5540 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2834 127),(R Z6590 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R Z7367 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5112 u26 26) u78 78) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2115,(R Z5848 u112 112),Z2115,Z2115⟩,⟨Z3018,(R Z6765 u88 88),Z3018,Z3018⟩,⟨Z3866,(R (R Z7528 u88 88) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4292 u86 86),(R Z7738 u116 116),(R u65 Z118 65)⟩,⟨Z1382,(R Z5315 u86 86),Z1382,Z1382⟩,⟨Z2361,(R (R Z6216 u44 44) u82 82),Z2361,Z2361⟩,⟨Z3223,(R Z7125 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R Z5420 u26 26) u90 90),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2632 113),Z6418,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7240 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4987 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),(R (R Z5575 u26 26) u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2880,Z6640,Z2880,Z2880⟩,⟨Z3697,(R Z7429 u44 44),Z3697,Z3697⟩⟩,⟨⟨Z1078,(R Z5177 u78 78),Z1078,Z1078⟩,⟨Z2153,Z5915,Z2153,Z2153⟩,⟨Z3068,(R Z6797 u88 88),Z3068,Z3068⟩,⟨(R Z4062 u76 76),(R (R Z7552 u44 44) u88 88),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4372 u26 26) u90 90),Z7765,(R u15 Z315 15)⟩,⟨(R Z1420 u26 26),(R (R (R Z5337 u26 26) u86 86) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7162,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4696 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5463,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z6484 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,(R Z7261 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z950,(R Z5054 u76 76),Z950,Z950⟩,⟨(R u102 Z1971 102),Z5607,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2932 49),(R (R Z6680 u44 44) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7481 u44 44),Z3758,Z3758⟩⟩,⟨⟨Z1155,(R Z5201 u86 86),Z1155,Z1155⟩,⟨Z2178,Z6004,Z2178,Z2178⟩,⟨(R Z3118 u116 116),(R Z6836 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨(R (R (R Z4133 u26 26) u78 78) u90 90),Z7584,(R (R (R Z4133 u26 26) u78 78) u90 90),(R (R (R Z4133 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4409 u26 26) u90 90),(R Z7794 u116 116),(R (R u72 Z404 72) u88 88)⟩,⟨Z1478,(R Z5366 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6326,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z7186 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4930 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2771,(R Z6550 u44 44),Z2771,Z2771⟩,⟨Z3572,(R Z7292 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z976,(R (R Z5085 u78 78) u86 86),Z976,Z976⟩,⟨(R u36 Z2036 36),(R Z5747 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2989 u26 26),Z6739,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3817,(R (R Z7509 u88 88) u116 116),Z3817,Z3817⟩⟩,⟨⟨Z1195,(R (R Z5229 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R (R Z6875 u44 44) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4180 u78 78),(R Z7670 u116 116),(R Z4180 u78 78),(R Z4180 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z4259 u26 26) u86 86) u90 90),Z7714,(R u1 Z39 1)⟩,⟨Z1343,Z5295,Z1343,Z1343⟩,⟨Z2343,(R Z6182 u82 82),Z2343,Z2343⟩,⟨Z3208,Z7108,Z3208,Z3208⟩⟩,⟨⟨(R Z483 u26 26),Z4494,(R Z7852 u116 116),(R Z483 u26 26)⟩,⟨Z1509,(R (R Z5408 u86 86) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R Z6386 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R (R Z7389 u44 44) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5127 u78 78),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2130,(R Z5853 u112 112),Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z6776 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3875,(R (R Z7534 u44 44) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4304 u86 86),(R Z7745 u116 116),(R u65 Z129 65)⟩,⟨Z1393,(R (R Z5323 u86 86) u112 112),Z1393,Z1393⟩,⟨(R u102 Z2379 102),(R Z6228 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3227,(R Z7132 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z557 79),Z4628,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6432 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R Z7244 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z887,(R Z5006 u76 76),Z887,Z887⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5580 u26 26) u90 90),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2885,Z6648,Z2885,Z2885⟩,⟨Z3716,Z7440,Z3716,Z3716⟩⟩,⟨⟨Z1085,(R Z5186 u78 78),Z1085,Z1085⟩,⟨Z2163,Z5960,Z2163,Z2163⟩,⟨(R Z3092 u44 44),(R Z6804 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4080 u76 76),(R (R Z7557 u44 44) u88 88),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4390 u26 26) u90 90),Z7774,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1438,(R Z5344 u86 86),Z1438,Z1438⟩,⟨Z2478,(R Z6284 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z7169,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4716 u112 112),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1645,(R Z5490 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2731 113),Z6502,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,(R Z7270 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z961,(R Z5066 u78 78),Z961,Z961⟩,⟨Z2002,(R Z5639 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6692 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3762,(R Z7494 u88 88),Z3762,Z3762⟩⟩,⟨⟨Z1174,(R Z5205 u86 86),Z1174,Z1174⟩,⟨Z2184,(R Z6020 u116 116),Z2184,Z2184⟩,⟨(R Z3122 u116 116),(R Z6843 u44 44),(R Z3122 u116 116),(R Z3122 u116 116)⟩,⟨(R Z4140 u78 78),Z7633,(R Z4140 u78 78),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z4413 u26 26) u90 90),(R Z7815 u116 116),(R u1 Z423 1)⟩,⟨Z1482,(R Z5371 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6338 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7192 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4936 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5521 u26 26) u90 90),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2778 u38 38),(R Z6558 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3589,(R Z7313 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z981,(R Z5094 u78 78),Z981,Z981⟩,⟨(R u102 (R u72 Z2060 72) 102),Z5751,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨Z2994,(R Z6748 u82 82),Z2994,Z2994⟩,⟨Z3830,(R Z7513 u88 88),Z3830,Z3830⟩⟩,⟨⟨Z1204,(R (R Z5234 u26 26) u90 90),Z1204,Z1204⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4196,(R (R Z7679 u44 44) u116 116),Z4196,Z4196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4212,Z7690,(R u1 Z7 1)⟩,⟨(R Z1260 u26 26),Z5260,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6156,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3187,(R Z7077 u44 44),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4420 u26 26) u90 90),(R Z7825 u44 44),(R u65 Z441 65)⟩,⟨Z1493,(R Z5395 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6350 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4944 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5530 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u102 Z2796 102),Z6568,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3602,Z7346,Z3602,Z3602⟩⟩,⟨⟨Z986,(R (R (R Z5102 u26 26) u78 78) u90 90),Z986,Z986⟩,⟨Z2104,(R Z5832 u112 112),Z2104,Z2104⟩,⟨Z3008,(R Z6754 u82 82),Z3008,Z3008⟩,⟨Z3854,(R Z7520 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4270 u86 86),(R Z7727 u116 116),(R u1 Z91 1)⟩,⟨Z1366,Z5306,Z1366,Z1366⟩,⟨Z2349,(R Z6194 u82 82),Z2349,Z2349⟩,⟨Z3214,(R Z7113 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z4522,(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z1520,(R (R Z5413 u86 86) u112 112),Z1520,Z1520⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6398 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R Z7229 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5567 u26 26) u90 90),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2855,(R Z6620 u116 116),Z2855,Z2855⟩,⟨Z3656,(R Z7401 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z1048,(R Z5145 u78 78),Z1048,Z1048⟩,⟨Z2136,(R Z5865 u112 112),Z2136,Z2136⟩,⟨(R u127 Z3050 127),Z6784,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3885,(R (R Z7543 u88 88) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4324,(R Z7754 u44 44),(R u36 Z161 36)⟩,⟨Z1402,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1402,Z1402⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7142 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4659 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5441,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2661 36),Z6446,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3496,(R Z7250 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z935,(R (R Z5032 u76 76) u112 112),Z935,Z935⟩,⟨(R u102 Z1964 102),(R (R Z5585 u26 26) u90 90),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6660,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3733,(R Z7450 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z1129,(R Z5192 u78 78),Z1129,Z1129⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨Z3100,(R Z6826 u116 116),Z3100,Z3100⟩,⟨(R Z4112 u76 76),(R Z7562 u88 88),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z4396 u26 26) u90 90),(R Z7782 u44 44),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5350 u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6298,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z7176 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4917 u76 76) u78 78) u112 112),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6536,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3550,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z969,(R (R Z5073 u78 78) u86 86),Z969,Z969⟩,⟨Z2024,Z5662,Z2024,Z2024⟩,⟨(R u113 Z2958 113),(R Z6704 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3771,(R Z7502 u88 88),Z3771,Z3771⟩⟩,⟨⟨Z1183,(R Z5218 u112 112),Z1183,Z1183⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6853 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4164 u78 78),(R Z7647 u44 44),(R Z4164 u78 78),(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4240 u112 112),Z7698,(R u65 Z26 65)⟩,⟨Z1280,(R Z5264 u112 112),Z1280,Z1280⟩,⟨Z2312,Z6166,Z2312,Z2312⟩,⟨Z3195,(R Z7088 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R Z7831 u116 116),(R u65 Z450 65)⟩,⟨Z1497,(R Z5400 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R Z6364 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R (R Z5537 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R Z7359 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z990,(R (R (R Z5108 u26 26) u78 78) u90 90),Z990,Z990⟩,⟨Z2110,Z5845,Z2110,Z2110⟩,⟨(R Z3015 u90 90),(R Z6760 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3861,(R Z7525 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4286 u86 86),Z7735,(R u65 Z115 65)⟩,⟨Z1371,Z5311,Z1371,Z1371⟩,⟨Z2355,(R Z6206 u82 82),Z2355,Z2355⟩,⟨Z3220,Z7118,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),Z4534,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5417 u86 86),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z7236 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5571 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2875,(R Z6634 u44 44),Z2875,Z2875⟩,⟨Z3683,(R Z7407 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R (R Z1074 u69 69) u86 86),(R Z5169 u78 78),(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨Z2144,(R Z5870 u112 112),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z6794 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4056 u76 76),(R (R Z7549 u88 88) u116 116),(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4340,(R (R Z7760 u44 44) u116 116),(R u1 Z211 1)⟩,⟨Z1412,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7155 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4684,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1617,(R Z5460 u112 112),Z1617,Z1617⟩,⟨(R u36 Z2667 36),Z6462,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3503,(R Z7255 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z941,(R Z5044 u76 76),Z941,Z941⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5604 u112 112),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,Z7459,Z3741,Z3741⟩⟩,⟨⟨Z1141,(R Z5196 u86 86),Z1141,Z1141⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨Z3110,Z6832,Z3110,Z3110⟩,⟨(R (R Z4126 u78 78) u86 86),(R Z7566 u88 88),(R (R Z4126 u78 78) u86 86),(R (R Z4126 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R (R (R Z4406 u26 26) u90 90) u112 112),(R (R Z7788 u44 44) u116 116),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1464,(R Z5360 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7183 u44 44) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z697 u6 6),(R Z4924 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5514 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6544,Z2753,Z2753⟩,⟨Z3559,(R Z7288 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z973,(R (R Z5082 u78 78) u86 86),Z973,Z973⟩,⟨Z2029,Z5740,Z2029,Z2029⟩,⟨Z2977,Z6712,Z2977,Z2977⟩,⟨Z3810,(R Z7506 u88 88),Z3810,Z3810⟩⟩,⟨⟨Z1189,(R (R Z5224 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2218,Z6120,Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R Z6866 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4174 u78 78) u112 112),(R Z7657 u116 116),(R (R Z4174 u78 78) u112 112),(R (R Z4174 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4256 u86 86),Z7705,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1286 u90 90),(R Z5288 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R Z6174 u82 82),Z2339,Z2339⟩,⟨Z3200,(R (R Z7092 u88 88) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z460,Z4470,(R (R Z7846 u44 44) u116 116),Z460⟩,⟨Z1503,(R (R Z5404 u86 86) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z6376 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R (R Z7209 u82 82) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1822 36),(R (R Z5541 u26 26) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2837 127),(R Z6592 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7368,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z5113 u26 26) u78 78) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2116,(R Z5849 u112 112),Z2116,Z2116⟩,⟨(R u63 Z3019 63),Z6768,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3868,(R Z7529 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4301 u86 86),Z7739,(R u65 Z126 65)⟩,⟨Z1389,(R Z5316 u86 86),Z1389,Z1389⟩,⟨Z2364,(R Z6220 u82 82),Z2364,Z2364⟩,⟨Z3224,Z7126,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),Z4544,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5423 u26 26) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z6422,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7241 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4988 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨Z2882,(R Z6642 u116 116),Z2882,Z2882⟩,⟨Z3701,Z7432,Z3701,Z3701⟩⟩,⟨⟨Z1080,(R (R Z5183 u78 78) u112 112),Z1080,Z1080⟩,⟨Z2154,Z5918,Z2154,Z2154⟩,⟨Z3071,(R Z6799 u88 88),Z3071,Z3071⟩,⟨(R Z4064 u76 76),(R Z7553 u88 88),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z4374 u26 26) u90 90),(R Z7766 u116 116),(R u15 Z318 15)⟩,⟨Z1425,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1425,Z1425⟩,⟨(R Z2475 u44 44),(R Z6274 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7163 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1630,(R Z5484 u112 112),Z1630,Z1630⟩,⟨(R u49 Z2707 49),Z6486,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R (R Z7262 u82 82) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z951,(R (R Z5057 u78 78) u86 86),Z951,Z951⟩,⟨Z1978,(R Z5628 u112 112),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6682 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3759,(R Z7486 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z1167,(R Z5202 u86 86),Z1167,Z1167⟩,⟨Z2179,(R Z6012 u44 44),Z2179,Z2179⟩,⟨(R Z3119 u116 116),Z6837,(R Z3119 u116 116),(R Z3119 u116 116)⟩,⟨(R (R (R Z4134 u26 26) u78 78) u90 90),Z7603,(R (R (R Z4134 u26 26) u78 78) u90 90),(R (R (R Z4134 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨Z406,(R (R Z4410 u26 26) u90 90),Z7796,Z406⟩,⟨Z1479,(R Z5367 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6330 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4931 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5518 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2774 u38 38),(R Z6552 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3575,Z7296,Z3575,Z3575⟩⟩,⟨⟨Z977,(R (R Z5087 u78 78) u86 86),Z977,Z977⟩,⟨Z2038,(R Z5748 u112 112),Z2038,Z2038⟩,⟨(R Z2990 u26 26),Z6741,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3823,(R Z7510 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z1197,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1197,Z1197⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R Z6876 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4188 u78 78),Z7671,(R Z4188 u78 78),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z4260 u26 26) u86 86) u90 90),(R Z7715 u116 116),(R u1 Z43 1)⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨Z2344,(R Z6188 u82 82),Z2344,Z2344⟩,⟨Z3210,Z7109,Z3210,Z3210⟩⟩,⟨⟨(R Z484 u26 26),Z4496,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1510,(R Z5409 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z6388 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R (R Z7213 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),(R (R Z5563 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2847 127),Z6602,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R Z7392 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z1025,(R (R Z5134 u78 78) u112 112),Z1025,Z1025⟩,⟨Z2131,(R Z5857 u112 112),Z2131,Z2131⟩,⟨(R u63 Z3036 63),Z6777,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3879,(R Z7535 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4310 u86 86),Z7747,(R u65 Z130 65)⟩,⟨Z1394,(R Z5324 u86 86),Z1394,Z1394⟩,⟨Z2380,(R Z6232 u82 82),Z2380,Z2380⟩,⟨Z3228,(R Z7134 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R Z562 u76 76),Z4640,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5428 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2653 36),Z6434,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3489,(R (R Z7245 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5008 u76 76) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R Z2906 u116 116),Z6650,(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3718,(R Z7441 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z1087,(R (R Z5187 u78 78) u112 112),Z1087,Z1087⟩,⟨Z2164,(R Z5962 u82 82),Z2164,Z2164⟩,⟨(R Z3094 u44 44),Z6818,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4092 u76 76),(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z4392 u26 26) u90 90),(R Z7777 u44 44),(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5345 u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2479 u44 44),Z6286,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7170 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z678,Z4724,Z678,Z678⟩,⟨(R Z1653 u88 88),Z5491,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2732 113),(R Z6514 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R (R Z7273 u44 44) u82 82),Z3542,Z3542⟩⟩,⟨⟨Z964,(R Z5068 u78 78),Z964,Z964⟩,⟨Z2004,(R Z5647 u112 112),Z2004,Z2004⟩,⟨(R u113 Z2952 113),Z6696,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R (R Z7496 u44 44) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5206 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2185,Z6024,Z2185,Z2185⟩,⟨(R Z3123 u116 116),(R Z6845 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,⟨(R Z4142 u78 78),(R Z7638 u44 44),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z4414 u26 26) u90 90),(R Z7818 u44 44),(R u1 Z426 1)⟩,⟨Z1483,(R Z5372 u86 86),Z1483,Z1483⟩,⟨(R u113 Z2534 113),Z6342,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7193 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4937 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5524 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u102 Z2782 102),(R Z6560 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3591,(R (R Z7315 u44 44) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z982,(R Z5095 u78 78),Z982,Z982⟩,⟨(R u72 Z2066 72),Z5820,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2997,(R Z6749 u82 82),Z2997,Z2997⟩,⟨Z3831,(R Z7515 u88 88),Z3831,Z3831⟩⟩,⟨⟨(R Z1207 u8 8),Z5236,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2271,Z6146,Z2271,Z2271⟩,⟨(R u127 Z3166 127),(R Z7041 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4198 u26 26) u90 90),(R Z7680 u44 44),(R (R Z4198 u26 26) u90 90),(R (R Z4198 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4224,(R Z7692 u44 44),(R u1 Z12 1)⟩,⟨Z1273,Z5261,Z1273,Z1273⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6160 u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3188,(R Z7083 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R Z7826 u44 44),(R u65 Z446 65)⟩,⟨Z1494,(R Z5396 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6354 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7200 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4945 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R Z5531 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2801 u86 86),Z6570,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3613,Z7349,Z3613,Z3613⟩⟩,⟨⟨Z987,(R (R (R Z5103 u26 26) u78 78) u90 90),Z987,Z987⟩,⟨Z2105,Z5835,Z2105,Z2105⟩,⟨Z3012,(R Z6755 u82 82),Z3012,Z3012⟩,⟨Z3858,(R Z7521 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4272 u86 86),Z7728,(R u1 Z92 1)⟩,⟨Z1367,(R Z5307 u112 112),Z1367,Z1367⟩,⟨Z2351,(R Z6196 u82 82),Z2351,Z2351⟩,⟨Z3216,Z7114,Z3216,Z3216⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),Z4524,(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R Z1522 u26 26),(R (R Z5414 u86 86) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2594,(R Z6400 u88 88),Z2594,Z2594⟩,⟨Z3437,(R Z7231 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R (R Z5568 u26 26) u90 90) u112 112),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2866,Z6626,Z2866,Z2866⟩,⟨Z3665,(R Z7402 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z1064,(R Z5147 u78 78),Z1064,Z1064⟩,⟨Z2141,Z5867,Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z6786,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3886,(R Z7546 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4326,Z7755,(R u72 Z173 72)⟩,⟨Z1403,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7143,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4660 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5443,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),Z6454,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3498,(R (R Z7252 u44 44) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z938,(R Z5033 u76 76),Z938,Z938⟩,⟨(R u102 (R u70 Z1965 70) 102),(R (R Z5586 u26 26) u90 90),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6662 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3735,Z7451,Z3735,Z3735⟩⟩,⟨⟨Z1130,(R Z5193 u86 86),Z1130,Z1130⟩,⟨Z2172,Z5984,Z2172,Z2172⟩,⟨Z3101,Z6829,Z3101,Z3101⟩,⟨(R Z4116 u76 76),(R Z7563 u88 88),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (R Z4400 u26 26) u90 90),Z7785,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1447,(R Z5351 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6302,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z7177 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R (R Z4921 u76 76) u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,(R (R Z7285 u44 44) u82 82),Z3553,Z3553⟩⟩,⟨⟨Z970,(R (R (R (R Z5074 u26 26) u78 78) u86 86) u90 90),Z970,Z970⟩,⟨Z2025,(R Z5728 u112 112),Z2025,Z2025⟩,⟨Z2961,(R Z6706 u116 116),Z2961,Z2961⟩,⟨Z3774,(R Z7503 u88 88),Z3774,Z3774⟩⟩,⟨⟨Z1184,Z5219,Z1184,Z1184⟩,⟨(R Z2212 u44 44),Z6112,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6854,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4168 u78 78),(R Z7649 u116 116),(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4244,(R Z7700 u44 44),(R u65 Z27 65)⟩,⟨(R Z1282 u90 90),Z5265,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨Z3196,(R Z7089 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4456 u112 112),(R (R Z7834 u44 44) u116 116),(R u65 Z452 65)⟩,⟨Z1499,(R Z5401 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z6366 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z7205 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4949 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6584 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7360,Z3617,Z3617⟩⟩,⟨⟨Z1004,(R (R (R Z5110 u26 26) u78 78) u90 90),Z1004,Z1004⟩,⟨Z2112,Z5846,Z2112,Z2112⟩,⟨(R Z3016 u90 90),(R (R Z6761 u82 82) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3862,(R (R Z7526 u44 44) u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4288 u86 86),(R Z7736 u44 44),(R u65 Z116 65)⟩,⟨Z1375,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1375,Z1375⟩,⟨Z2358,(R Z6208 u82 82),Z2358,Z2358⟩,⟨Z3221,Z7121,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),Z4536,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5418 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7238 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2877,(R Z6636 u44 44),Z2877,Z2877⟩,⟨Z3684,(R (R Z7408 u88 88) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R Z1075 u69 69),(R Z5175 u78 78),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2145,(R Z5871 u112 112),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z6795 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4058 u76 76) u86 86),(R Z7550 u88 88),(R (R Z4058 u76 76) u86 86),(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4360,(R Z7761 u44 44),(R u1 Z213 1)⟩,⟨Z1413,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6268,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7157,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4692,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1621,Z5461,Z1621,Z1621⟩,⟨Z2669,(R Z6474 u44 44),Z2669,Z2669⟩,⟨Z3505,(R Z7258 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z948,(R (R Z5051 u76 76) u112 112),Z948,Z948⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5605,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3746,(R Z7471 u116 116),Z3746,Z3746⟩⟩,⟨⟨Z1142,(R Z5197 u86 86),Z1142,Z1142⟩,⟨Z2176,Z5996,Z2176,Z2176⟩,⟨Z3113,(R Z6834 u44 44),Z3113,Z3113⟩,⟨(R (R Z4128 u78 78) u86 86),(R Z7573 u44 44),(R (R Z4128 u78 78) u86 86),(R (R Z4128 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7789 u44 44),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1465,(R Z5361 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z7184 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4926 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5515 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,Z6546,Z2757,Z2757⟩,⟨Z3560,(R (R Z7290 u82 82) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z974,(R (R Z5083 u78 78) u86 86),Z974,Z974⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨Z2986,Z6736,Z2986,Z2986⟩,⟨Z3811,(R (R Z7507 u44 44) u88 88),Z3811,Z3811⟩⟩,⟨⟨Z1191,(R (R Z5227 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2223,Z6126,Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6867,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R Z4176 u78 78) u112 112),(R Z7662 u44 44),(R (R Z4176 u78 78) u112 112),(R (R Z4176 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4257 u26 26) u86 86) u90 90),Z7712,(R u1 Z37 1)⟩,⟨Z1287,Z5289,Z1287,Z1287⟩,⟨Z2340,(R (R Z6178 u82 82) u88 88),Z2340,Z2340⟩,⟨Z3201,(R Z7093 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z463,Z4484,(R (R Z7847 u44 44) u116 116),Z463⟩,⟨Z1504,(R Z5406 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6378 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R Z4955 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),(R (R Z5559 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2840 127),Z6594,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7380 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z5114 u26 26) u78 78) u90 90),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2119,Z5850,Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R Z6774 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3873,(R Z7530 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4302 u86 86),Z7740,(R u65 Z127 65)⟩,⟨Z1390,(R Z5319 u86 86),Z1390,Z1390⟩,⟨Z2367,(R (R Z6222 u82 82) u116 116),Z2367,Z2367⟩,⟨Z3225,Z7128,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z555 79),Z4548,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R Z5424 u26 26) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6426,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7242 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z885 u26 26),(R Z4989 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z5578 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2883,(R Z6644 u116 116),Z2883,Z2883⟩,⟨Z3703,Z7434,Z3703,Z3703⟩⟩,⟨⟨Z1081,(R Z5184 u78 78),Z1081,Z1081⟩,⟨Z2155,(R Z5942 u116 116),Z2155,Z2155⟩,⟨Z3082,(R (R Z6801 u44 44) u88 88),Z3082,Z3082⟩,⟨(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7554 u88 88) u116 116),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4376 u26 26) u90 90),Z7770,(R u15 Z320 15)⟩,⟨Z1427,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1427,Z1427⟩,⟨(R Z2476 u44 44),(R Z6276 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1631,Z5487,Z1631,Z1631⟩,⟨(R u49 Z2719 49),Z6494,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R Z7263 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z952,(R (R (R Z5059 u26 26) u78 78) u90 90),Z952,Z952⟩,⟨Z1998,Z5629,Z1998,Z1998⟩,⟨(R u113 Z2943 113),(R Z6686 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3760,(R Z7490 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z1168,(R Z5203 u86 86),Z1168,Z1168⟩,⟨Z2182,Z6016,Z2182,Z2182⟩,⟨Z3120,Z6839,Z3120,Z3120⟩,⟨(R (R (R Z4135 u26 26) u78 78) u90 90),Z7616,(R (R (R Z4135 u26 26) u78 78) u90 90),(R (R (R Z4135 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4411 u26 26) u90 90),(R Z7800 u116 116),(R u1 Z414 1)⟩,⟨Z1480,(R (R Z5369 u86 86) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6334,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7190 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R (R Z5519 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2775,Z6554,Z2775,Z2775⟩,⟨Z3579,Z7305,Z3579,Z3579⟩⟩,⟨⟨Z979,(R (R (R Z5088 u26 26) u78 78) u90 90),Z979,Z979⟩,⟨(R u36 Z2047 36),(R Z5749 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2991 u26 26),(R Z6745 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3828,(R Z7511 u88 88),Z3828,Z3828⟩⟩,⟨⟨Z1200,(R (R Z5232 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z6878 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4190 u86 86),(R Z7673 u44 44),(R Z4190 u86 86),(R Z4190 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4262 u86 86),Z7716,(R u1 Z44 1)⟩,⟨Z1356,Z5297,Z1356,Z1356⟩,⟨Z2345,(R Z6189 u82 82),Z2345,Z2345⟩,⟨Z3211,Z7110,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z4498 u112 112),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨Z1514,(R Z5410 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2572 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7225 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R (R Z5564 u26 26) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2849 127),(R Z6610 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z7395 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z1038,(R Z5137 u78 78),Z1038,Z1038⟩,⟨Z2133,Z5860,Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3880,(R (R Z7536 u88 88) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R Z4312 u86 86),(R Z7749 u44 44),Z141⟩,⟨Z1399,(R Z5325 u86 86),Z1399,Z1399⟩,⟨(R u102 Z2382 102),(R Z6238 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,Z7136,Z3229,Z3229⟩⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2655 36),(R Z6438 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3491,(R Z7246 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z889 u26 26),(R Z5009 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1961 102),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6652,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3719,Z7442,Z3719,Z3719⟩⟩,⟨⟨Z1089,(R (R Z5188 u78 78) u112 112),Z1089,Z1089⟩,⟨Z2165,(R Z5964 u82 82),Z2165,Z2165⟩,⟨(R Z3095 u44 44),Z6819,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4098 u76 76),(R (R Z7559 u44 44) u88 88),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z4393 u26 26) u90 90),Z7778,(R u79 Z343 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5346 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6290,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7171 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R (R (R Z4905 u76 76) u78 78) u86 86),Z683,Z683⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2733 113),Z6518,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3545,(R (R Z7275 u82 82) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z965,(R (R Z5069 u78 78) u112 112),Z965,Z965⟩,⟨Z2009,(R Z5648 u112 112),Z2009,Z2009⟩,⟨(R u113 Z2953 113),Z6698,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,(R (R Z7498 u88 88) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5207 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2186,(R Z6104 u82 82),Z2186,Z2186⟩,⟨Z3124,Z6846,Z3124,Z3124⟩,⟨(R Z4146 u78 78),Z7639,(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4415 u26 26) u90 90),(R Z7820 u116 116),(R u65 Z434 65)⟩,⟨Z1490,(R Z5391 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6344,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z7195 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),(R (R Z5525 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2787 102),Z6562,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3594,(R (R Z7317 u88 88) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z983,(R (R Z5098 u78 78) u112 112),Z983,Z983⟩,⟨(R u102 (R u72 Z2072 72) 102),Z5823,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨Z3002,(R (R Z6750 u82 82) u88 88),Z3002,Z3002⟩,⟨Z3832,(R (R Z7517 u44 44) u88 88),Z3832,Z3832⟩⟩,⟨⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6148,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3175,(R Z7042 u82 82),Z3175,Z3175⟩,⟨(R (R Z4200 u26 26) u90 90),(R Z7681 u44 44),(R (R Z4200 u26 26) u90 90),(R (R Z4200 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28702 ok28702)
