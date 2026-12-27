import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 126456052375686) (lf 1135019264605519912) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829174300683) (lf 1044957718492545036) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584210991) (lf 9002857866071852417044) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620331187) (lf 136347495596076) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12396716465226540220432) (lf 1004413780195098684) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 1044942877098836010) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 117660227125306) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 118754504335448) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 990895278289190972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 9298023790048298139676) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 9298276018015710412876) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 666609716033650700) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 1098997064119713880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 873778601320824964) (lf 3195211) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 129204361715851) (lf 95662343831596) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 972858889748545556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 6789167522324991524902) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 81000834017453136196747268) (lf 3424633) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622771) (lf 117659421818926) (lf 12416622771) (lf 12416622771)) (node (lf 8929206034056095482002) (lf 122609640964178) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 891820490304831538) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147925139) (lf 9298077826646756917264) (lf 12147925139) (lf 12147925139)) (node (lf 33539064422427) (lf 1135012667535818816) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718556701) (lf 7969624018563054534664) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 972886384317235270) (lf 1056891) (lf 1056891))) (node (node (lf 846763051944411276) (lf 138548935098396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568160) (lf 16912449620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959)) (lf 3490065))) (node (node (node (lf 1543577607) (lf 3293523) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 927841584031383596) (lf 11745452175) (lf 11745452175)) (node (lf 120960038027460) (lf 122608701227050) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 8560136018197622521894) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 16443220149) (lf 119858847760436) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415315) (lf 1004423676470984774) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 8117414170323392626744) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429905047) (lf 85766739132444) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 981897974504865864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 882803392626704392) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 134153572876368) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 810743593928343592) (lf 1269903) (lf 1269903)) (node (lf 125358017388738) (lf 138555109113976) (lf 125358017388738) (lf 125358017388738)) (node (lf 1117024664621465828) (lf 945863683283238924) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 40134926016521) (lf 40134926016521)) (node (lf 16107552912) (lf 1135012667535654956) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 122607492759602) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 882806693443338282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 8043483056850111528976) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 127550328922192) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255135803) (lf 8560262128882793775160) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 927853679062138956) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 107761266982920) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 108858899562566) (lf 17249050873) (lf 17249050873))) (node (node (lf 1474692) (lf 918839882200645672) (lf 1474692) (lf 1474692)) (node (lf 963883583311200390) (lf 972852292678778888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1126030764498567338) (lf 1098955282677858316) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162419)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 131948912214056) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1004393986301149204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 945863683820109844) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1117012562409111596) (lf 1482805) (lf 1482805)) (node (lf 63228026183699) (lf 990895278490615868) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1044928579018293290) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 105562780467216) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 105558754000960) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 120953527591004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 8117513251714218213436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1080949679992668188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 119860592590926) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 882796795825274892) (lf 7047274567) (lf 7047274567)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099466) (lf 11677319212) (lf 128655344099466) (lf 128655344099466)) (node (lf 44535388921869) (lf 1044957719029415956) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323209296) (lf 882803394639970342) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996995733) (lf 837768492375031860) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327672045651) (lf 122610312052828) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 972885283597647922) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648923) (lf 9298140903429819285568) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788972978204) (lf 882796795556839432) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 1098987173883838534) (lf 1007727) (lf 1007727))) (node (node (lf 990895282651824268) (lf 100059182366760) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11806492703664705568800) (lf 119861129461846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454243881) (lf 8560117989505461846028) (lf 62129454243881) (lf 62129454243881)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 1116992771199516716) (lf 16040452239) (lf 16040452239)) (node (lf 990904631520952460) (lf 1044957720505810986) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315699) (lf 945863685028069414) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 138546786959395) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 9297996782744185028662) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 945866978798223434) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 891820490707484728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376969) (lf 1116978477548240924) (lf 12416376969) (lf 12416376969)) (node (lf 35738222026797) (lf 119852807913544) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 6936804508817045258248) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 115461875138642) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 918833285130780712) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 105015306608690) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 107761535647756) (lf 136355549880550) (lf 136355549880550)) (lf 3424553))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 119852807815212) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 122608701341752) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 882808892466626602) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389081661512712200) (lf 918813493921382416) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 864793387868880954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776150) (lf 972892974609006674) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 891820490975920188) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 13690896460) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 1044942874817134600) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 1044946171204337738) (lf 17249018049) (lf 17249018049))) (node (node (lf 15302295684) (lf 1135012667535654952) (lf 15302295684) (lf 15302295684)) (node (lf 48933703852103) (lf 666609717040283660) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930605) (lf 8560054943508725055508) (lf 68727060930605) (lf 68727060930605)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 14630469672) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 107762072412180) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 107762072518676) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3195253) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 1117024657037197356) (lf 64325524299827) (lf 64325524299827)) (node (lf 102158438020456222074355730) (lf 1099000917242314812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 1098971775352274986) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 9664266256) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 1135012667535720512) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294605) (lf 127558314983528) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719037) (lf 8560280145480326545468) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230805) (lf 112160655638556) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 9298239990318203011150) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 882798994848563212) (lf 16040927463) (lf 16040927463)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 98960878764076) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625501773) (lf 107764958674982) (lf 59929625501773) (lf 59929625501773)) (node (lf 140753663541480) (lf 882806693174902822) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 9298023803242437673012) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076821) (lf 13154222175) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554777) (lf 1098986073164251186) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237139) (lf 131951059927056) (lf 1237139) (lf 1237139)) (node (lf 138001394393243) (lf 9150666030031676768320) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053652125) (lf 747672312182259720) (lf 139103053652125) (lf 139103053652125)) (node (lf 909407) (lf 1044946177378549834) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 112155286667304) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 9150666042126304673878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 846753701128798220) (lf 66528037642281) (lf 66528037642281)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 12482723884) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 846774592856358962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 1044926379995037734) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222795) (lf 1117004865827602499) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 9298023804341949300790) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1004423676739420234) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 972885284000301112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563844233) (lf 85766739165212) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860085) (lf 138546787287112) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 828737105475076104) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 118760410021976) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 999903581216882830) (lf 100060390408232) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 56630687883271) (lf 115461539487826) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 990868890010124300) (lf 7315742795) (lf 7315742795)) (lf 3260715))) (node (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 102816619602099) (lf 138546787188780) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434513) (lf 990893079467360312) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298276040563618513076) (lf 8560136020396645777450) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 79724123619464) (lf 918813493921415184) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813353) (lf 9150449853951027707962) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1044950569250971730) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 972885284268736572) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187765) (lf 8043744298613848326220) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315726437) (lf 1044909887320621064) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 1098993765584617552) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 589864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 122608700981260) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623630630956) (lf 801722102901522452) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 16912449576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478226456770) (lf 1004413777510744084) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 945837291111841812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217805837) (lf 3342709) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 918829986596061230) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970954113218) (lf 122609104093258) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 846774591849726002) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645083369476) (lf 918813494458548240) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1116998273120780468) (lf 113262583201856) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398229021) (lf 6272523563778688778248) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975676) (lf 1098981670956924988) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386137229) (lf 117658213859356) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 1117012562409111636) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047)) (lf 3375377))) (node (node (node (lf 1220741) (lf 3162451) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1135006070465789996) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1004423674323501094) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 828753598149492774) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379338) (lf 3359103) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622741) (lf 112162266251316) (lf 12416622741) (lf 12416622741)) (node (lf 48934106587207) (lf 909835982755938374) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 7305757431078695960632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 810733698323644444) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1080976068271767624) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 7305676339897124077576) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 118760409858128) (lf 2105583) (lf 2105583))) (node (node (lf 778263) (lf 360488) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 9150666044325327929434) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 9002857861673805905932) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 918839882200645676) (lf 16174669969) (lf 16174669969)) (node (lf 131405532717199) (lf 1004423675128807474) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 6936777505910978658346) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 14631329882) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1116992771199664182) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 122609103372362) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 1098986073566904376) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118757323341960) (lf 1116978477548273692) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738221977645) (lf 16643981384) (lf 35738221977645) (lf 35738221977645)) (node (lf 876611) (lf 8560136001704948105224) (lf 876611) (lf 876611)) (node (lf 8658067521) (lf 1098999268511744092) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 102259413696552) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 1004384089891045384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 8117540246923703418892) (lf 16040943787) (lf 16040943787)) (lf 3359023))) (node (node (node (lf 5033271307) (lf 3260781) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 1117004865827602476) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843385361) (lf 1099000916973879352) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982748852) (lf 107763548684330) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570453523) (lf 1134986279256424464) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 112162668904506) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 1099000918718709842) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 1098986073835339836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 7527136358968959959068) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 8855419052257054507084) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241477) (lf 972852293551194120) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 1099005860212703312) (lf 3285391) (lf 3285391))) (node (node (lf 127005338427527) (lf 112155823800360) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 972854491702034444) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623227781164) (lf 882806691966943252) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3473723))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 13825065000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918146) (lf 76973062479884) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927759) (lf 891820488291565588) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177462849682) (lf 138546787287084) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12396716465226540187664) (lf 122608163618876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986667575) (lf 107763548913706) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 7527091316375616405520) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242388008) (lf 119859250413626) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138003407790235) (lf 1099000919121363032) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419772) (lf 1044938474622943292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 918820090991411228) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 13825114190) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 6272640659568023879692) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1099005860212736104) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 102266259726474) (lf 918829986595848236) (lf 102266259726474) (lf 102266259726474)) (node (lf 1679437) (lf 990873288258060308) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 6936741474914936373286) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136398098436) (lf 3449251) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973740181) (lf 119858445107246) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076883) (lf 118760409915480) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 909834888814346290) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626131) (lf 113259361976336) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 117660629778496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 8559919828922833928200) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 990900782826750022) (lf 1056879) (lf 1056879))) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 1117024657037197396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 882806691430072332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 100061195714604) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 122606955659306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 846767996659007526) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 4496654376) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 131953475846196) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1044957722384859206) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 8560136028093227171896) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10134659209) (lf 918820090991149084) (lf 10134659209) (lf 10134659209)) (node (lf 9224227823600260169882) (lf 13825065032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 801715505831755784) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 972892981387001938) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 819754091852234792) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 9298276037806919712880) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 972885281047511052) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260711))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 112155286896684) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 1099000916571226162) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 828755795293700138) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389073414974177288) (lf 85771570872336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 119858981978166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495457864) (lf 127558314950736) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980599027) (lf 972878681830260792) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 9297969746852769595420) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 113263388508236) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 945863683014803464) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 8560262136579375169606) (lf 17249050865) (lf 17249050865))) (node (node (lf 1867956) (lf 12885426216) (lf 1867956) (lf 1867956)) (node (lf 1035941177349128326) (lf 1044909887320743944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722712141) (lf 882796796362145812) (lf 62129722712141) (lf 62129722712141)) (lf 3195187)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 136347495596072) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 1004396185324437524) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 972885281584381972) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3506545) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 16107044908) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222141603906) (lf 1004423675799896124) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 93465736773674) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 918813493921644560) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 963875879145504832) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 122610311331932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 8560262131081817030716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 1116978477548503068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 131955220676686) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422538) (lf 819754091852234796) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59929625469003) (lf 81371108990996) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132188991568) (lf 801731998506172454) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 102266661453876) (lf 134702859460787) (lf 134702859460787)) (node (lf 51132995624981) (lf 127556503011391) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 990899682107162674) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626117) (lf 8855401004873196158992) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393267) (lf 131954281152576) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766861) (lf 747672310303211528) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007711) (lf 111063828398154) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 102258474057768) (lf 270359) (lf 270359)) (node (lf 12953559225) (lf 131955757547606) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755017) (lf 828739304498331660) (lf 66527500755017) (lf 66527500755017)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3227993) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 102259413696556) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960037978252) (lf 93465736896554) (lf 120960037978252) (lf 120960037978252)) (node (lf 16309182643) (lf 1044942876830400550) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 138546787147820) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 864791188845625398) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1004418179181199434) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 909834889216999480) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563860617) (lf 1134992876326158364) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026781) (lf 688200) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 882806691161636872) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 1098993770953605202) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 98961684070440) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 105015709261880) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880548) (lf 1098986070614114316) (lf 136355549880548) (lf 136355549880548)) (lf 3162411))) (node (node (node (lf 9740205152083120300038) (lf 3211625) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 32439284441139) (lf 589868) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 1004413779926663224) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 7305757423382114566186) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 9664004112) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 7527136375461634375738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1004421478253002834) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 909834889485434940) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 837755297430192156) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 1080976068271833164) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 107761267212296) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 972888577434910794) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 112155286896680) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1004384090159480844) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 6789203541226405904404) (lf 62129722466349) (lf 62129722466349)) (lf 3326259)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 1135026961187029032) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 122608701046804) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 1098986071150985236) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3228021) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 1135039055815114796) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 108864805265478) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 6936804531906789441586) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1080943082922901520) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 112163071557696) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605909) (lf 1099005867393450088) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 9003002003250161090620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186381) (lf 113260167282716) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 981902372551442516) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 765688907835981836) (lf 16577798375) (lf 16577798375)) (lf 3260685))) (node (node (node (lf 10000375941) (lf 3260753) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 98961684070444) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132727140365) (lf 107763280371750) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990771) (lf 828753596270444582) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 3441021) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685090997) (lf 98961684234292) (lf 12685090997) (lf 12685090997)) (node (lf 64327403610133) (lf 14966882412) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554745) (lf 1044932977064804402) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237127) (lf 136349106503696) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 9298276011418640646208) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944780) (lf 6789167505832317108232) (lf 138553297944780) (lf 138553297944780)) (node (lf 115457138689183988937637950) (lf 111063828627530) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 113254932512808) (lf 221199) (lf 221199)) (node (lf 581699) (lf 131956025983066) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 7969840193544191967244) (lf 62129453998121) (lf 62129453998121)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1116994970222805036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 107764085678130) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 8560262118987189125158) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 13826023502) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 918834384642572342) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1044946171204460618) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 990899682509815864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139157) (lf 918820090991181852) (lf 14564139157) (lf 14564139157)) (node (lf 33539064438813) (lf 14362001480) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 882808890184925192) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1098997069488488536) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 918834384642424872) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 118760074371160) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 1044912086343876620) (lf 7315742763) (lf 7315742763)) (lf 3309867))) (node (node (node (lf 79174032212100) (lf 3178861) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617462112403) (lf 927853678659469356) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418185) (lf 1004423675531460664) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135043461982863540) (lf 9002857878166480322602) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1204243) (lf 927820693310373904) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9298023806540972556346) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1044957723190165586) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 990899682778251324) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 9150422815860589019164) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 117661435084876) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 74774039101448) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 118754504278096) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 131948912115752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 891789698409218060) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 8117369114535909539860) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 1135039055815114792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 122605479264276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 990873288056635412) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325524299797) (lf 95663149350958) (lf 64325524299797) (lf 64325524299797)) (node (lf 981902380672499858) (lf 13154115664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393817) (lf 8117414167024857743410) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 83418980840616371454885892) (lf 7896125277042280857616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 963875879145603136) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 6789032397843495747592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606779068) (lf 909835989533933638) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572181645) (lf 119857237147676) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1135026961187029076) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 6936777489418304241676) (lf 16040911015) (lf 16040911015)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3195219) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 864791188308672556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 1044926379995160614) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 882808892198191142) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095354028164) (lf 3383707) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443187381) (lf 113261777895476) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215151126) (lf 1004418178912763974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283625) (lf 7453331383668640809016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 819740897712603164) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1117004865827602504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763637916) (lf 7453250292487068925960) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105567) (lf 120959433146448) (lf 2105567) (lf 2105567))) (node (node (lf 778255) (lf 131948911886376) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 9298276025712291807322) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 891820487754694668) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817425) (lf 105558753935404) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 1044932977064927282) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389300) (lf 882803394908405802) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7600842263877932630150) (lf 702640709391581200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 9150503894947532996662) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1099000918181838922) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 909828287046959160) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059732) (lf 1134992876326191132) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738221977629) (lf 16912449608) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 846751503984590856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 127556503044200) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 102260219002920) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 107761267105800) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 8560262104693537964044) (lf 16846250187) (lf 16846250187)) (lf 3457327))) (node (node (node (lf 5033517067) (lf 3309933) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 1135019264605519916) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716465226540220488) (lf 107764756766780) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023543) (lf 945863685296504874) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 7527055287578597376016) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 9298077849736501100602) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733373595) (lf 990910671653404760) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 891816085681651772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 864776895999770652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 131955086458956) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908965) (lf 1044909887589253128) (lf 1908965) (lf 1908965)) (node (lf 3293443) (lf 8560280160873489334360) (lf 3293443) (lf 3293443))) (node (node (lf 100067236438150) (lf 13690830888) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333745161) (lf 990868890211549196) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211051) (lf 9002839851673342902292) (lf 7584211051) (lf 7584211051)) (lf 3506491))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 1135020364117164072) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 122604942622732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 909834886801080340) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376486105234) (lf 14362001452) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12396716465226405969936) (lf 1004418178241675324) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712130803) (lf 1098986072627380266) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 138550948364346) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 1044956066809110620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 103361341423676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 85767544700956) (lf 51131384569869) (lf 51131384569869)) (node (lf 864795044787683484) (lf 1135020364117213262) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7449944167) (lf 6789149493632830849036) (lf 7449944167) (lf 7449944167)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 128655344124075) (lf 927837185984806956) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132727140427) (lf 1004423673115541524) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577312605488510992464) (lf 882798996593393702) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321394720907) (lf 3473785) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025331) (lf 7527091336166825705524) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 122610043617368) (lf 64327403610195) (lf 64327403610195)) (node (lf 66527500640313) (lf 107764085555250) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 9664364560) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 9150548936441364922432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043788) (lf 6567707497755597504520) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056863) (lf 1044943978355294278) (lf 1056863) (lf 1056863))) (node (node (lf 990895282651873428) (lf 9298275991627431346204) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96718788228421268288241696) (lf 1135039055815114836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 828739302619283468) (lf 1908841) (lf 1908841)) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 12214255660) (lf 11745419407) (lf 11745419407)) (node (lf 112713499443340) (lf 1004418177033715754) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880243) (lf 909834888009039910) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 98960543219752) (lf 5301739535) (lf 5301739535)) (node (lf 16443154581) (lf 136351522422836) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415303) (lf 108858899685446) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 846777892263657528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416376981) (lf 10469310492) (lf 12416376981) (lf 12416376981)) (node (lf 1548349) (lf 1080977167783411784) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7748434226463977652232) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 990907379896516690) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 837768490630152232) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 105013293342740) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957033582820) (lf 990899679557025804) (lf 131957033582820) (lf 131957033582820)) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 113254932742188) (lf 131954281660560) (lf 131954281660560)) (node (lf 8781650092016033906830) (lf 1004406083345154104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 7969822195638356869162) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728588) (lf 79167790317584) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510664) (lf 14966161488) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599019) (lf 1044936275868319800) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 7084369465202851627036) (lf 6107144219) (lf 6107144219)) (node (lf 33538661785629) (lf 9298086866831360507980) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 972885280779075592) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 1044943972449714246) (lf 17249050817) (lf 17249050817))) (node (node (lf 1867908) (lf 1080969471201902632) (lf 1867908) (lf 1867908)) (node (lf 1035945575395639430) (lf 1044957718224109576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722712109) (lf 882798995385434132) (lf 62129722712109) (lf 62129722712109)) (lf 3227955)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 1333096278779019272) (lf 138546787287080) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129206509478091) (lf 1004400583371014164) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194287) (lf 990899680093896724) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3539313) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 16643981356) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438002440724053245970) (lf 103361341546556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8560262121186212380714) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 79170474934288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 12885491776) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1099000919389798492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 972880880853516348) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 1134992876326420508) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898681500) (lf 136353267253326) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6912794663) (lf 9002758782482003574796) (lf 6912794663) (lf 6912794663)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 837768490630152236) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688525) (lf 122605479493652) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194345) (lf 8560090982201348735014) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170901) (lf 7527136372163099492404) (lf 12148170901) (lf 12148170901)) (node (lf 64327135158293) (lf 127556503011423) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 1044942877635706930) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 119856431841296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916399583387) (lf 136352327729216) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733389981) (lf 7969741112153366380552) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 972888583340490826) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 105557411594280) (lf 270351) (lf 270351)) (node (lf 17248559293) (lf 136353804124246) (lf 17248559293) (lf 17248559293)) (node (lf 66527500754985) (lf 882808890453360652) (lf 66527500754985) (lf 66527500754985)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 918836583665713196) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 122606955888682) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 107763280478246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 113254932742179) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 7527136373262611120182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 972888576562495562) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 107764488208440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 810733698323677212) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311931) (lf 131948912214088) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 828737103596027912) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 990910678431400024) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 12080021544) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 105015977697340) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 7969903243938975268876) (lf 1925227) (lf 1925227)) (lf 3195179))) (node (node (node (lf 9740205152083120300036) (lf 3228009) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92487031301390908245950482) (lf 131948912115756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 122607895183416) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664461493) (lf 846770193803214890) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956873) (lf 810727101253910544) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 864793388674187322) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 990907373118521426) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 107764756643900) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 7527109337371195686940) (lf 12550643867) (lf 12550643867)) (node (lf 95509714816837451367415836) (lf 1117004865827668044) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1089999768121016514) (lf 1098986070345678856) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162371) (lf 990907372917112912) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 113254932742184) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 1004403881369075724) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 6936777493816350752788) (lf 68726792233005) (lf 68726792233005)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 32438613270539) (lf 16107044904) (lf 32438613270539) (lf 32438613270539)) (node (lf 129207314800843) (lf 891794096455729172) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 909808493958610964) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 3277173) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 1135043453861691436) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410953375891) (lf 122608835657798) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 9002839868166017318962) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 1116971880478736400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 9150503900445091135552) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 134155384815724) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 1044938474891575356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 10469670940) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 14362001492) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 7969759128750899150860) (lf 15638257863) (lf 15638257863)) (lf 3293453))) (node (node (node (lf 1155205) (lf 3293521) (lf 1155205) (lf 1155205)) (node (lf 1351112876580225036) (lf 963869282075574316) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 59928820162573) (lf 122608701194278) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 7969822193439333613606) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447573) (lf 12080185396) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045589) (lf 134153572876383) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456473) (lf 1098976173398556722) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1499287) (lf 138548129792016) (lf 1499287) (lf 1499287)) (node (lf 138001260109995) (lf 112155823800392) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510666272924) (lf 6936741458422261956616) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105595) (lf 1098989372907094090) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 5637505064) (lf 778267) (lf 778267)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 8560136003903971360780) (lf 66527500509225) (lf 66527500509225)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 1135009369000722476) (lf 12953444497) (lf 12953444497)) (node (lf 131405532717255) (lf 122608701292594) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 9002983976757023670310) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 1597524) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 100061195862070) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 1044957722653294666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 1044942878038360120) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139145) (lf 85767544471580) (lf 14564139145) (lf 14564139145)) (node (lf 68723570860077) (lf 14630469704) (lf 68723570860077) (lf 68723570860077)) (node (lf 843843) (lf 7305757404690416893960) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 1044956072983199836) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 12214255656) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 120959097626716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 76973062357004) (lf 7181262891) (lf 7181262891)) (lf 3326251))) (node (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 112155823800364) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 1044936275599810616) (lf 44535388905489) (lf 44535388905489)) (node (lf 1117027414004498612) (lf 891820489767960618) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422724115) (lf 79170474704912) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 102260219117626) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 115455969452114) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1044942878306795580) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 9297996768450533867548) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 8855401037858544992332) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 9002956938666584981512) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1098999263142838352) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360903) (lf 136347495497768) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 122604942393356) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623630434348) (lf 801722104780570644) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3178809)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 1135043453861691432) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 945837291984273428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 1098959680724140052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716799950966136882) (lf 11677532206) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089988771729391762) (lf 14966882384) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122665) (lf 846774593728774194) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981059645553156100) (lf 8043699229632225706000) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064487979) (lf 12885590080) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 6936606350433440595976) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054572732) (lf 108864805142598) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719730837) (lf 131951865233436) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 16107044948) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 882803392895139852) (lf 16577781959) (lf 16577781959)) (lf 3440913))) (node (node (node (lf 1613957) (lf 3227987) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594819598) (lf 100060390408236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849485) (lf 1004403883382341674) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 7305757421183091310630) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379332) (lf 3441023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025301) (lf 12080283700) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 972886377539240006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283609) (lf 846777890384609336) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 837755296490520604) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1135019264605519944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297830044) (lf 765686708812726280) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105535) (lf 127556503011408) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 136347495268392) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 909834886264209420) (lf 136905372803303) (lf 136905372803303)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 12886327440) (lf 12885426220) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998051014) (lf 1044957721042681906) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434528969722038816768052) (lf 801734199408476202) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187857) (lf 702640711539064848) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 113261912113206) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 122609640030288) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 1044936275599687736) (lf 8389615707) (lf 8389615707))) (node (node (lf 118759605059720) (lf 7084360458003596869660) (lf 118759605059720) (lf 118759605059720)) (node (lf 68723839311925) (lf 1135039055815114824) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 891820487486259208) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 1099005865581510760) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 1135009369000722472) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 122608700948488) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 972854492574449676) (lf 16846250155) (lf 16846250155)) (lf 3506479))) (node (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 13825065004) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396576851988690042896) (lf 122608701374524) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 972885283060777002) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 810727102596153360) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 12482936890) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855819) (lf 1044953867785855064) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 8560181066288524214332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 138552156323916) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1044953868054364248) (lf 3318163) (lf 3318163))) (node (node (lf 126456052433063) (lf 1080976068271767592) (lf 126456052433063) (lf 126456052433063)) (node (lf 12101532535098593320968) (lf 1004423672578670604) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7584211047) (lf 882808890990231572) (lf 7584211047) (lf 7584211047)) (lf 3178813))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 688168) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 1099000914021089292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 107762072289300) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322962) (lf 14630469676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033618231379) (lf 972880879981101116) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 8560181056392919564330) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 7527109330774125920272) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 1044957723861254236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 1098981670956695612) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 10469572636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730676) (lf 117661569302606) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7986815079) (lf 6936723446222775697420) (lf 7986815079) (lf 7986815079)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 128654538793098) (lf 95663149137964) (lf 128654538793098) (lf 128654538793098)) (node (lf 59928820162635) (lf 1044916484390510612) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323242064) (lf 9002776811174164250662) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112709673787531) (lf 3539321) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685058227) (lf 100067638165556) (lf 12685058227) (lf 12685058227)) (node (lf 48933972369429) (lf 120959433171036) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950943320) (lf 945863685833375794) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12147990677) (lf 1080943082922999824) (lf 12147990677) (lf 12147990677)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839352759550854397980) (lf 882786899952041992) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1007735) (lf 108864805371974) (lf 1007735) (lf 1007735))) (node (node (lf 990895282651873420) (lf 98959536521256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601568) (lf 1135043453861691476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 7969822179145682452492) (lf 66528037642343) (lf 66528037642343)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3178841) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 1080963973643681836) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027404) (lf 1004423674591936554) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315731) (lf 107763280248870) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 4832198691) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 122609103142986) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 9002857885863061717048) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860629) (lf 1080949679992406044) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026805) (lf 117653516222536) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1044950575425060946) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 98960878764072) (lf 1237135) (lf 1237135)) (node (lf 1026932878448541828) (lf 105014769737770) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 1044942875085570060) (lf 136355080093924) (lf 136355080093924)) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16107700368) (lf 5637734444) (lf 16107700368) (lf 16107700368)) (node (lf 44535523156041) (lf 107764488331320) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028069) (lf 828755797172748330) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512728584) (lf 79169669365776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 9298276005921082507318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 134155384815696) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 1098979471933669432) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 9150404801462079504412) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 963882476215369804) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 990899679288590344) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 972888576092667978) (lf 17249018097) (lf 17249018097))) (node (node (lf 15302295684) (lf 1116998268757737512) (lf 15302295684) (lf 15302295684)) (node (lf 8486466157489704943750) (lf 74774039224328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 7453250299084138692628) (lf 68727060930637) (lf 68727060930637)) (lf 3277107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122668064743432) (lf 14362001448) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813212455051) (lf 846758100181942292) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 1044942875622440980) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 16912449580) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020455122562727954) (lf 122608163848252) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 972870985248866346) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 981863889644355600) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1116998268757803072) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 127550597431391) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9002983988851651575868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186389) (lf 918820091528314908) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 138552290541646) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 6789167508031340363788) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195149))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 864790088797028396) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710733) (lf 1099000914557960212) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952553) (lf 6936804525309719674918) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 105565196386356) (lf 16443154611) (lf 16443154611)) (node (lf 64327672078421) (lf 127558315704424) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554793) (lf 107764085784626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 8855419019271705673744) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 138551351017536) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 8560036922513145774088) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 990902981850005578) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 4832198696) (lf 778273) (lf 778273)) (node (lf 17248559289) (lf 138552827412566) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642313) (lf 7305757406889440149516) (lf 66528037642313) (lf 66528037642313)) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 102260219002924) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 1099000916034355242) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1098986072358944806) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 13691805772) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1004421477716131914) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 945863686236028984) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416360585) (lf 864776894657429532) (lf 12416360585) (lf 12416360585)) (node (lf 33539064504349) (lf 136347495596104) (lf 33539064504349) (lf 33539064504349)) (node (lf 827459) (lf 7969822176946659196936) (lf 827459) (lf 827459)) (node (lf 1958079) (lf 1044953873959944280) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 1135006070465789992) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 13154902111) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 972854491232206860) (lf 7449976939) (lf 7449976939)) (lf 3244331))) (node (node (node (lf 9731907719) (lf 3260777) (lf 9731907719) (lf 9731907719)) (node (lf 92487031319405306755432466) (lf 136347495497772) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523123217) (lf 1004418177973239864) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135043461982863588) (lf 7969840210036866383914) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731940489) (lf 79169669398544) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 1004423677276291154) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 945863686504464444) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 837755298235498524) (lf 14698127515) (lf 14698127515)) (node (lf 95509714830349899516968988) (lf 1135019264605585484) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 891787500258377736) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1044950569250865232) (lf 3187075) (lf 3187075))) (node (node (lf 30239321546759) (lf 5637734440) (lf 30239321546759) (lf 30239321546759)) (node (lf 57730333745223) (lf 107761535541260) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630988) (lf 882803393432010772) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 16643981352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 8560199058696801173524) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524332597) (lf 98967723868206) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605092909203) (lf 111063828521034) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 882808893003497522) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645553156114) (lf 7600977371862391160848) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16711688377) (lf 9298077853035035983936) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 6124949611188743929864) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975708) (lf 9003056046445689634876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730843) (lf 1134992876326518812) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581247) (lf 14630469716) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 8560054939110678544396) (lf 15638257831) (lf 15638257831)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 1351139265865949196) (lf 12080021548) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 59929625468941) (lf 990883183862710310) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219))) (node (node (lf 918813498284261508) (lf 3539325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859493557) (lf 1135006070465953844) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 134155385471092) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 882808893406150712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 85764860084252) (lf 1761431) (lf 1761431)) (node (lf 138001260109979) (lf 13690830920) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944732) (lf 882798994580127752) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 115461874925648) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 117653515894824) (lf 188431) (lf 188431)) (node (lf 680003) (lf 138553095848026) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 846753703007846412) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 105557948629036) (lf 16174817455) (lf 16174817455)) (node (lf 113813078204559) (lf 1004418177570586674) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 1044926380263669798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 12214403126) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 111057922941002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 107764488437816) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101165137297544) (lf 10469343260) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570860061) (lf 16107044936) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 846751502105542664) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 120959433277532) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 864793387331960872) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 666607518017028104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1098955282677628940) (lf 16040943819) (lf 16040943819)) (lf 3391789))) (node (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 102816485367955) (lf 13690830892) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418129) (lf 122607895412792) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135041812513980596) (lf 909834888277475370) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570207763) (lf 9664036880) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1135009369000837178) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 122609640243282) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 107764756873276) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 864776895194464284) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665309) (lf 119860458373196) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 8560262102494514708488) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 127550597431376) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 138546787188776) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 1004418175020449804) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824868412175078228012) (lf 6936804515414115024916) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359035)))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 810743593928343596) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1004418175557320724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722695761) (lf 1044916484659019796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 11677630510) (lf 103916265447603) (lf 103916265447603)) (node (lf 1089990970752647314) (lf 115461875032146) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 9002857882564526833714) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 112159850332176) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232307) (lf 1116998268757901376) (lf 67624059232307) (lf 67624059232307)) (node (lf 51132995575837) (lf 882782501905465352) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609204125884) (lf 945864786552963142) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730829) (lf 136349911810076) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 16643981396) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 801717706734059532) (lf 16577781927) (lf 16577781927)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3277139) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 918834384642424876) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 107763548807210) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 8117414160427787976742) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 12685058197) (lf 117659824472116) (lf 12685058197) (lf 12685058197)) (node (lf 119311441748167) (lf 990900776048754758) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 7969840217733447778360) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 864776894657396764) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 113255335444552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 7969759126551875895304) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 13154222160) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 138546786959400) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 138554572243056) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 107761535418380) (lf 136905372803301) (lf 136905372803301)) (lf 3211559))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 22541129293831) (lf 22541129293831)) (node (lf 16107700398) (lf 1116998268757737516) (lf 16107700398) (lf 16107700398)) (node (lf 999912930287337614) (lf 97863783407666) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676543674628493180980) (lf 6936804527508742930474) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 702640712344371216) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 12214501430) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882121) (lf 122610311200848) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 101162318168120) (lf 8389615675) (lf 8389615675))) (node (node (lf 118759605043336) (lf 810733699665920028) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738221912093) (lf 1135043453861691464) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 909834885995773960) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 134153572876396) (lf 8657969217) (lf 8657969217))) (node (node (lf 15369412741) (lf 105557948629032) (lf 15369412741) (lf 15369412741)) (node (lf 1035945575865442498) (lf 891787499385962504) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 990868891083964428) (lf 15772246187) (lf 15772246187)) (lf 3522863))) (node (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 837769598330101906) (lf 688172) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 101553901283135817486237712) (lf 891816086688284732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 990899681570291754) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 7527082309176361648144) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 1135009369000935482) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 1044957723592818776) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 909830486070214716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 9150449837458353291292) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472885) (lf 9150666036628746534988) (lf 139101174472885) (lf 139101174472885)) (node (lf 2007269) (lf 882786900220477452) (lf 2007269) (lf 2007269)) (node (lf 3326211) (lf 9003056061838852423768) (lf 3326211) (lf 3326211))) (node (node (lf 126455515504774) (lf 1117004865827602472) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033081294923) (lf 1044912086343999500) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 846758099175309332) (lf 7584211023) (lf 7584211023)) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p31010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a1efc3bb07bd0f861dd83e0883b0ef420e441f877a107a24fc3bf093d133e2a484ce89a3152426843b1872e0ec27cfc60b1f3d14362a3850c8a13151c28445078a8e141a285c5470a153e5e1de8f96a1b30eec86c50d1861e4342850c3bf2141410e2bf90429faf15247eb4fe387363f8a413c03b104d439607a826d2076046a3d6c8590f5a0462338c5770b86159c33847c991461f223f8c8a30fe1438e0b681a083cf07ec0fe80110aba079a866d0cd1c9d438612090df810a089a86ed05d112d436e2cf85970da109463a8825103a1436602c85a107cd435e37486e3050d435606a80d10041434e00b856303c943461cd868b026a0b9a867d0cf094a12cc70450cf9e8612b4705449d877e1272866ce49095a378a865c02f214643262ae81e4a18f165c7dc8011040143162568f44a18712b47a347b982ee03240e846e1901e1ee20b3c1670dc2121c27750c18dd20cf285fc4dd141d0f1601883c4a17b152427450bb8b2e171a85cc6090c0e15b285bc39b026a0b8a450c8a3114142d6123862d04bd42ce2c09050a163384c7a984a71e95427639b873f0e2d1276325849c94a7294c4bf89730692256224ec10b0939294e84e8a5f0696294a7edc0371fb50cfe1cc833ea15f06fc0ab50ad8ba601dc2ad821710ca1f5640187d4878f10e41e350ab8396055a854c101093d429e84f90a2a14b1ce438d50a3809a0802850c5470a92126284fc59f0b361d42136c1dd04d942761a9835f15e1426e1df810109394266374833ea0031d8c80050978eca0ec284ac3bf0939424e2c480450b7601a4848c8710f1321643c44f958e961d247ca508f826a0ba2846c3bb0b2a0f8a845cf291e6a113c7a050898b2e07f2843c39706fe0ec2842c0c30479420e1bd853120fd0d061cc8340a1030e643748340a0ff05b40d3507d8bbe0234114507b8afe0abc0f450798ba6175479950778c2a18442b6498383b601dc10c490b9216260c0498a62a0eb3d3c1f98f20a0e737146e4842b1b7941c67df878ca0df1cfc39a86d6a0db1d5c382506b826e134a834c3990c7a19041a1442d885a3d5a833c1bf02b141960ed807b0431418e0df815ca0c3160401e81e6a0bf15fc338505d90b21eb282dc62f0c5a1d4282cc03503c1415e01a81e8a0ab1c5433947af90061eba829c7410e6a15ec3185051807a0792827c5650ace1bd2826c55f0ac21bd27d0c5a11f41412e089818883f31d143a081f904a541263008395018608ea441c8af1162220a823c6010bd2189a822c7590749410e162902ca08301dc7fb503f8aea1bf42fb503d8c6e12cc07a811904da40ee3f087a4a073406c3b08750a06f0eec2a5854907cd1b2635b86c90ea140d62598118a067094c04380d9083940c631b84b301ea197c7e0826e8fc322a43f0502f857240b601c81e6a057033c07850299e7e15d47a0502782161282166c3930599409612381fea047020c20d5021900a1f6645d87d8a03f073407847b391621eca80ec13702b940263409008a0371b94371856c817b175c30c40b98172004c05e50198106107280bcf3f20263caa80ac1b301c9404e2178dbe88c3152c06c8460a023020c20f500f9e7e10dc6df500d8af6402e01a81e4a0130e4c0f68601047a06dc1675007806603ec0105005826a0c2c0ae500387321bc4800c6070ea13ffe2a383990de61d427f9c64b02160a0a771c63b0ada1a1c33a4e658ab63fcc2fb478591561e126d3cda71dc6399236cc6e90ea11b5636c87370da93ff63b187169ff71b9c38b4ff98df610dc2fb4ff7804a10d4070809e9feb156c7f9c873115221727f8c6fb096a197a7f7c5d10be53fb601580ef016d3fa60178fe89fd70cb40e84877913621da7f4c0ef01653b462c08ed09fcf157c1134fe58dfa197a7f1c69502820b9a7f0c32705093b8e1188ee29fbf006400980729fbb050c0e84fdb887e0f1a7ecc4ad01ee046a7ebc6950282134a3d5c87f0f553f5635786bb0ea10f0e01b83c29fa71b9c2844fd18af6078a7e7c08101653f3635a86c70ea117e61de8fcc85af0b5c2fac055040115362fc854d0be93f362ef808d08393f2e04080fd847e089a07dc0fd01f607427e0c7e11152223a3decfc10f79118630b84608e3f152c30b84648e3b1c7439a871e9f93015c0104f9d85623e727d8c135060e055a3e3c54b08c11e063c087c69033216440c47cb9f621f2a40fc8a9103d3f1e1dc83c69f8b0b14408c57f03cd1dbe3b788109f870ee42c083c69f8322a443448278772209a7dfc8a90f953ef609b81d090d7174c2e88e76907f0afc0f047798ef220fa3b9c77310d51f9e3bc87e690271dcc4094fbb857207827dcc57b03c93ede1dc83c49f6b17dc7d9c81f1f6322a443947bf91561efa7d7c57b0b023d6a413c57d078d1df63be88268f9b1efc45587cc9f5b22a43de4fab8af616047984fa98fca1f3e44d87ce9f4f15ec2c08dc68f3f22243cf413b827604fc0104139827a04e40104fa5826604c40104fa38dce05bc2844fa180b208027cfc547081611821d3c38f074d0a8e151867981fe0a0a339c6790ac219ca7cec0ff1f3719041414f99826a05727cbc16b02de107a7cac19103a13e4e0e081a69f231cf439a816d067d3e3e2368b629f1b11d423389229f1711cc2348b429f13014402a81d09f0b00dc7c24f87806604b27c2c43b078d) (ReplayFast.packedGroup 6 0x4e4010827305cd401e04090069dcf3b9c77286a31f053b9e34f86a51dcd46862d78a14a33f050426b519d82d20682797d073085a3cba8cdc109020a07428ccc5eb0bce2a528cbd11f026a0aa40ad51958622055a8c9c16d06ee06828c8c39902da07428c7c16d0681457e113860f22bd463630b80d908c5462e156902ca28b0dec8a2518992662e342378b58a30f05b484c51798c8219d288dc1650a2a412a80ad17902f2446c1a045cb838243841a045c98b9215742e547f383a61e843db9014837b04bc34181bd0fe60b328c2c02b0165460e02181f2a303177411447078dba1c1a3fdc7fb031145fe0a084d4a2fb04dc26a517b82da06928bcc41302ee142a8bbc40b22e145d63ab81d30bd2024c3d1517382e607428b8c7350e7245be285916d83821f1a8b5c6e103151fee3db87faa2d3010c2c59032a2cf00cc05951658382142a3e9c77b0fa5458e0169035004145860188fc2a2bf177c3e3515d8b3a0f92880c6e72201456e09a815aa2b3157c2b48674a2af15fc0f1511b844e088c2ef911aa2ab07840f180131fcd454e3728228842308441a051518aee19d28a7c3a703161edc405514d826e135a8a5c57b0b8d45260b4816b0041451e31f909aa28b05b484051438e6e1cfc38d51418bee44fe3cb887ca25f1d641b0912ea27b1a343a844518c0a114289dc6450ea108ee302823aa273030c30087a2a21b0d8c88651378072055a89ac21120910c960b186df064944ce2be8fb69f7b15247de513190fe201a897c1d7012e43e288cc125223144b60b79100a25700dc7e1512983823f4a893c7d90f3144960e38156a24704e417451218de6143288fc13505cd44762b08282a1f30e9c87c80e4911b2234313511b82f2142a370c6e1116d446608f8020a22f071c0ac51158b2e444e02681fea02b40540c551118c1a18c2887c59703fd44363ac83a6a21705bc2855109903a0ff2883c5a107c944160d19103838203c2278c1650a361b7427851018816142a87fc40b08c142b636f88a30c02084c44087d90fee42b411d4723881618ae0bc86f30a15189631587230c4943f60ea875f074d43ee31d8674a1f31e8440550f788c2098287ac02f03d143ce8218158a1e304d418c50ef8aee171a876c163031542c604180ba911b2034446503d805e40f2856c1b30649424e81a8072a11f0eac1c650858c0a08f2823c59721451ed62ca85c68f3f062c074879f0f6913be36e84ee9107220c3835045838e0572820c0af03451f563ea87baa07b15ec0f450358092012c0e850338ef61dfa3d1c0e50c4e1e8c44642378fae08da818c60b08c5404e3058630a01f03140735009805e0782800c7f706453fe6085864b05093fc6008801b025909461ce82509183076c85648bf8736423a45ec3f3212522ee0ee90309173077481e48b1877a40ca457c2f9201122ae86790b09153009c81a48a38eae411a44dc5751fe122562ba8ff89113403c79d47b98a8e1ee20b3c54102cd10b6217842c90b71b9480043c7877a0f1a42cc39521090e3e1c7904490a308c4820480f884e404a1d4c38f075108ee1ca823a8433076c10c421b83b6086a10bc1db042d10261da840887a70ecc1e943d787660f5a167c393059d07ce0ec81f283e307640f8423d872a08f2203c3b5080d09be0ee826e874b0e3c1d243a3871e0e8a1d0c38f074112361db848c87ab0ecc1ea43d987660f62245c3b7091512461db849089e3150427844518a8a1142406c80f10191f7e40787de8f47203c3d141bd90b606f23dbc85b0f6d20ae42d882a9007216c42847a190b61e82007c803001d1e5e40187968f17200c3c547eb90061faa3bdc8590ef5215e42c8856906b216441a479590b21e52420c8591081163e444858e910f222444347db91121f6a422c8a310892076451881c90ff22c4457484f9162213a3ebc8b10fad218645d88608fef22ec3fb47ef91761fba433c87f1129215643f8854909b21fc426480190fe2002429c89b10a520c644d88309047226c41147ff91361ffa3c8c89b0f2121264558848905f22ac417485d915221723b6c8a90ed920e645488388e6722fc399486591821cca431c8bd0e65218645c87328b1f219c2c7455b90c2156a42fc85f0ab5217642e855a8f7721942ad477f90c6156a0dec7bb0379003e3bf800e8ef71dec00747778eee003a3bac775001d1dc63b8800e8edb1db400750eb8896107a874c03b1f8d0c8e1c88322864b0e4419244ef8a8213ba25dc543097512f62a184bc88a715142294f8f88e63e3a202c3b50809100e1da8402891f0edc24750c1873243021e2c3b907893f4e2a38fd2a12f0e5c84b50a58e8242927edc3b91fb541ae2a4906aa1330e6484c5083815e420a854c3bf2151421e1889086a0cb175483241f981aa07e2811c3bd2045409e3259026a0230ef48085019877a40621e1c3b90785439e2bc8fb69f4714bc7d14fbb80723eea129c39d04a511962a584649f0b0ef47c245058a8e14121e0c3b9078110861de842088370ef420d4419877a106222fc54b08bd11762a5845c88c7152c23142e587360b92174c39b05d10bae1cd82ea89330efc24c434387320d0a19ec39906790cee1cc833a89430efc250449b877e126a1f2c3bb07c9135e2a484d689ab152426a44d38a92134a171c39b05c50b9e1cd82e687cf0eec1f343e38776)) (q (ReplayFast.packedGroup 6 0x162461c90d91981238682188e09a0f151c28a8b76888702442214cff8122111a3bec4ed0ef923869458091039e07142a38c251832068c60f84ed19fe341c60991cb17b2306c07880e111c1341e60c8c252516307c27680910126073c2a38c13125a15f41e280f099ff13b42a38a8699e715fc16081e899c7190407f82b105093356450886299870aec0f14caf887a408a62ec0470b1a0f52614c635252a3f62600c5490a8e126c850801b0ace40da3bac55f04510f4665790f30eea0f445f2c7430e76151c21f85330a6a2e160cf871887a31d3439d863119c60f44679928d170a121c5f28cd5039e152c5c18b9d089e11c46618925254603c25c2c3d119e643cc689873b0e921df425684a5185233fc412c1530da242f23bec547172d1dd61e88cf321e6344c6888be519aa1d0c39d85471a0e1c5c25484ed0df62e6a1e8d28918522f9466a85490a8e126c850801b0ace158481b8cc307a24a7c8798d131a222f9466a87430e76152c9298c011fb6341c38b84b50df62e121e8c5470a92126c00d90a10ace40dc6618561002a3f1c8798d13251230a41dc902718ba0a4c07a863703ba34442ba8be519aa17441da928d104a1df441188670efe226c1e88d07087e300403c80290ee943ce948857d21e633fc1e2904321561b1485e50f3a51a072c26c84b9198643cc951c5490a964a02624c56705052256118889497cb15242a38be519e6152c6248421003a126a624cbe519e615a48504be58a8e152c5f28c01204610ec6574be5a55a31245f28c291a2208c49518d07255e410c68986fb09522a0a957cbe518524a8c3a1873b252d4a8e5f28c290a8e4abc0ce92a30a694abe9578547254614ca957c7430e76410c38c52ad8a8e152c954c08d0bbe1082952c64105092f96688810f254a32bc5f28d13095a4aa4955c43925354aa668980910e861cec0e28d0703461c5c37d899697cb043c04881cf038a472c94d8be50872341c0d18ce301e212ac07088dea54f1c5429b52a58302341c0be85470a6a060468392a3887232ba950c01901654a7e2278ce2a53b151c299529b8a8e152c20d84190026157c7e352998afe415a943c5490a8e4a1a94bd0430e2d4a5686e865ea5271c6c15b87168477031c11d528da51a1d3439d8630a5234a2c679528f8f221dd2946cce30a92152c5c38bab08da2d4a898d1310e094a262a4854725114a2e31f90a0a513040424d5287877e409a942c2b303c54a0e15f902ca503013c1f0527f8de605e41a0510780b2441a93ec37921311b663b186d8a4f703d431b8293023240ee81d826ea3df15cc8f75279863608a293bc6cd0b8d260e1378fa9130549d62b48228908321043f452738ece1b3c938c7470c6149a67fa9268a4df1a7c271526d853605fc7ec526b8bbe107a934c4350c3e17ca051c43501c2028a933c7670ea149960a681d0a4c714cc0b7853ca4c305bc286520b8ba2187c905525380f21744929525f8b120fcc02283d4a38b16241f991c4a4bb0a6c7f2817f112e41747ec49838ba608c44c1525b85a2080292cc6e90e31460e2c59182a4af0fe430f85b8a4ab1efc3b85253885e101a928c13709a1493e3368718a33f1a548cf4fb580f217442178fb5080d45e61589178a49b13cc8545055856e1b1482a514f83aa453a925c0f90c72123a924c00b04dd491e40688a6a48b219c43c51fb887a47ea921c26f0fd61eea920c7e10ff948fe453880d07511eb632f87ad112d48f62af85690cdd2bb61ab8aeca4771db43d25239802a007405b52378ba617ca91ac019016d48ce2b385610b8d48c600a801d016948be2e985f706ae41927f2c4ad0c6a3f92914c6a10cb922562e98894a38b01149144c318e9e1cf461891c4a45b019c915d0910b7148a622783d4a44f160480552258b1216e2911c0111f6d488631f9094a43f18fc2b6521d8d82170290dc0dd0169486640c877e8fab17543ea9064a42f00440f251fd87320e6c1ce822523fa088a90ac6d10d422b12909c077013d484618e8a4aa41f0e641ce920d8bbe0234115520b884e17ca8ffc69f167530c68ff8c30a41317542035207a406437445452038ae60a4c901520590261dc2901c63723dd11ae7c68b4308d62442900c5a100b2080a8ffc39b073a42228fec5650032080a1e9c58907a547ee2799010a3f312fc8fbc04f07c947d603c8ff6a3e701e40504aff86960d8c57f51f18766162442e51ef8d3e12cc32e51ed8afa3f6a8e2c39d072e47128f5c1c902ad47a62bc83c0a3cf00c47e351e58af20f0a8f1c03b21cd21963ef8864a3c315fc0f251df8dfa2a528eec399073a47428edc2250446157c00981e494a7049c5294c31a16630c28e4c63701ea472417c91d98232437432e51d780ee02828eac31d0ba6260a8e9c19b1f0d4746040822287af0fcc2c4804507ad426e25f909aa39f16541f251cd8c7203e424651cb8afa0f128e4c26d0f5a1fa28e3c6370cb94716318825ea38715e41e251c18da2054c3674811805e20428dfc28104fe158400a81e8a37b0e6c1ce91bb809a07ea8dcc35d071d43e60eb90f8a36f2d5c5a18471122144ee324913aa36b06fc2864451818e11428d9c13702b146c605781a69f9307448cd8fc8a35f05e43798508a35b03240658020a35705ac0b491a980e201bc01051a782c6469636f8322864b0dac1098324a347) (ReplayFast.packedGroup 6 0x44ec1424c778a96033c0e84c7390a620f2637c543175931b6307856c98d71d043e346278bd21d5c3134c65811613ec20f4c63810208a2630c7390e821c5a62ec7610d9d1ee63dc91a90a8e45ca62cc0af2055311e7d28156894f129c2598c47196d315e2c083c0989f18dc13642a5854a0a0a626c30b02b5311e9458ca098872f044124c3d8afe0b040f14c258afe30925f2d1ed17c930e62bf8cc2978315fc6178cc3178130be2bf8c06985b1c6429b4c25857607a260fc5490a9633fa60dc2c11021306682e811498171574603c02f03c93016256865c97fb1f840ee885d04de173493c4bf7857620425fac02b01de01ca5f6c2d10506006c92d4beb851241825ecc01b04012f0608790aa977742cc6884b29821e2ca25dccfad0f052ec60408226974f066415a4b9b8a8e152c0418420925f00dc7db4825925e249c5948c13125e2f944124b29904a24bc0cd85470a6a24bc4128fbb0e9a1cec318843f07a21d246598c69193a187c82186d1196e1a845de492f87722fac7dd892e95cf174442e492f97da30141e8873b0e92410c368892f0c3e2fd2497d043180e0f44350874d0e7618c49448bf70a92151c5dc8bb1090e2e8a412c7430e7624bc94b892f077220947dd8ae717fa301437d9043180d2b9e01c873b1f8a2b9c1d88b291a2a34343808c9096532e6c37d86ff180a2ca46474b9b97fa342c37e8c8b16530afc0cc838c95cf0afc82c4825925e00e41dc83d10e761d247e28fbb0da220945fe8d0b1a1a31cc3508a9515ce402c2af90591f960afc623822f19152b9e63981cb0e920ba461c8ae70596316407f82ad223a462a412c039107e2092509c2830685209639d874900723f147dd86d107a2284c9448b9b165220945e04b2987a213b45948c0b19212ca61e8874d0e762e9c68a8cdb255a313c3188b2919cd2e9e35084a9174d2e6e6328c6f173613b46354b9b98ee0f443a6873b255a30f43188c6d165308bc30f8a9294273eec39d83b100723f142a38bbb16524a244128a1318f212a45cd4a138a8e0c04509492f984a30b44978c2f0df61d0c39d871717b1305e15981e098171a845e04bd9985a0f443a6873b0c62306c30f8bbe925f0ee45f58927806a478244ac03903c90ee61dc892f183224bc1dc92ad1816305c6128927185e2254609887b0b020f143ca8c1b10a22f62493c3d1182e24bc048874d039e1cec9458c1f1826472c3188c1b17b203c430f80e1124d30669558c129803146c5cb492f87a2305c1dc892f18324ab462192890e86071465086350c7232dc62a8c010682338a621d2890ae24ab46208d111942076c11885d3076e49a464e4c19925e0f442b892ad2512410c6208ca11a2232a465b81db0462174c1db84370df618d4732492fa0864a2495683d10e9a1d0c39d81c525564a6c38b84230c62418414482bf055a0d044978c4303b608c42e98c19190a315c37e831d160930662b883b70c6a306481f86fd10f239944338cc10952197a60ccc831832322a497cc4f19f23244631863901f224ba621cc45188e310c60cc6fb0952187c5d24c178772305c94d8cb2982f0ee461692ad196610e46858c4d0e861cec0e2904320c2345438b82bf055a0d046478c61063a1bfc5824c0d80720782604c4871705249e2a48547124d294e07c826e8b53113c62e44898b5221721dcc3b90912294c60490b300720f443a1873b0e92410c65b8fbb03c231a436882bf0d421c648ef8c7c925f0c744c1492b8b16010c10481f0924f249c497848712550b1616282bf0e31302660490611965302616287430e76151c15f871916eb049c29b4a5389120f443a1873b038a1d245ba8b99191e00e47e28fbb1a2a31dc36883b1052e1a8456282ad067e294a600c19d0a8e4a9a5bac48904662dd45cc8c8096eb08cc2448b751802320c15f8581205930061198c7d09122e6601c883e96eb10bc04883d10e9a1cec30f8631216611145bd4b41a166111215ac3ab056a0e32412ccf90d4231ba244cc19104a1222487c3ab04cd2386017826706fa0782412c3d10e9a1cec2a58c1b089e0fac61686310efb187c5a2448998320f4460b877d185a152c2a490d918124a8c5ec8043041200946008c1f03b201e41da88250ae21744244886924ae306a244c76d091221723becc1725462f6404883d10e9a073c39d8547183603c4616863101c2187c49743b98efa309460c83b9182520962a4854b0b16162460490d9182d1dc6367869f173d0ee61e883b9183e13b404881cf0a8e306c3b88c1725462f6407883f9121d1dc62a3854b07d6113c5a043b9877201e41da85490a8e409c60690a1093607742b3856101e6006c1e2903717b2305c60d8025089e01143b8881324bd1df64708b75199e1df45cc873b0e9220925ccd2890e761d242a386cf19a2337c27684a31731337e67c84af173d33462a38d0319d612a4668477d96ea238466792891a261df2487c0e1121d1df62a3877d1a0633e42518cde8efb0f4434f8ceb09521df2689c6992179333e1e88cdb1fb6344c350869f18d6054c6674fdb8e761d248e04d1399b64a2466584a9173d34462a4854b0b16162467fcc3521b23252677d2891941337e2768b9699a313b45cc4b7981fe0a125baccd119fe4a2467783d10e9a1cec2a485471a1610bc66f86310c3e2de45ba848716d533062a4854b0b16))) (q (q (ReplayFast.packedGroup 6 0x1f6c11d4dd59baa3c141168e8aa6ff0d2c1af8a4ca6fb0d4c575537b8e9e1d3497ad19b09353e2e7c58b56a5cb1d3c3a692e496572c3497a8b2aa6f30acc15d92b092e34dc44b8834912ad4dde39c874726eb19a436853738cd21b4a9b8c35f06962942996d0c1265a42629b7c1c701e14cf60ab933d025202ea311c5af0c454db69b6834d06c625c29b6cb05069626829b5c66520ed4da65de8b8d08da2d62839d073069a0d8c4b95073934a0d2c5834f2f837e071c0478fa483630b340d88322885b41cc797842d086e3cca9b3cff9233d4d961358b00a5e74bcc01053638216127a9b0c12702ad4d7e29b8440a68309c49a0833ea6bb1a0417b92cca6b70f7402d4add95ba2422529c63714a51b863a087470dc14d660ea92cca58b1d3c3a6874705d6074496292f38e9e1d3408192f2874b1d741d2535792fa2bbc1ab8b2ea6ab19d438b53538b320f9a9a8c0cf08bd4b363ae92cca69f032c02d534d9dea0fec6a9422b8bb208aa67fccff1e714c962bb93249d2b00741424e938b320f7a30cc55d0c3137de1478e9496373b1c6fb82931d252c2e5858b1b09be137458446198abe18629a5c5230a362dda9a4c5d70839417e320905ea67b1d3c3a68feb80fe01f40e844bd8e9e1d3499e90df1fd50f2e02983e2836f19fc1e581b709794afe2ec8226964b49a495f4b1f8112074258dcb0f09b62c7a585cb251616138458d53379f4a4cdc01053478e2e0b0438d5345854e0d0a9a1c18d01754d060df82e6a67f004400c80ba96272c64589846716194cf62ec8224a67700d47e752b18e821ce438c427986ee09e4958511b86b6446a99cc5910b894c0e9818f40a66f04840ab531b860e4c6a1c7c1d506c60e3c923801ea66b159c2b48618a48349041b653338a623182998c2e705ca04f40ff532f867a47268e4833ea65b05d411353298e821d1c13e932905d506262908188a65733ac222504b82c60d3c8255329837e0d0a993c16d06ee09c419f511d8bb22ec23fdc521223a0d5c0b187faa64b16442e04c6d8c2631b200fc7550ca61aaa00bc017003e02ea991c6610e2d253e1b4894ea4170acc9055321877e0eec267531f8022006498ec19501754ad617b92b4a63709d488f5319951a137c54253178b5e16d44dd53158e721d1c33583150da14c4e0b781a2a623194c382530f81b60742506c6570caa2832986c1ed21992d7e5af8b510cae2ada370c50d037e135a0c4c7050dc20622985c65915894c2632a865313954c1e5358a7d08ce29da982c36312ad4c0e7ae83eb1e514c062c0857f1ebd4bfe297910aa5fb02544a852fb88de11d453952f9803a006c06d52f784e23f8a25dc14105d504be09784baa44b1ce43a383130da1375e18686d09ba7374c3508dd6a1db0d4c87644538a1614140b99094836f06dc2295075a0ea3592848c0452122489297ac46d16314bce08381d0a5e3158c62352ef82f205c424f52ed82820ba27b0cd731eee0fcc7b052eb820e4b125dccbb912554ba60ea8363071d4b9e4278806a5cb466c24f470782ca45ac38352e38d9a1722927c7410e72493a970d2cf00b2185c66f4fe185563f8296fc43f1f854b0603f92c0a5bb012c26b52db8566402296ccb6b0bd22dba96bc5e90bd62cf296ac52b0e2d4b4e07a9032a5a305e41a152cf80b207fa500c5e90bd628023dec58b12561ef42dc52cd874a4b2e92386aca59305e40b7838aa58f015c26383e4a58b0ca414252c38f06019a950c01125414b060c980b2a57f05540a484d4936f01fc0c980ba936726cc4db89ae8357227445387ef101a0b3c0d583a4a57b0cb411449b7879626da95dc3f31e4d424684880669f031a847c052b994662a0c32a8a80a56f007405952b58d021ab2959c04f21194ac60b6833ea55f10f480c52ab99aa1ab2126c24d0c314a9e4d689bf069a26aa94fc081016d48ee91d811aa52f196432b8a94a523040c141528d8682463c0ba80baa4f326ec4fe85ed143549b611c892aa4d3013c1f1525da0fa111292bc63701ea09ba914c9e906d624fa905c2a1067d477e07a8c4e926f26fc49b83631359475600c8226a39302241134c29895a30a23eac3b50fa9470614c91c8837b150c0de48c1846223028dbc5732451469e2b892569fcb0a6c7f251978aea4972051c0250145462e1839196a02b1bcc80a50ad86aa42b2853d1bd214d22ee14988ba91730a4c45c48b1873a22c2645c10719151b661cc86d8a30700a4936517f8ae2482a8b9c22f23a9085e11882169a0f147c683512d8412460a88ec357234d44360ea910ca20314ac88050f38a5a44b2850c02f1f71421e0679030a06f1d948434fa38a8e3e8a813c387071a05b41a14fdb806e10ec858421780ee174c10b4fcb89e6107a7e2c0fb02593e3620780d308bd345634a917e9a2716442c98750859b1a041664d0b9a162d52688c923236d34360b785089a1724b42378b889a07015c1f04cff9aca0fb47904931837e068a491c92308de11e45c54923924611b44984ceb8bae1082673c52d093d337e2cc83e299a3014c0e84ccf9f1a247c2378b629987330c4988473123d330e23c847516f52b7658c846f16192b5e56e846f15ad330606581d0991f330466183f3191d330e6608d6107d635a2660cd5d191e0fe478e4c8f991e3cf2648c58b03e1323e1fc83ed1e49322e0e281c318f3) (ReplayFast.packedGroup 6 0x2cda9e3c6610cce31b29e2c39b0d161d42935c08d24d54eee02c93baa7870e0c38e53c18b7e16f42b653bf8d121b427c4cf8904054ef673a8e8107e634da97ec09725f94eee2d083e2a7731a4426a5181865e46029dbc5650abe171a5afd13b05012ace5af930b156619545a7530b8ca64c2a9dac6470c861d429d9c68d0ea2191c26b53b185663f429d7c59704014eb631e863b0ea1062e0e9836b0126062a9d5c57f0ced4ea680886f10bbe0d029d3c12302564352842cbaf069a2c02086c33f021a1bcc376849890b3031c84246058c0a07b442c53a58f66201c1d053a38d0e1a142b653a18ed20c4c9cb539f861e22fa9cbc37d07614e3e3b08716a6ff4284078537b8c161d8c31890a1019e182c3b180f101563ee43184c5d8cc23172036c4cb00ae0f92035c363229d0006036800100d54de61609298a6ef0ddc8c7537394ae0c045374a09941227ba9b6c3df1d2628362ce87509417157c2b48a0a90cb28344325355a0ce068a0dbc4df036d2876092811f073a43540e8816b2231282e372935490cb2b1450586591439211683e82528fbb075c1d344518c0a11443ee823c872b15141ca860510ca08f20dbc5ff0eb616bc3148885111621140db482b826a055a0dbc82b036d04762ff811ca6af01cc024804f08c54d1e1f280530f8d4c6e02780729413282c2d78a08a5974b2c1d4470783a60dac0498706a60700ec7e152ff8bb61062976c7410e6a18c2446c5bf0b7a406a3eec82b0fb904763af888d0745045e08e8003022d4b9618b83110ce94b862ca85c4a5bb03dc07a8ea6a43b164490e52cf869a24f21bcc3bb06f1275e49f89e906ae275a949d36d26ad493e5ad8b0d06c6261a921c5b30c4948be4e987daa32f3e943dc518b824e46ac0d04fe58aea3f928c3c029232d09362ec824ca0bf0abc82f51418d1e4c6a13cc6ed04f1409637392fea02f1a549764fc98b424b3a728c37b230d2b6e1dd8fc895b30774921466d845e48ba30ac7410e72164456c871888cf013c96e4017a6f21d3c3a0874d0e8e39449b9801720b6172200bd0b3002d0b1630a8b58802f005c3a693791ca22b6c038938f26e640cc06e874f0e8e119c0768acd089611149cd852b22fa33ac9bd808b1fba0b144ef81e50cda4c0c8678a0716172b9458e4adb8e821ce43a3911f026a462c0ad82b10e31119e00b806f00e24e3c9bc8e5126e640cc06e8747204a22fc566939b22fa0b142338f39161e2b94585446793be274c2338b1315ca280a566c6170c16097a4e9c9d315b62b3458a4adb85ea0c0456d4e51802e42843a39379002e03bc3a780ed0e9a052c0e8807126ee4d1c85981e521a646ac3dc85610a6a111497293971dc12b3617c8acc95b319b49494acb8b9a08a24efc9df15b20be41808aca9c6b166c97047db8fb63b52587ce351ca12b6656c82f5161d0de62cc856c858b4dfc37b82c503ca15bc2af924f06f23b5c8a082430449203e80b880f273d45066d18e61228237e29bfced71d9a10d46d14a438462398a30ac6151695289e52181ed144d296621e90b092a729649bf8952a73f37242148f32a73b3c741f78f3ca737013c66f5399829207427c7cf8f16f62e2e7c7846717154e5e2cc845524d14e56026933ca72714645cb5391811613fc0bd4dc1895a37029c7c0ef002f005c9bc936f058a055a9c6c79710fa1532567cacf15cb0bd41808ae4933f26544c384e1133d4e2e2cd81fc93bf277c4fa82f713a109362cd824ca7071644691c57b0b89345e69182071a2d395e4d689bd05ee26a24e9c9ff13c20bdc4e94d319cae35ec1038d309caf082c1028e56901f203c21a8dbc9b9b10d42138dcca0e3214483882169c5f352471782091d8525c64b89382a6e34d3477849e393c625141af89b8959f2cb417c8acea413278c4ea82f7142d2e8e9b8899294b716d42d98ba2949f01ec904495594b625541a58a4ea0670dfc84b4047808e40ca9b5c30105f228ea99ec59b03fd40962cd90249db33b642568ecea63f14ac0bd4d458c6a18dc6a24d639a4e35b42568d62a61b002403252938cd2171a85fc3012599185626e8b52802f005c05380ad0c293b868a684e88c2b402c9bc82c525e1005e3a386150e821d3c3a6905b217e0e0c00b8ee105661ce436882c50ff13b863368ee0a17f493c8054f8b8e821ce438c924f1dc3199485c4e8b9f162cda71aca1709be283a30ad33d0c2a38d41c180ab249e079271ac0171c6a4daa728c9f5217e27ba71ac2b3058a057a30ad03704be184430a8617203203ac39c87471c6a4c7c3fc8669201a1b4271ac74f0e9a4a4c9868315029a13a40e88e8b032a14d2719ce33041608147284e339dba08247194d4d9dba38cc1048d4c9a9f38d477082091a9d4cf681b825ea63f054c0a3812726794c363a7874d258e337c98f81d095a716d42d98b7e95332b4c59a930d15314e2669b8e7907f23a029c3cd531dea0fe477653738e721d1c9b953639f4a0572325c64b26c50b163a087390589450601485d3046201dc8a0809ea7074e0c4be536b8e821ce438c924f26d54e069c0897714ae0d4c57453858e821ce438c924f27094d1e3a08739268d4a4e3a0873925254e163328c6ca7072bbc1a98a5ca7034e041af834b14954e064a8834912d53a2e3a78fbd09ee1b823fcc15702be04dc27447db9d9a0fac764423b8ff2)) (q (ReplayFast.packedGroup 6 0x2eba240c5450a8611ec20a8b8688f715042a18ba8880712fc2798fcb0ad2126207ec61f01fa066c6398c11111e12b49f540fd81ba151407e883b105e120c1fc80ef17b503f624584ad243502d621f840907a6138c65a84050a82150c07e8bef0806325c05a882d107211ec64f86350916124425680f301f230448e982ad18a511ee25f884a816b100c64b8083087a2f3c30f85450a7e11ec24083f901ba2f6c01580b502964fa40cf819503a231ec22b86fd16c9100e5e7861f0ae6151429f840328063ecc41083f90dfa20bc5ed8c7b090200ac0cf80dd0166052c7f540fd887e0f4c202861f0a8a03f464b8403104220bc9fe848081fb10fc1e984e3196a101430f85450a5211ec41b88350f2e21c42db8bdb10a230fc2ef808d0ef2162c07e8c328ef3469c1048c330ca308fc7e445b78ae64f8c0aa85b70d42319a294c43f0ac60fe46038bda8813102421fc56320a110261e984e3196a101430f85730a86329c21885250df6327c7d984bf192e10fc1fc8bdb23f2159c9f7840916e510fe65a84050862187c2b1854508f620cc42a93db096a225460843d3880a187c2a286510ef210fc6538c9308620f4ca06847a887f101430f87792806194465a85630a8a150440b847b105a20cc3b78855087e32fc65c86fb27b612d47c28529182a2fcc0c29061057e31fa40bc423086210d47e3803717f51de62b187788ca3158c328877987d60fe4649865d878a2f7a328c4050c3e500c3288c9327a232e2328c4050c3e500c65a85730a8a0ecc2c483d3102e20543b7881310ce1de4418886908f6120c2db8423086a03743288c57193e325c5f7808327e519462b98c57192e2fbc27991fb0c962d242e68c530ca2077442f44e588720f02271ccb5080a187c2a2854309ca212432e88530862149467483f50d3e12bc23d941109c521262a18ca3193e0fd434f84a527ae138a32ec4e50ac619741fc83f5168d1976202861f0ac632d42a294030cba33a4666843921d23084256848b107620e4417888f08f6120c7f2843501ba321c5fc819f006e020c05a465d880a187ca018563196a197425984a5183a332421c90e88cbb32d434f84050c3e15cc937884d109221bc44885b70aa62fac32e485399f633b41fa84a5281d139665a84050c3e214c1fa854516e211ec419884d09c92dc6202861f10a60fd4a018cb50d3e15cc2b18431086a4f6464b8ca717de13cc8fd8569249a42a44268849182221bc44884b30b6e480c2a98c53006a46dc0f482a118cd2d1e1e28be090a742cc651484b8a82150c21e84f316e110162028cb0908f00d4059443f87d60f4a204c5410a8612fc940840b1725101621f8c03080a102468094090846158c65a85450a860f145f383f901c211f4416876f10720f5c2458cc5168e33d221fc0370ac63eda202c563080a24bc60144058ac60f145f383f92812108c65a854501c211f4416881f080a335c21c8fb71a1200ec25a8c2a881350242118563196a15141fa8409095e342421f84391806335c2028821105e504c23e4409a8120fd42118563196a15142a0926f108e212c40f883110a611f406e9413180600dc21d843f19ae34242048527189605f47e7541381c20f145f354119062212aa07ccfb19da49bc9ebd3d7091550364188814a81710cc601540998ae32c2204c5450a8201ec2ea8408a7c7160c9f151b7853246daa03c0ef17dd3ece2e884031f6617ba2b1c5810ac550162a885eea8071514213840308f650064178820a7ff15142a18b8718de182c9fcc7670c614fde3b386890d9d139634f854309c949be2a1926ea7db115c1e553e58a8214b45aa45638ac64fda90dcc11006629622b1ccb527da4fe4658843517de157c2138c9723f6327c2118083255e404427d85631072223c639883b105e4f942a2861f090600d490d53f9a7da32d49f2854519624fe49ff882d08f6187c9fb53f398e6122c05a84ad27e54ffe2af881f1072100c64b808323f64abc21e841f193e13ec2b153f999624fb465a93e50ac215145f793f9088a15ec656861f08f620cc426924d19464f9465685451962187c23d882d0ede0f4c64988370f2e3eb42af855d27c62f6c4288c3f011a089c11c823f125630ca9fec0dd01c22f6c9fdc02f26354fe665a93e5166d49362a1869f09c612cc2528c11249a327a9f6d3ed27ef15ec65653f588622cda9f9c03318214fb66538cb527da4fc62188cb0a7df12a425a8c9f213630429f6cca727ca158465885450c3e149423d8c9f105a20cc3b7885507a64f6c64984b5095e304484d8ca2a7d720e424553e98a8214bc5bb44058a8a150420253e78806343a5a4c54116914f6e2a093da891715042a1863509154f962bd855d195a0fac1fc83f519262f6c65193e3a3ee12fc64f815102aa139c6088c67095a1a845cf53e1a022115c27d81d098e7066c0cf8c111fca31ea2b1c635179e158c2a08543092203cc07b8c110066066c01080b5026631da292c5410a8618d4254852518e6122a292c5410df612a429253df810600829eec07f1fb94f6e37d8524a7b3108c62b53d79072211a9eac07d01061f1a65ad0b31969100e2a285410ba2100a1e9c5450a860f4a5a3c4bf168d101603c8404a7a7139c2e353d18872315a080c10100414f3e037815ca79b1bf42ba85f088a3031c22853cb805e013403953c988d6) (ReplayFast.packedGroup 6 0x10141e9806d0a0e02d42b1860b087e2d6c29583c1267232b221fc3d30e821434930840500da18ac2db845b0e9e0f7426384c50776141c437843f08e611e4326852b16ca24d2326c60b0e82143c37085630e5606d40d7853d13222be46618c6d002e193455c826920960d3c80087b0887f0f4c3a0850d02e605dc202860b00da18ac2db83dd0776141c3708563196a2efc010852b07822dec21f86f7993e12b4608462b8a0e150c5d78b530dce14ac2868b73038211cc3e3860b175501b620286e107a6158c65a81af0a861964315886f00da235c2748abf16020c5437b87470e82184c63692610a1a19344cc81bf038209a422f87fb23ee043c0ab46f78f8e11740e080d70a1a0f9439f87350b2a1b42036c3d30c56158c20285b707761bac65a86e10ca601b42738b5880db158c3708405196a194c05a83d300da18ac2db874124c22d8c37b853d0a1a116c3a783dd098e11e45a48b6582e605dc1dd8021015a1ee48154b638c16139c5de4b4989ce24ca315ccb50ac602d41e986e1080a01b432c83bf0c5612fc2498b4798da1172315c54316a62afc3158adb88ba4d44305892908f22eaa315c54309d212748688ae1062a441c315859518b631d41658c3a8c5713dc29f83e50022006402987c70e9e2b6a036c659035e150c31588210a0e0efc46a84bf220e16542748abf160247e403685250d6a0c549cf93610a1642bc5708999021e14843fd8c71059630da46ac45d08be1d048b245078a0a141c3a0916c880b15142a18b87196a1b842028b8f0ca6139c5c6486f82f24482202c54511a6150c5c386e107a602d42b18cb50a7e1b9c437852b16c6235428683c1038632b42738b431716416c9db840491ab151465a8563016a0f4c370886f0a561b9c2a18b870982124c448c54516c6234c29f8b4307822e2c3b190b910e32f3c3a8486f8a8a40942a18b8709b21cbc0d7862b09ce2e3432b8abb206e2c645d192cd10ab0c04501484d8a822e5a370c541172e15145c1856307a620cc370845d07761baa370c60b0e821d1c2b183d310662d2c46a8b9d18da11cc23c849316d22494370850d0c9a033c1ee817725e602b481583c5088920ee2498c6c9067150c5ca46eb88ba1f1c25f83db0382149428645b78dc21172292c6eb0dde15b2235c60b0f8d10462f38d0887a702d42358cad08d602d42b185b707a602d42358d050822158c65a843316d23f1c25a803b184d11ae2088563078232d41e9841108d620cc2a28b630a822ddc6538cb10df614945be8c9f0dce318438b84bf0ec6118c0678cc327e920ce2088833086210cc60191e5196120ce208856307820f4c653482fa7e2329a2dbcf8517fd11ae2a18b9508d615045d4841508220f4c1de80b50ac632d429f84e90a520f0441093a308aa329c5e786c727de1bac3a844118a8a150c20885b7106511ae2a18545170d1046426883b1066102c20883d30ac632d42a2853f171a1b1c5c1882f17aa11ac429cced095a329c8f18c2288d70ef4235482f8a8a20cc205883b171a2e0c5a1884d0d8e10441de8563196a14fc25484b5105e2f3c64f846b89fa124c235484d9066102c1e980b50ac6213465a483b9066102c1e980b50ac632d441d884d8a8a20845c1483b90661514205869907a632d441d8b8f0dce3ff42e4484b8ec61d4241dc40b0a8a194c5c148338a822e5c2a08cb510662ed432b8ac10ca62edc1e984d9016a40dc41d8b269093033c231483b8a821cbc0d7871d068a42fc508483389ce11ea417c3c523c62f5c60e83ed097e3052410cd05096a1de66568c27081300ec7db43d38a82150c1e98409175215142a185b788162e1a204c3d3081214a62a2854316e62e1c5a9847308ea2eac843892889c702d4656440987a6150c5b983d3077a15142a1840909f2138c5c38b5308aa14a42db8473175516de2b1853f09d24e8c93345298ac60f045e744e38aca10541ef440988f60f4e2b1853f07a6102429484e30832107c00980871f8e2f3c2db848108c516de2a0860b16aa2ddc2398bb289c710e405a8cad0812158c2a285410b6e2e245d98b5508f224b406784e28b6f10e420483d3077a02d465685630a8a15045c48b55080a182c50893d30b2a165c649918d08c630cc1f68aa3038e2f6c0f684d702aa2b8c3258fe28a5310241e980b50ac60704045841f084210e465684e30c16118c1ed93d289c74b8499c846289071d1c22a84d68903131c22b81d0881313e427983d3077a02d42b18cb50a8a14fc20484390a56102c6568bcf193e32c45c18b8f095a1bf420286530cb2304463d8b8d15760aa4363864d08d7344c2b6443f806610fa204c4fb09e60f4c05a8563078232b4240846b081112065e783bd09ce3ef422b84051dc111ae80c843f97de10d465844058b261a342b643d387a6104420a84fb080a102421a856308d60f045e78bef01d63ef2204c54516c50f4e20483d3080b158c1e08cb087a7102420283d2881315142a0840d171110162a08b770bd62a1a1e9c5db0ac615142a08bb3171210345bb843507822fbc29985350ec62e1207ec3c1195902d665a85410b4a101430f84e307a6102421f80b50846109c21a8c9717de020c2018c9f01fa1204241846b082a2d5423a892c8917333c9e44483898e2f3c29f93e1255d120664b8481255e11542a18b9517564ffc31886530ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b86307806d0afe0de2272c3bd01fa1ec4294806d0a821b8427284bf08c631b42bb863316a920162bb866e8f63184c1ed84628def01b43058455264a18ce65683eb1925139629480fd09ce01b42a08b55176a04dc241846307b61b845e7806d01fa150409b848308c60f6c29484c5077a14fc3a885db0ada15dc3188bb3092316bc65640fd8a5203f403684910c7e19042a0853f026e120c9d6839b18622f245e28ae30596054c5e5449180da18fc2b0853f026e120c9d68bd109562f3c2728bd481fb14a42a087c70c162d540368561243a15042488bb281f301b431f86410ac218cc07c842301f91246036863f0c8218cc23980f90c3e0fe465891cb17cd03e62a0854319a6316c67880f9092220f441193e68a5301b429487470dee18fc83546f78e8e4c84036857f18d914a6294806d0a8214fc3e384630ac60f6c37086f70aee2d543bccca307ea32b237bc06d0dc232c41de856d081a15045aa8b77104211d421a940712591b861de857d07a60f022b1d3ad0c7e1de2294c5630dc2118c1ed87c7082a0ef4036853f0dee15b429487798c76072426946f7877a487a370c06d0afa15dc3188cb1194632b41fa861f16ad158e346806d0ac618fc3a3932118d91a362bf806c8cb301b42be84e389c632c22b1c7470f621962294c5250ea21f1c34686e089c7109c64b44978ace0f6c42543c382e6008205ac31502bd01b603685630a8a0f0c5a180b5092720ec1e2849307d20fdc5ef4493997a0fb45f040b58a8a0f0c5a1849300da02d42b1859519fa138c1fb86f6892715141e18b4307c60044934806d0ac63edc41043c3892e01b42b18cb50a7e1c9429483bf0786124c3bc8b4b18da212c26483db0a4a15b420a84610f8e2a740e081cd019e142c3a8891110a62d5c23b8b3727ca44045ad865316b21da4586924f0fba20142f087d92269214e29f885b0ece2d6c3298b58909731b422e8463082a071c9dc856c8ef314a424b83c309260efc03685630ef220ec1e0840b168d20ee65183e919251de62b1905107860f6c29484c9092e0efc2b184e30cba17145e7853f0b8e1d9c29287508cbb182c99c43c3892e01b42a18b530786102c3bc865d09c616548fb88208cbb150c5a984970786102c3bc806d016a158c32e8cfd0b2a20ea3bcc54315b519762a18b530ac60fa41fb865d016a158c3bc883ba4460f923bcc5950def0f145f143c38a862d4c2b183c28a53125c2b185430dee2d4c3bc840b078714a45b98475125220ec2ca84e30786479c815483b80da158c1f291f700223f1c410cca307ee2f6a3bcc5430dee125c05a8563196a208428681c10f8e182c5ca93390ef1208624b85430dee235c05a8563196a1d04292845d0b2a1de45ca47fb837e071c635850c8def125c03686590dee1d1c3d8c74108aa46d426946f7826e01b432c83db0776125c2b184d30e7e1a3432687c70dc310542b6464d8382115c286449780da158c2a285410a86125c5d48b890cb20f6c5aa864d0dc21ec426980cf0e6e1a2449684790ded193603684970c991ec62a0806d092e150c5d48545171219645aa83db11b2158c3e386e109a61cdc34686890ada10345bb84730def2ecc2e386308dc315042a181371751196626884cf038e1d1c231464d8a82150c5d4874720d5125e0368563196a15142a0854317522e245aa864d07ba0f6c26486590dc2073406780d3125a11e45d98497002a127c2a0853f0dee4ed43b38bb4892f15042a18ba9077e14fc01084970ada2e5c42d8bb70ca62ed47dc93f68dc319642a08543175219342648b5500da158c65a86e116ee11cc5d987b1172e42a41e08ca3096630423d8c54116aa14fc32386f707822ed43b388708dc315142a08b890cb21f1c2a18ba90c9a13241ed8b55077e01b405a8563196a14fc206856d0c8e2e5c37085c50dee2ed43b38751278a28441ce8c3115c607b455146f78a822e5c29f865309c22edc5e9876327691b864108439195919662a08543175219342648b550a8a2e2403680b50ac61ce43058b97267215043678cfd09c22ed2326c54116aa15145c4854317520efc036864d08c61d1c8be464d8a8215145c48543175201b42b181c7019e4ee426a892d0e8e1a3423a845d0ada10345bb43d3881a15b2036c5450a82150c1e9806d17522e24230864d097e11749a8860b04c119361e985450a8201b45c484610a862ea446c86e1016a158c65a853f0c5613141ee83db16aa1ec43e381c1039a033c069892d08ea11e45bb8bb30cb2193480d884a8cb315043fd86f71f6e00dc0d18531176e194c32c8bb515824e8412e47fb8a82236488c477999e212b43bc47b180da15041e98543175215145c4862b16aa0f7426388d90e9e182c5d9847308f22ddc4968c770f62266c8a4802f18b11ec62a0806d0a862ea42a28b8916aa182c5d98479125a1b8405a8563196a05f432680171582195c2738bb48c9b15044cd8bb70a6e148442988208c57117422f8747087f071c26b440583821432036c40507a6158c2a1806d087e0efc315864d10762eba326c40507a601b421f862b077e158c32688d50a5620ec294464d87a61014036843f0c56182c30985630a8612fc5a983e5175600442398fb716e614ac220462b8a861f1c22e81c1019e12fc4948baf16a611d48808b72887f01b420283d30ac618ac2db83bb0dd6) (ReplayFast.packedGroup 6 0xe3a07ec1050d3203f403685410a862ea4089818b047a2664208866f0afa20bc5b9840b0881104631e863f1a1908f62a18baf0a7e14845ea823d0a862ebc2a08ba90e5606d40d78bab088610445b94443975e193c20587230a0e2c0431f83570cde0d3c2be8442831703f42a18113175e15045d4806d0c9e1cac0da81af031615f42bb90131756114c0b98b7288a7143c205852d088a2664048834f068a0d5c580817910de127445a434fa2d641b20c5c50f020a1a6403681130ce603f42a18baf0a822ea4327872b0cde18f431f818b16e6102c87f852d0a1a21bc550899903822c047cf8357175641b445988ad22821fc43ec8ae1115e283a0c5c4230782150c07e8113175e041434c8bcf10a6182c5d581738bce32c2089c5410a8603f45d4806d0a7e1b9c0c584530a5e14ac5b9834f0cb2044c3e3845d039a033c32693ad212a00549188fc7101d044e2a18541175214ac5b986590a5e2664036818b0dce235c63693850c7e2afc286811302e61f748e98827101d0d3e036857f0a82150c07e8ba900da041434c818b08a613ec2958b730a5e266437388170fba209c8bc833f160211dc55f834f18f511de2a085431752105437388d700da19949c284770ad9205e2a0854301fa2ea420a806d0316114c2958b730a5e266437388d702262afc33293850ada139423bc5410a862ea429f8bcf153a344c2ce863108c62eac067847712511f760368c2b086a2fa48f68c1088a715042a18ba90dce1c6a0c5c5410a862ea4373806d0e2a062c2058b73105e06ee2be8f85102e502c684418b88a618fc283410581fa01b4327872b0a8214fc0da81af0e4a150c5d488d718de04144cc818b157e044c0dd834503122ebc37393c70cc2199c38a8aa308a6451c20a8bc50fb92a8e37393c70cc2199c38a8fd308a6070c20a87dd9dc61d420ddc54301fa04144cc818b157e044c6378541175201b429f81bb179a303c8a387dd0a82150c5d48ae11f3a31441358b01116f05e445ac6f3067d1f7634590d1026a19045bc817910de3ffc22c81d08f6f0c5c1d841bb86d20d6c5d78b230cc2199c97283b08317150c07e8105133231bc0368669062a2ebc290818b03760d8c1d88b22837703f46378543020a26640368669175e14840c588d70cc619ac63683150a822ea4327872b0e4a1c1464488b70a7a203420587c7019e0ec449487dd1645062e2a1806d0cd22ebc327872b036a1c941a28705116a22b445b87b70fee20348868b2306e22a14580818b064a24a412a8aa0820b03f42a18c6f0a822ea4036864f0e5606bc3928b47175e041433593a1164606ec1d3caa3116e20341d3410581fa150c0368541175231bc5a38baf15f219dc31e854301fa31bc036853f0a822ea446b8b47175e041457c86770c8243445708abf21e649845b984151dc62d245d5860b275a3ffc9b28bc89693150c56dc47316a504162a08543175205bc637806d0a7e18fc24e90950cee4344082855f0aee4ffc5d58adb0de60d0c8c880d921bd2d1e0b786670cd23e8c297914720ae068a57cc06d0a8615f42bb93ff175632c42a185e915092b6e2a18b01157e2b84140826b18b6187c62f4aa38e0a143c28e8b7308160f76220892f088d06ee2a18baf06c22a1207ec0fd038e073406783dd03762a8a11ec60b275a08f43374aa380da150429f892d176a2d5423c8bb30c164eb455186c10c612a8e344806d09a6127c00a91330c164d5c41041bb87ba15045aa854107ba03f4067892d00da138423c8bb30c1606ec11ec5770c6106ee0e6853f00da1504067892d08f22ecc30593ad01b22a8c34c864f0e621cbc0d781bb0e4a19bc33a86310b4a1a9c44e88a70fb2203481b823d164e07ac1d482ed05ee405c5714911968e32b237bc3a9248e1aa222ac3bd00da2b6c42543dd87ba03f422a84950a52117420a83bd0d22073429f806d275a033c03684e50ada15dc31986310dc32cdc488847716ad14a639f84c90c99125606781cd038e14fc3a8849507760f6c22b806d0a4a15dc32c863109c7330c59b449589ae13f422e445581fa073429f806d07ba4eb40e381c10816440422e83bb07b6115427386890ea2134c37784f508b720f422044558dc201b21eec0fd038e1d1c22d84d509ce1d1c07e81c708b6135c24a806d0c7e0efc22c88d509aa182c3a080d701a607041ee90f3220219bc010857d0aee1114319803300562d5c5ad898714d61fe42f4836b20aa32321eec74701fa071c22d84d700da18fc1df8459019e182c6618b370cb231b207ec4e301fa14a437b84c507ba1f1c205806d09ca1154438816f179e3ef2438cb7d132214f42908ca688ab14fc373887087bb14a407e84e30dee0f7426384bf077601b43a0874f0c161154930850710de2d249928b63166e13944c8853d15f2330c38a87b9002e4e1c1a78ab896c7182c3a084550a1a05cc0bb85070c2e0eec2958673004204a45b18b65005611125b2c2bb02ad2d8e8e591ed205646541324b4989ce14a25a3c3f917b51bde036845f08c6102c59b84e50dee1b0431944e3884603f403684e5026e138c22f8463090613cc41744e380da108c27280fd0a5213145a3845509c52d1e54e87c695b715f44174a9d8a7e4fc45e7875109f2329a429c06d0a7e4eb4370c57f0cdd13962be83c081fb03f427287c70dc2117a41ec57d0ad9)) (q (ReplayFast.packedGroup 6 0xa760168fc503223f72135c5d30bed08f62c582cb040e16ec4348fad0fc207cc004826c837342cc65441b580723ee20d8c1db00ee1db2023c1d9008d06be2a4854b0225062e07b84ad0c6a123a0c4c2f304d61b7c32a81890fda0a720c4c7ef0fee06c20bbcfc901b24eea0b3c51302cd05ce4278842822716541ef40f982ee0f0a036c02b27bd01ae0b9854500d62d0c0c480f90d1a01b408985430a8a01ac5c381731686062407c84c7097e1a344698541171201b448892690ace06bc39e818b0d7a34447c7866f0f7214ac89441af80d605cc0c485451686244493485672736150c5c380f9098a12fc3468541171201b429f81af0cde1b9c448852b0ea2070c7e941af80d606242a28b4301f2150c2738b8683131a3482841738d1a15140358b43092601ac2a28b430d1a150c5c3806d02e6139c5c6866f0cea40dc58c8855035e1c9491f83d282e715142a18b870c7e18ec8a640f980d620843bc92b3107501ae346817301f21cdc0359321037208f439c8497031206d42b684150f8e033c0ddccc30dc106d607c823d031601b20c4c0f900d606e411e87390e6a01b48bb840b21e61c3c22e87c7069e19bc33b818b0996070406787690d7e06d40c48bbf16b611e449a41b596962e7423c8924831303e40dd873500da193c39581b5035e1c94166810f05620b0c0c4833f25250b360b9815a8377261c4ce847911c501ae0b981b9047a03e439c873500da01ac0dd917708161c3c3e3834f0cde071c8a386bf02b506ee0358543047a03e40368b730776062e3b387630cdd01ae2a180f900da15f439281af036a1cac0dc806b16e620bc38781ba80d71cd43279177081643cc287870f088a26645d7809108a62eac3b5806b164505ce0dc823d01f21ce439a806d0e5e150c26c86bd02e645dc20590f30e1e19cc22e87c7069e19bc0e380d3097e426c2ae8b9513322eb45d7909523f20054978919505da0e3c591417380da03e435e823d0e72150c0b98b73031612fc23180cf059a19bc3b184e2859b150c0b98b73031612fc036857d0aee18cc59b418b82e601b407c87370e6a1ce411e81b90a862dcc5b488cf0e7a0d3c07e8415026e115c27283db166e15b42bb89110f723ef4661816f077905ce03680f90d7a06e411e853f0a8605cc3b1866f0afa196441784f309f6062c0ddcbaf196217b4542417380da03e435e81b9047a14fc2a181bb0e1e498c337857d0cb213cc0c58bab02e62eba0c5c7390e6e062c07e41bb905e03e40dc9171037601b20dcc54106f206e41668b2706022842166c54101f20de45aa8699047a01b43b2876b176e19bc5d984110aee16bc68741b98a822d541bc80f90a820efc0dc8bb70eca1d8c59383a7176506e61df837907a6229c406889d0fde03e439a8541035e06e42088b27059a0e92208c0f90a821dac5d985e9150d0efe1bc83d3114a221c07c806d0c9e1cc43958541035e06e439283bf0c462eca1dfc7630ed62edc1df8b2687a701b4327872f0e4a1aac1fa86a8877f1cd444e889f114e1fbc43f880d0e060b368dc834506c60d34560899b16063e449938269059a2b8a1d3c06d0c9e1cbc0d787250c3e1bda1bcc0f908f608f439c806d0a8223645da86bd0ece2ecc5aa837908e611e45bb892d019e1ec41e987c6847b08f4036863f01f21cdc2a08543175241ac11e854101f201b45aa85610e5e06bc35e83a717660efc23c91cb125a3edc01b902a874f1af43b1876b074e2c9a1dfc541176a2d542b085671766170424843a7976e2ed426c8b970ce64504571810505ee266c00f8279114e2c0c406834d074908f61d380f90e6a1ce4036863f069e102c11e84e5105d0e9e07c87350e7201b431f834f081608f46868509037e070439e87370a862dcc5b484d30d7a139459b83a7077b1d8c43843a78ad615842b385c119861ee4488423d81f201b438787350e7218fc1a7840b0e5606bc3928543047a2dcc29e83a707772b6c5d543a7975e2e542b0864f0ece1dac3398b2304f242141d3434f88ba19343e3423d81f201b431f87390e6a1cdc29f80fd0c9a1f1c27d906b03171cf424040fd887e118a07cc06d01fa062c1a785610c7a18fc31d823d0c5621343fd864d09a61f1c3058b4b173a487407c85b3140d08f607e8541172e01b41a7863f047a062c07e83bb026e120a1ddc63b0c8214fc9d685631ffe0e6c618920f178e2f2457e8adf063a0b2c5e6905517950d3e0c5841107760ef41a78c6d0dd61054205856d0d2212543d8434f81fa01b411e84110aee404c5ce834f08162da42398b4a869f01b42be850f0c9e1cac0da81af0cb22da4296852b088a26545d08091069e0dac53f43bd81fa0ef41bc8b4a877b062c20883bb0a7e110a1ddc3bf077a0eec2db444398da125c42585250ada10543e381cd0a521d42208c0fd109908f607e8541047a2e5a1bcc06d0afa104211ec18b01fa01b411e850711aa0efc31f84c907b612fc5a5837922de1f1c377845b09290de6036860f06f220f4208c5770ef108f60c580fd00da14fc205823d0382073422c8457275a125439f8509098211545b4423d881610540c580fd00da1ec411e873f0e8218f41de806d0ada15f454e8b68847b14fc036818b047a1ec42058415077a03f42b6857d105e2da211ec63f0a1206fc0e184832759062e07e883282271b043da410585ee) (ReplayFast.packedGroup 6 0x32a62508ca0994f004491a4ca38c6a18dc64fcca1250e3152212cc9f084a10c42158cc6884b33642128ce4993f151c2a59023253632cc21b8bf09937151c64d8995132214444cd4c9b8a8e341c5da8b68970b0ba41758307050924b61828b85125a4d02234c76907610476234811c992f19a43b08ffa99270c4c819466b81124e62331c66b0cc615b2646c6370aea1bf42e9865f111e3efc3f086aa892b0a6424a4c8982f21bcc93f833f0b763fcc4374c8787ca323a63fc6e725a90c9634486d282cb146c0b2423b842608ec1924c7597aa0562639c52d02de4102638c5770ced31be02b8cd08e0f146c3834c6d812643e2635cc330345319e39a8741160218c262fd0af0341317606b802098b70c1c8ad4c5381560682628c1bf034213be05280ab17a905960b284ef25ce4ba2625cfc908c24eea623d21907a9229e37387188fbf1f7c45341ab8eba2eac17b8681035530fe03f9342987746bc957886e986f14a49dd901697271d1c39c86d0941b047c5c945998b322832410d0d310411ec686987b08f6f434c3db4101a1a60402036d0d300d91496869852481f3434c07c4379a1a60de2619d0d322912236869888c9857434c9d14c27a1a64e9a50ed0d31439308e86991229843434c9e34c1da1a64f0260ad0d326c530468698c46981f434c7c54c03a1a63cba5ffd0d3266d2fee8698c6c8f73434c3dc4bf9a1a646a25f9d0d323552fbe86991ac97d3434c8d14be7a1a644625f1d0d3200d2f86869907697bf434c8b14bdba1a642e25ebd0d3207104e6869813897ab434c7d2413ba1a604ea010d0d3004115b6869856c97a710bc7224bd18fd220d423f4bcf81ea18dc56c4af9802e2e5a467c1c3119d235e1b088d6895f12bc57c4647848612f213dc17104f511ce3238472979b0c2c4154bcb82664f3a5e4c68518b901ae0358c9a978f01ac6704bc5a1a643525e1cf8f1d1512f62ec84bc8fab076c3ea41bd872606f25dac51f27252ece0ea911a97571d7495a4ba98a5a10825d2c62b1b39208e4118a4e974704d41754b9d8b6218a2432c38310c92e5e3b18630825f1a0c09746118c22094a5c9d0d3024a44648d680a501e12e3618293969717434c446905a970b1cdc1b883b084f709ec1a14b7ba1a6440c055914896e7434c077918a96e3185c9a44b65897e441a5b1c33f06762d562ee8bb096a708fc12f4b498d621af43a84b4796b6261c28d8b549687441c591c833117d168e34385a2963f1d6489883a287e30fc467f4b1984124332580d0d30dda1bc49e046399a8a351c31c8d74808f163402343f187e235741f48d6087e30fc41fb8f1c95f312947a244a3895e128c7a54ae38a2a14845db4adf9b623c040c08dfe921307540e9890895a703645694adb81b20c5c569c0cf04b92b466a983f31de92a8e88181a095430fcc7644a9d862e099a54cc76126e929363b4876704c5283e34582e882e70dcc1d841679ebe3cd42178dca825f04bc0b9816684db3ea4136412f890e04ba4fec76b272d273e1bb917a93330cf4496c735076112461b1849092530684488c1bf02b523661fa8f2491af1d641d147058dba1d6438248d58126453a469c25900e5233e0e28750916b0c741378fa920c922ce0b6833a915f3d44796842f1b8522b639f87350da5229639f8718913f0e0429f48918702425a443c6c122a121c6305845c8e3f036438f4865824e069242ac6470931214e89593030345213e1be81a4909b0c3c8ad484b8a422642421c9f1142e138450344fd8ea213f42dc483d8cd61b52198d2c90662413a41dc2e91067167434a91f6905f07b471b48279fba068a0c4c9d9031227da410c071232d205e0458420901b182c9cd47fb9fd64c3a3f7c7610dad1fb627985368c7f18fc24f47dd810a021c2f047cb8e8e1ce436b47b78cc2199c2b647b59f023df223bc76908ed1ec650e815a8ef33bc46fe84b31df11cc61ce80d101160742397c76524b11cae70984af1c191c9611382230bba0cfa391c4eb24951c0e82186d48def109c79846eb819e032420e46e18c6e09ba355c31d24920862354c0cf08d51a3609b868909ce134a332c5970cb304d42fa423d8c6e0a3411e44bb8d2a12ea31ec4f30c9518ee37883428c6715ec817462b886a4f647524623a5fa23ba2e0c5db09f2107a2ddc08d0bbe089a2dcd3b5093d16de2b385610b8115ae14488648ac71a2c9cf4541845e17dc3e590648a7f1da43db4529a6ce3f8a283c55f0ad219da271c7ab0229132e2b4849e8993152489e4497a2760a1a24ac63501ee47620d6c24503fd0406016810081d3174421385f681c7038c0d680e8892707240ac44918eb2059428d914e891f15742b38676890707f40fd856523a9120678c82311ce506261a8818888f7088c0428b1e88ef0c3434586d688e713d424c445b9db237e222aca9913d5114e98489ce8887192c8cf443f886610c46e444298e8e4e5417444119dea3bb41f58ee887b7194c56843d387a629ec1a68a4c87a70d841a48afa87872b4c4ff85af13f90efe1df8dcd1ece10bc6e743bf9ee637742148f6a877b17ac2f68ba48777466454885ed17850e9e2b2855f0b850e9634582e6871f15e43da4379a29206820f8d25503e107363a781cd0e7a0e741cb825f0c6240349bf825c869f40349bf40a1805205fc05042cd8b1616e2158c6c121dd))) (q (q (ReplayFast.packedGroup 6 0xa76023829c9713011c97a4b87808e4eca5c1c04718f128760238a1c96eb011c7f54b29808e4ed2581c04727592bf6023936c95c3011c7c44abf808e424a55cc047278923060238fc490b7011c7ee4825808e33023bec0471a251dc6023905a8db3011c36c4751808e44ea3a6c04723211d260238be28e87011c8cd473b808e2f7a364c0472069094602382508aa7011c42d454b808e427a2a4c047214d151e02386c88973011c5eb44a7808e3f52252c047200503ee02380fa88a3011c3a841d1808e0742203c75526210f560ea835b274a2eca1e8c93102b50f3e61586d2879b4e5c0f1409f88c2457a005c04718de0f8a001c00b0006027a0e7c5570aa6101c00383d4837319047f041af83da1142023d0b3008e4a8c64a8c9d035e32642278cb30372403402392a3192a32740d78c99089e32cc0dc81cf0a9611141a7848a83731d3439d854b07a218c41f5877c835f32742538bf1196610d40d78cb70aea4ab462082310a9606e406e8d110c3648dc1e688728373129c5f892ad188232cc2e98231037206bc65b83cd0f1a21cc909903f005231f415f8c12879b4ab46208cb30ba606bc65b857503b6129c5f88047254632545818ca31f7e217410b85830b1a08e48898c348373011c0dc8ca502aa06bc65b8c69207a2bf439d8749242a0f420e5c5670ac217120dcc1af094a136465b873b0e9206e43b883d0837332742a58047256606e40e543b98b1a21720e5c1af094a136465b873b0e9231a436986a3173d06e60d78cb7192a12940dc844f193232cc2ba84a717e24ab462080770ba6076c0238549029e304c0148b95192a2c0c0d78cb7194612e41e683cf25a6327a0dcc54b170506be02385490a964a2c3a18ca1035e2fc42538c9918864acc64a81b9097232742278b868373310c3a18825194906be94587431942011c0e585490e92152c4608ca51782304c1dc92b30aee325425c81af22f2053c1738c5518d2411c61a82cb15c106be3a18ca5251632842a580472566325425c8afd0a922afc0d781b90a8e19a45ba48c19886209636090bc8e872e2402344a7835e06e42a3854b195d129665b84a7094a33bc60944ed854e3f42023c0470396055c0da8b28838b00547dc404789da1d0c41281c50566418455c8047196520965c68c42808f2e341e885710e862eec41284ed0a92151c2a581c5056641845f88cb7250a305c2ae855f0ac2004400980150842326403c85d11952152c2a483e7192a0edc07b8635008e30d40ff8239047e23046204a1b8566423a3a1cb8d07a206bc0dc874d0e861cec2a5803517ca2fac6128cb318fa2f7438c8cb70dfa2ebc21e8631193a326430f8a1b172208242278c1e97d70acc82c4baf835e4a740dc4b8da01a3f4415982bb09da07160e281a1035e06e43a1873b0a8e30b2581c3b319292bf65818afd171a4ec41e84b8d8b4a2bf458182890e9a073c39d8631121e416496d80f095fb2e34144915715f92e365c6882505360a248308c7c96072c0c5f58c68973700741144afd85122bf2581cb03171b0a247e84b27802207fa581c289104a0a646218afda0c232da571c02d02592af6350823c9573304c0138bdc8f470e0413344ed8c662ca2212cce303450b0e2d785b3129106be58181af15721e8c28787430e761c6c21284ed058642aa276c7430f461cec287871b084a06bc27681cb15c60572212cab90aee1b0c55e82b70ce906be287842509da06bc225844101063fa255ec4ed084a143c55e44ed83962bf459384ed02b12e268e18c4289db2ae45fb8b2715fa13b2593cafd157215f43d181af084a143c3a1873b0e92151c2a5803b164e470c0a786d70e360b0c0968675003a15a42108fe9088d2c9e57e81cb02ba18cc5814afd95fa2ae2581cc4315712bf68e5857d039615247db84e900761b140ab4ae39572109428785770d8219d455ec56908962e6c2204ab98f46143c3a1873b0e2d1e8e0d78ab90f462e8255cc54715c62ae428989a09573151c571899a8f4706bc4ca8547180106be0d78cb0857b03142ff85e90f4506be28781c5057a068c0d7937915720af40e5873b0a921d24274831502ae42843684ab995720acc0d744df89be2e5255cc2bd09db072c0ad42bd857a06ba243c0f104cd0af615f8cb8835f06bc15e848709da320a243c5490a8e2a14543848714fd13b655c82bd175e143c0e281a50e860d9c1b08355160613b42898c81157a2bf4956937696071d0c39d81c50a8e2b045938b03171a4e5c13c82a3067d0af60d7850f038a06949448cdc835f2ae428781c5034a4a2421291b10e762e246428c09035e29fc5d0836706c21bfc55e82bd1639302639d8547150e2edc1b383610dfe2b0459382bd99f20af49cb41af8a96144c5c78a8f126a11c45df8c091996113c65d874d0e7606bc3184c09a55a31141178cf6971315242a3854b19362e246048b8699372ae40e2850f084a46c464d892508de2d2a640c1c50a1e29fc0d2873b19021bfc1aa836706c2336c57e8abd163a0af40b94c9b975e151c2a585131a152ebe2a48547175e2edc2438ba09573143c3a1873b0e3510962128cb51572143c0e28cad10ca326a65ac50f051232f465a8c9a997b143c3a1873b0e2e32b265cd02d0af62ca265ac1c520864a640d14cb18a1e07147e890591652068a656c4250a8e2ddc5be851316d1) (ReplayFast.packedGroup 6 0x16fc2de86b5172a1a442ee8224a0033c9c1f48f509303096480090b31fa23ee4008801300462146887885092eb08c4734496995e625d44b48355130136c671e8dac9b27364c6d84851a1424dbc06e902b15d64ec48468851200f39b47419003845a3722736c2331c7b08bc6c84d93846608bc6c94851a0063bdc6d88e6d1c7a01943c387911b5a21447344e3d808a010c71e4e6d9a6a08c468e4db19b6208c4736500399ee400c80383ed1e4e08cc6dd50079a6e35ac1188d1ea0073cfc1178e789cc73b5c6d182311cc136967318da504623b7a699cd331aa208c468d500184b23ee400993b7044d360e2ee845087ff113c929940108fd06be1ff81ae898f011c26381d09a3308cc1178d971a3208246c14fff885e3baa6cbc233045e365a7fec3df07c23b162ae92169ab7390c6ad82091e29399e7628233045a399a762cec50462397a7b3cdcd277a08c46764b879da241d44ef4501826a0e6c34a919f170e1144084850085b70b6c1cd8f45065a3d9a16dc39b044a11ec2ee82da8a0306fc26b8501093d3fee5f582a726613fae15382b305cd2c5e99492c495d72ffc0ab497586920d844ba43d387a62bac1aa8b1695e70d7c1b5835315e52ba67f58b1106aa2ba27f9c7630e313fae1b0834915ed0d661ac836506ce26027f4d22b00013f867f0828d053237c27f0ce1d05163ad2686cd0d05cd3f76686911e9fab0e249a2838c9fa7022495e4fcd8af64284941815e9f6f42bc4158fb69f8f02241144ee3a21e0084771827a9f8b00cc0af4fc18eb61ab2378c0ad014e3042376c3430dda1bc27dbc59715c12ffe0948bfe987f00cc61f4fb38e8e1ce436946918732114425286909f533d446b583f71e7d2106529884123993e967e0889a8bc31cfc2f04cfd99fa11ea7d1cecd0d423d027c7cc2b0d9d3e2e86d86d10d16080a7a2c5dd1e8917862f08d0c9f13040c64a4f858de64b427c0cec715713dce5ba80ba9aeb029c0578021071205c46ba4f6ba15e0d0a7b3c1d105b70b6c2284f45865e0892797cb2921293c661a183889e2f103c3e344cd899a115c0e84bc18ed22f02787d00b0aba4cc277dc04707c93b9e02a81fa9dc71cfc19582ea9db31a0408247138e1a1c4a604cc091f613b1e39f832b05cd3afe18486630da13a2e1c48017070939ce1bf837503c2078c00987749c6f064c0558cf49baf1d8455c4cd983c2078c0088cd89ba70c1c88f4dcf8a9608026e6cdbb1b8e0fcc68f4d7584ee0d0a348c6ed0ad9132626486910ad9355e01a929e9aab1edc5c946f18de215b234bc2290aca1a5a3dacee70f69351e27992a89a8b1d0c84a47138e261142689d18d25511fb629e87ed088912c625984b11eb1343e7078d2707e6380a686c6930d1e15b2684c2290ad20a1a683c5db08a11a5e2b486969a0b157c6314d01896a3d5a67fc32d070933f619681d099f71ae4365845099f32ec42af900a8deb192437a4cf79dda354c1f68ee899eb0e745ea8c0099e3071c604815699bb125c16344cd80ae1332352c08501b51a8e66e86a51e2e1a8c78546a58d421a9478743ef9dea0fbc7744cefa52a046a676cf5b257635aa671cce31ab233b46ab4ce399c63bf41f68f0299c7338c676c3eb07f23552674cc2b0da1237604c809711b933960a381d095a32b447744ce387e63bea670cdd31b4933767638ec30d3e3afa11ec6a10ae608f2669c5f9101d2a66669873f1531336e03f80b299b315741004cd780fe4c72669c66919a31d8438c4ccf840230cc09c81d0999b07040d24cbb8e7e1cd43684977999a32ec4bb4ccd86c20d7c4c64ccb832a0742664c6d91ffe14ca663c44d0bf1073e23f882d0ede207c0e7885c987702042ef907d18761082662d22906be0d844a54cc3889e497c660d40d08fd2f465e88c4e997f30ac25c4cbda11a002c0b6933e99770dac58844c7898e0f8265cc14903a132de021858b245932d60a581d099672dd405b4cb198660742657c0ff004132b607581d0995305b40d14ca597aa056a64ecc9d11ed328e04581d0994303e42844c9f8036128264eca6b08de29f264dc5cd10bd32663be85c6992b1d441414c8588da2efa4c9c46d1325320e55a8abb08da2b0a640c62d26712e3e2ed84208a83174c2a04935971e11bc49a4c7d859622e2285c5250a1531e62e883b50aea18d47fa8fee88270e645808450811f03e4209808e98df0c5c3b486d298d305d40104c55870a1b641c64c45a63229aa621c175188305c401046858da61a141414a0391d611bc50144cd899a457261ad39d1e7130b6092811f17de03c260fc15918a2067c9b74c13873604d40e84c09824204a45e24c01819a0742410c0ed011a20849544415942a27c423688eb1092280a202c4150dde1014232492d860e4d82290c3711259101e290840697ef2f141294bf1847e16ea02ac05500a207425f2d0b31ded2f8e14991de97bf23040c681d08d131a2427386d297bb383470484a91c252f5e04481d097831a2c6eb4bbb82da0dcc0d04bb3976629b453185e714e12ece96b8b390bda2d725d7caaf06ea2aaa023c04718dd166602385988cd7011c3354b8b808e2e2a5a4c04716912d7e0238b5e8e63011c39847fb808e1fea413c047104d13f602384fc8b73011c2dc47b1808e1ec25cac0471f992e46023926488f7011c23d4497808e125a5c6c04727b9)) (q (ReplayFast.packedGroup 6 0x3bf411acbeb1ff62e4c11a4821a23a402c82c801721660374410822f12ea020c80c8ceb015e3b2c77a49759e7a3c647d54821a1663a021ffc58b04123fa2011c691014e18c430382590c360ffc0118d6f1042440c3a780dd12ea42cc55e8dc921662f9465485731d063d7c1168c3d1ded32a601290b3196e39325f2d0b31ad52af68598f5a80470ffc34880a70c62181c12d82590c3642cc7b291030e9e008c4bac0552679008e41080dd0046371c2b889751f76362468f8cb7004e35fa4bad36f0e8e0ba45f28da280474dbc06e82311d0215c455e897503c2008c69b8cb71c4925d611982b312e92af63a380dd05d22af45f2c9df1726410c0ab4abd9a6638840128cb69043437c07843ffa1660ffc79383ff0d220964053863101da182430387410e8e096c30d8c2f2012005c4108abd20720bb43688eda957b3cfc1f58f5a9043402400b8c2f272a1d3c3a0874701ba16ec4108445101e330465482ed1725208679f8d7b20010ffe85983ff0d22096405386310c0e1d3c3a08747210e096c6179009002e20845c992db0542368419e8abd15d236946d74abd9cda1042410c82115790ffe85983fe962705243a643ff97ca0ffc3488259014e18c4303874104b639ac5898c2f20122e4c96d82a11b612c4e3488259014e18c43038be5162639ae076874f0e8e30bc3678b931af64b6c8168d9297cb42cc348825904b6421c05386310e8e1d043a783ff1ec21824303900917ca4b6c1508da11b630cf45748d3b9cd208c46d64be58e9e1d1c3a08f61162640f47314b138b7640d21ffc691014e18c400b9008814f1a4412d82590e6e1cd43b1876707fe03bc0538cf9216635bc3a990590faf2fac77f47539ade4164805855d20a23c3c7fd8be4814f1a441ff80ef0ece1d8c39a873704b609647b28cf9014e42cc82c875317d60a8419e8ae91dd11d4e805855d2166416411a8ffb26822ba475c81351cd508d64ef8ec8814f42cc05341cf876634ec69c85d1084e073a053c61b0d22096412d90870e6e1cd439e87630ece0ffc0778d7519f23d943a980dd1b624164805803517d60a842af833d15d23bb477a80a716ea32b46618eeb084213fc26b82c509d23bc2053c2ed012203745ea80a701062c4c1d188070fae08d47758f19884e408a6d8d05917d60a8419e8ae91aa535d68598f6519f2037482a8f19195a36c46ba906d1d6d35d6805855d006a41647fd89b703fa35d26d8d00b0ade41644ef8f0f1fd609c41568ae91bfa3bd40138db09e3300d482c81bf20ca2f540528f1906824e0475b4f19854e3c62836c97702da2ba2832c13513bd415682d834520a9416e8598d5320b20a9c78789df1a950ffe85983fe996f082465b4cc3884e330a82bc03b17dd4156574918f12ed412e037814903a211ec0448c40a08301bc5f98c4307110ffe348825904b6421c39b87350e7a1d8c3b38f610c360ffc820910326de412c7dd90350b762ea40d0834127023bda825d04b20a3277c76b504b85ce0ba45938feb17cb09c45748be4a0833d84603855d0abe444c66085bb1db640e68048ed725b63bfe150833d15d23bda76dd113005e402417689df2662308c13882a7055a00641bc8e4392d23bda660c0dd088a203c81c8f271953402465492db054236846ea833d07a63bfc6608e4299533b7c76d8cc11c710ffe348825904b6421c39b87350e7a1d8c3b38f6107fe32a2735c2ed13be0ba41738b27055a055a654d103206a16ec9b78ca91cd6368c7dd8ba903420d049c08dac9cd70bb44ef82e905ce2c9c13882a715d236b2654c5bb26de08c41198e6b1cc63eec7348ba98566305c9428a1b070e004c2af8ca917521072735c23304620bb44ef82e905ce2c9c1538e68964f078c0f0855d164d36c6105909087ff1a4412c825b210e1cf43b187670e6e1cd47b083ff157936961188e74957b301c2ae9113207236ec603855f201208c41198abd1d7239ac1508da1a392476a55ed2db1d910ffe348861b04b2096c843873d0ec61d9c39b87351ec236941ff85bb157a301c2ae903d208236c26c7cd8f045e3682820d2db1b4540f6889903985da22fc4ef4abd8d2209642dd8231046630bc8048c070aba15bc8898e811cd23a1471292db054e398c55e8e5a9d970a9c7c283888cdf15742b3866e87ff0374222880f180e157488983ff1b7a33046c443ffa0121cdc06e823307fe3bac96d82a71d964cc44e94da5a06a16ec6c99009180e4b6c153855d2662277c6d25035888a203c59b5033884213ec2254f61a16620864108d6f01da301c017855d0abe444c7b0806f1e7e400465a902f811603e4210482190423d968598c8e904342cc0768c070aba157c8898f6110423d948168e75046236ea816c3eb1d0208c46e34f65986a32d40a587b9102d3d868048445101e3d8415982a108224cbc1e94f61917e48ba6bdd02d044d35be7b08d7b1eca0fe46b74d7b87d60fb46bd502d811232d27e2cfc51829125601384949a7334ec2278d38a047113c23f9401149d35d69a78d74a03702b40534cc18b52113c66049d984262762053c0a717a932669db901901061084057829f18fe1c2c2bb8c98853f0e341c4829f1f091a46806869090a314dc87546918d2242cc7dc80130022008c7e8825910a126065ea802101f6056a348c9810c5e18b412c8fd121423ee480f8039016a) (q (ReplayFast.packedGroup 6 0x4d407780ed10661ee41df908708311a0e12d800b020a064c1598319026a0e143b182590c6212f433f8fbb02b119fe0769395162d0e560e68742856b2be400541938ec60c541c28a63179218c4939866717b50416005825b07060ad418c839b026a2c4c082815303264dec011910501e214c429780c914ee106c859880e856b041418786c50d9a002c9bd825900460ad49998b96856b054c0aa9307056a2fac88242b58a5e06ba082c105039a2c4a082cc1f0332063c5068145203e2092005c10509b2096c005838d060e0c540118a8f14ba29144ab8a8d1db229fa0d5c3990d52421c8158c770d220f940bc85652021041600582b504b6008c1c4839903560e3418a91b3060e311408241ab81da01c48208cb880170bb4011825b04b2002c0d58ba702aa054c6398aeb0a1e0e545478a5d151a28dc54386558caa1b7458f439585da337c52e41ab815e0c3c18a83870cfe26dc62c80f102a6139c54780bf18e6297451489b9148a2a1453e8a870eb207b434186dd072904e65358a5d145226e45228a8d03da16d40d5400b80162e9c0a9814d02aa096c01182b3070e0c641cc816d027232b453b90b31752203a0c9c1931959002e5d38153029a055412d80230ece1b3435c8315070e0e640b684a5195a31dc0d18cc9216618240054ba7839a2c4c60f8ba71859307e0ac8c1f09de24c2589c0ed17e632e20d7ca77145226e45228a7d035e2a1a375c5991df519fe0768b12892329c452b8951092229a209cc39b04b2033c354908720563f243488193099a04e2005d10301e2002c3758c8f0cfd34ee318901319d5298e3b3862d0d6e104a406c80d0c6119fe4078a62820b2a3c52e8a8d150a291453f89570cfe04124dbc0af203e02bc881936f104a26da699d1031a66111a66fcaeb06ee143c66f4d39a2060efc699c5bb0685337e5478a8d14fe294432986df163d144e2898a86998715740f14cc18ae632da654cd591c82081476149d993b2354a629ce310412352a621cc431969258e0d381a9005a30ca4aec35912ba0d844b14b7b96f606924b6c34906be25b209cc0a5015604e261fd3d51f8930d60058c8e87d70fac6724be5a6de05625bbc107050d04e61cd81390042074408382ea95e701bc0388bf306f2069c0a7815102863e5436b4aeb815e44124dbc15d02b2283415a49698506409a46cc38d071209c46e9451596ee2da428a89908d2300443488046919b136480e8b0e8d2326dc88143eb987e440a1f4cc3507d23c841f58f4e87d30fa446c45ed8c1a4e521e9cc2b0825029e29b844a80c70e640e84023814e03bc12c80231f9242cc80583d300c635ac5f28e4c80c7018c1e980a701de096480580230ade42cc7e4861b01ba35ac72688cd1f5d018e1e980a70d2203bc82c825919f2402c82980230aba015c575803523c23fcc2b0855f051242cc39e8fc904b603747d49387258e25a45798cad125a02bc0938b7b02d23e5c1438e11007e1aa46b58e4d004e3ff425f85ed0f4e1e140318be584123eba2f6d2dd02290f4e053869101de416412c8cf92016414c011855d00ae2bac01a91e11fe6157c859873d1f92096c30d85ed13d208bc4b480af024e31441e98cad1f2e34dc71282090dee3a22575c035067a4a3415082ad0de127a685989491dea27661048e3a929342cc6a945eda01615bc82c90b301ba252466280af26ee0f4c2f689e9069227724a4c93b1aa63bd44668e3a92774e1c117938880af00d45f582bf02ae304402b80830d510ffe2b883fe919b162c7f448c180662302428c0eb195a3ef4681474f929224ec17b893e8e7b1cf43a7863080af015c09b83e6846b3b346a583f91da9029e4288023014e08d49b7901f220640ac0788047019220847dd90b300461a4412d8cdf079618c42ae876303c6079494282a118a60cec72141cf8aba073a428c23526de008c881901f008e03c406488211f7640ac85980a70d22096c1f18cdf0aba18c43b181e322060acc15081a1067625a469d482182ae2bac60647d78e6e49c23a9c01100323f9c0f240a784b216ec3548235203e029c01142358d22301c2ae8023216600bc0e7c55f009e03b493491f720261aa409b873d0ec607443dc8c3301162142053d10301e2002c2b290e080471a4401180ef039e35bc053863104b244743a0825b2166416480580170afe1f5c3a38b930ea5073e34880a70c62096401180ef0c12096c85990592016323c2bf81cf104208bc774874704692086859911d1ce9073e30d869104b2096c84380a70c62181c304802301de2084805856f20b2005c8598c8f0e9e1d043a380dd039e23345f289d927163afc1838d7493b308bc7768cc31dd6020c957901919d6405471d820913b21ef25f2d00b0afe416400b874f0e821d1c5f58b931ae92336348825904b6029c318802301de1824805857f20b2005c8598c8f223a1d3c4668be5267a01548368e6897cb0374348825904b6029c318860900464474859905901de323c805857f0c36421c3038821039e233400b8e79198639dc80c80af13e225dc4bac2091c4523363a38beb1ff62e4c4ef8e60839f1624805857f0ade41648598c8f223a073c11788cd17d6354a466c7471726416a0e7c0dd1a7a25d40e78d39119925d600b8083203233ac0578ecb12ee34d2410d00b0afe42cc6479059223a1d1c4108e87045e) (ReplayFast.packedGroup 6 0x291603e8b8c839f0d640e74a3583923e22519c0a51c6d06de23681b6806f00dc96f44058c1e1012152c64105490e761ce8c00925b04d4496430d861a11a2514c2a7064e15842af8e950451033e0f580ce83e3002c12e41d983b207c2086c171021923561af88d48f7b08243de4a1388c23f22506c51d134127fe29189948e57108c66944b193fe12c439549ff9e9a3d4c25a8e0a8cd7021433549e9860e22fa4f0d0330889275e5f381a085ff275c17f82fd0c6627fa17fc9e105fe2c524ebc9c90c662ab24dbd2450be125c62558f4a92cb159400c81fe88673b4c2198da292b7041c0e844df89be2e7a4a5c01d02ea284a49fc7670da10d8e4bf82f912c90d2e49f89d706c60d2c4ee493f92964b3c49f45238a3e148c5d0427784ee0cea4acc88d1fe504ee7ac90c517b9016e09d84bf00b51d0e3a185b8929f2f6c22844c9899211424a6c88d0a8d216651c894d145d073e0e7894f14c1196632c8055180207fa095c12b14b919ee01c82ad03c10e8e0fe8ec503f50d3e306938a84b70bfc3198a5e84b3022c20d41af80aa07fa09cc4f50a65008e0f68a2a8017008c4dc802304b62974005802304b206bc1a7862d0c5e19ec1d181390dd228dc1a38a5082730d147f98a2902721f7e58191508cf721641a7862d0b4a06bc00583450046096c12c83a30cf64dec0938b731f6228a45468a450fbe29f242cc1af00461a421a7c00b004625641a789590746002c12c8023146e0d1c5289155228919ee535897112ae2a3436c81d506021d742da867b25951f7e0f68bab0fbe21624accaf907451a4653f8a6b09c22a321d1c00b004604ac005802307461a42319c2fb06022b121d1c00b068a008c12c812718a228a45478139069a29440b68cad232506be0058345035e18b4319800b004604ac005834500461a445b9895a835f008c00581af068a26dc1a78315153106be4db876700160d144ac895b035e0c3c1d141afa6f6002c12c8023068a28dc1a38a512106322498381ae936f1d9c0058023136e04aa4a6c363129926de1a289590d22256e18a812718a24d824acc0ef01da2bca348ca3706ba2a3a05ac127016918ce4468ff3094f073425344ef8dd23fca250c6e708a10e8e3b387d70da20d6e330866717b618c21a7ca3706b6255a095d305151d048e091812b0041073e1ae835b12b504e61cd8c3103da2912005c023137204e4005834f0016073c09c802304b60e8c1df882b0072078415681938fae447a005d0a1039e04e4005802304b609641d183bf026a4dcc0c990b308210e8e09c800b21663ada0e7c139039e0e8c1a7cfd11f720d3c0949124874742840e7c1cf0272041427741cf82721d9c61784a082730e8c09c83071fa104e61d181cf0d22096c12c8023201a18cc9b7815909b204e21d1c1cf0d220bb4005825b04b2008c4ac81eb1f92421c67183a292b3073c00589e890a312b4777483b8252048401041cf8d22073c41d9087276e470c07680ef004605240e687b903a2205c407844514ed20ee0aa81cf0d2216542e385772386002c011814f0ef229fa1d1ca6f14ae2884532875d10b240841d1480d886a36b20e7c1cf0016008c859841114d5073e07790b3180e00bc0e747598e86127a348c00b00460c5434886cd09ce0554406905920563ff2348c3150d221d62406cce314d51d6682c86a99f762f92348c31520111a0e3b3880c8cff05c45fc45e189b24074622454b8fae22fa26ec7670f9618c202bcc1325d642da005c05700161374277d05903c24dbc89b44dd80ae402225ec767187a12865c9863087ab304c0458bf8877f4dac52f82f5149109ee1cc8c4280af015c005827b2142015a13dc27b057e055a13dc1c7069d064e7e4883a80af42cc0c9800b0046015c6478a6a80af0afc0ab936f2016157402b419383261cf40a5807100de03b412d81d1188641045f98e8b172d064e8598af90016064c30583bf179640749a9827a877f182c304926904f5064e005819317960574831815f03924dbc5ff827b27aa21420c9c19304b603b41df873d00e241047de827b0cde47da1dfc0ed0016008c12d873d179601c482089811f7a216c00e827b250247dc35484170ace12844558a7e84f7008c1f48a6a832709ec0c9888d0c5a002c7e682db839a2e5213dc25b03261d9c316827b0d6a104c1c4800b024e428415ac15709de4dba13dc00b1f9a064e00581058ece18c430386090cc62e4a01dc69509d1002e9d8803b02aa0414005876305da008c12d82b50c62404c3048193187a31820c9c3850e2a28dc5358193073214d40bc90b3186906ae8d7849d1f09064e63f83d4825b07ac0fe80cf9862152a01dc10500161d8c176802304b609640c982b3070a0c641cc86e9026a06ac01d85a50c5a1dc433d869505aa04b40ac80cf04f6427469980eb05b615dc64c85e084f714ac13d8a37077e29749ac895684f709ec1eaca5d12ae2a1c1ea8a7e877f297c4ac8a8107aa2a2213dca35158a137451940cf819e2304815412d826a0e64076806f00e2412c0e881751dc500ee09a825b070a1ba43b182590c62404c25e827b0cfe056401d8f8701e2415c225403b8a563e1c096801300764caa0d5c25b0046002c082819305660c6409a83850dd20e643b182590d061dc43be869505aa4edc2e38c450af229ac53b83bf03560fc465e8d38877f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eae0428bd6970f33c4129447588ea23da5c2c015256d2cb605880a917a92c3e1188d8c923b051c48c491b836a1fe248ccb7522cd242e07f8b8292073e142dd886e8c47188c48544958d4215cc24a48dd9b86347c1fd8dc68c472374311412f924224644838903123604bc48e44c1898213f2585c767160f002c5d34a4b991214da303c6070db1116e84a845a8c131c2c5a446078c0e18246aa435b8ece0d6a4a8c6b10325250e45b853291d33b5c1198da291b7236c4a1809311d10d5e4a8835714952b963b3841317052a863608192827f04fc5504acd9f7206d400a8cdc9543035c9ad4a91a3ba360c6314a039daa2a846a549f588ea23aa4e8c00b046a239c4e88ecc93e7280c4f849d19b4603846a549b3928a0dac50c499f86fe14f24c7c6e9070925de6d68e6904623bda4b9d18f24fe4bfa4b2cdad1dee10dc779493d85220a6c6f545098a7a142246fc03525824cec7ea48cd86d60d5449e484586a62c1a421c36b06aa25ca3dacd511c7208247724703961a0c045ac4113a68e044a12fd07304bd196600d8c58877f0efc72b45e78b662a4226ec9bb137e179c4d8409989ba026404b88de89bb263c0498918890f239c049894088cb476c1b8915485d3033c0d741c9a7760ba2062c0c5225d064e42281930e06057a0c9c15f1732137482281c908ca064c566815d188204d47d08462832707241d88739203a11940c98c3f13722c3c60f446583921374422819308ca099c5e5815d026a04dc24388cd136619648598b872015121e86c8b851881119626e88450326057c80e909702ba26e44668d030cb242cc821900b20ea3b444fa89f3175627da0e4c4dd208a210c24387b5039241140af9063203a0ec40ae87390266303401c81e517fe15740468efb08c91ed642184dd108a064c0af901d02ba233468189b32166410c01c81e520ea3b444fa8c730f69210e0408fc48cb3210c60f44dd8cb2211426e465982be18cc32c800b108a064c0af8ba70ec626e466290b320862e649b886a313e919663b5815f17320ec2319c127181917d61028462839307240ae45e183ea0972179c3ad1e8a114215fc9f513a20bcc4e341938326057c4228702840b165477d4193908a07340af90630bc2081460682ad007207942ae865904ce064c0af803903ca178415f83bf0d223b4215fc15f181a049c83181cd0bc2081401c81e50aba196410092a1057e097411f884512ca17d46004205908a057c8318205181a0ab409382bf216e1a442fa8e2f17a625dc93e93808beb277c58584e115ca2cb22f0c15f200a05742f085f50aba22522f0d01d108a057c83182050bc242cc60682ad024e40dc15f82c507624d344cf873506a60dac19f8b0484b718cc12d8a2e844308841294845836a057a38fc6170e3e03644224c7788c6035c887459d8efa15b2174d01707be340c2ce82e891b7026404b88da98e7370c1198ef092cb081411189651b4e082c64c8c72840b353c1028c771a59120e30b84829933376c1188e8c991b3ce46b283f91e9d081610382051aed31de10582051ca531ce7be820b1af1307e60f8c731d1e08b47864c73846608c47374c1f9b2a37741178db292cb35e469082311a7d120e06c8252844b307c68b820b040a362a111c23f09060974290822512ca088a636c25304b9314e6298ed498c310242224483847e120a62cc01902f60152621c37104aa4742620c25d04ce03341294c35a6624222616d18d04c1307e6d48d1b04123612600ce671b1e36aa5fdc103050d2f9604080ba9427284c86c47078bd21d5c3834bdd84ae3f2210fc21f04b91abe12192be89a31aec3578bdc899f441c7eb8fa1099e13442cf85f497bb12e45818c7097a72ed41fd90b31da92ed68598d4a975717a43da4b9f8ed22e7a5d4c0cd21bd2e7e3b3826696671dac1d84b3182060a12500ca0124f110ce2198ecc95e32fec22e497f867a0cfc10e8c40869b2aac1a68ac684bf25fc57883571665097612f825c95ff1a2c57f4b21a0fa118257fcbe116612bbe225844509f22e3a576d1a1142d251e57f894715da2c82444cb9f07c90d465778351165d10fe21f888895ff2bfc4a3443f887e3d5c21a8dc4932b2ed44ca46118aca428c3084b31966212e25d3c25d2222099a12fc00b04bd25fe839897e974306140bf8e0c973f413c2cc4b8da4d611825c2cacd26a52dce69d844493cf06fc0d0495b832e0742081c10312b525c62208463102d06264e8818913e904ee09d8bdd096a25c24f2c9e713c926ce4d789b3137a4c5c7b14a6d935e29bc2d88a6c966307dc2d149eb95e61062083cf9b0c82018e083810300c60a021e1c3c313d52c5e579841e962b1d843684a5f94be383a250c76509412be699a8b0295e7175c68345db8bae176c67d4aeb89e6126a558cab91b9d2a361b5835f156126764ce85ba95132f4c6c449e78b6a279c59849e593ce2792543cf011ba205fc70d4a85a31a1caa53ec8b724d5299684a88aa934713dc24f46938d26444a2e2c5650abe17124ced18d0bf11b3e39f87350d9d264e93588b7241925ee2228d47089525be4c389931339251e4b78997069a25ea161c2c3134616d44a34a6197f6118a4f5c9eb167616c459c49e78b6616bc4f34a5f9eba12d47aa44138ece104a1e6c76b079929761af8c6c892b12b424a4a51826a2e12524c2911919) (ReplayFast.packedGroup 6 0x2a6c57a8b4d215a2d42140c2810622293a1b2c4971ac6268450290cc8667022408183331a110a068ab8ce3149e0eac12a830b039a05341408a4b08f50a066718a4f075e0eac12a8317061607340a9800b01e2440c81580cb19120a0483081e31fa2157430c83e306ca28dc6418afa86cb323c815800b01ba31644b79369082a29ac1b28bb91de9322664490810a6d292e1ba8a4a99c7293c1d5815320c207840f18fd100221574815844b087e0f8c59b8d3519c534fe044833324ea2cc269ec42d16d12b3656684d680af0c2c85b88bf0e6e191402b83b08ae315c47ae85751eb515c62b885731ebd2166708829b1ebd073e0e788589a770fd48e783f09a734e0484c924e96ef37c44c6cd4107f23ab24b5c741002e3f5242cc95d10b117766178c07058e15845bb435786ae17744c6835512d50d5e1ab8a709a6b343c6e68ced1a6705fc11989569a5b4cd464a4c858c2602344fc49bd93e232145ac45e78bce26f2690ce2504623932536cfa71f5e08c474045e794da4c5c2f34d1d9ef23a247bb8eb30e5e3c0a12cc4fb04b1346e883825309063a4a4bac9751a6910de6e38f5b086e3d5268bcf151c3e0a6c7c146ef87560972282d1af20fa08a43778504949f293c07849a5990a26945de4c858b6a2ee62d88b56949f033412e49bd937a4c5c4d74a05977200024eec427149d19fe4fb8c85140905d60ba867e934b16cc5ac48459df23a5c1498dfc9087210c42289a486930d241b089dc95f7364c6ea480d901a3bda512c35306d62bea073ce3d1b91031e80780e7018e2892479c8f31b69341e74180771b91326677a8f5d1d5a3a043978f5a951b35ac6af842f1a3d2576546895c992b326464a4d03806632ca678cbdb04c13376188826691e734741048d86818f030c06388f29633120c12e49a19ac62c6424b499b87663c6a255c4ab1d9d146606782028a2f14644c889a10a2e266a64bce2b1a8608247594c4784961a921a8c3511ea92f3e0438a6087a716fc1e94a49a22a2f3a15ec757057925ce2fc89728e5f08bc52444a186e641fa110c39709410346068822086eb0dd439745d98bb2337202dc01100b50fae0a883ea97bf0ecc62343d38ece0f4a5e7d1eb1f6d11c60198bde857b11c415e4acf8a56325a3a5c293179d17f65679208899b1d2c26645fb8bf617f442e4ba39866069a56fc09312c12a1e357845092db2b7c54344a381fe19e4251827e92a725b44a948f5812a23d24d8c09513610cd619a8450971b2e3424146178c2e03645d14cdd849e437a124c24904c51a3e2b3868f26612b3639b8acc97af3e8c79e4b1b97ae2c6a65ec10304fd14669a585188c271f1c22f861307c9323665e8ab48953337425a84a91c3131762308fc918b92b7e6468ade99bf33747b684ad1c35337670e8f7109563dd21f7c3ef1de1334e0e08463205d332693f841e997b2b0c23c890099330e6413f4bb78042265478b4b7d969a16c45a7429d853a0682582cb051e8114665be8519176d32360c181851b01309e6138bac98b331646ff8f0705263a62639cb651dd12e6e34f865a8a2b2e6c28a4c5d88be117406b933c98b331646f8829b1d69316614782911c392eb60e081a087eb32341fa8bad07f635825d6c3f51e792e8e19b88cf03a12c166b683f91eb926560698c5c90ab014423144e197460c6226dc4e109b62eb21fac3f707ea35a2257c19103a1128e324918e866f074419b8b30869b0d3425743519e8e12a47ae434d894621542518f52868f0d341a8835d068e2c1228ac9950a29134e3468fd70631132609b84d30e6e13221a6c34d155d12be7a684af1eb118962d8862497371454288851f133527fe4ff8b6889931cfc3a384c885470a8c141813102b1137e26f82c4821304249c84af781c23bb2140c281266a2d7a566c73f0e8e1d2c264406380c60a0a4fcd18d1f42120a42ac4a91e850bf60fa885484b7096c17e4855826a28740ab477583d630c40ca80550be91cf65f381568beb06543fd45dd86a60dac57b44bd831e42ba1e6c2990799125e7ae90c31c1d029e24b80a7097a1cf224bc73d0a7e029c585445586e214fa1e6cd6d1e520fcc7ae43358bba0cd45cd8496825f005400e877503c9029e053873d03261b0435a87670ac618b40e684131f723f440098c591599029e806873d03261b0435a84e709b216fc2de856300160e5c12b8771171618b4580852510aa06d41e685f50a6e029c21f813b025e122c4fc845500c23582286c5250a193166316877104ba46045c34b2f8c5a104a229c56b08a62b12486cbc504b91cf639e86330ff103165338b09166a24345a880c5167d27ee6bf89f59b82372a3a7c4271dd50d8e1b1874e88d73194235497989d2064a4b6c96d26fa25e24b3c7632221246e4fa89fa86c70d8c18082f512cd04ae48d812a923f247c04989909237246c597836b12f9246e1b0835f13411cf6639873d12361f5c45f8c59241131ce48d873d0fae22fc5678c59966627465cc87f89097212c5be4487890e26ba39ec73d1236274448d8c52987f1d8c5834c1f8106211a39ec7f912361cf4019800b19b6459c0c9807d19c9237e976800b174e1d8c46f4bd797ae0a641468dec97af38041458e9e97a7021467242fd935a26f417e89a69797021401043db8b2a0ac212fc34b128e097c18082f907b517d685791250be9)) (q (ReplayFast.packedGroup 6 0x46ec61781e50daa15846a288ab13de2d3c56a82f906bd023e29b808f0a790d7e4f78a9b036e20bc56a42fb85c61a4c88f40f9815a016c0a480f906720c1c1af80cd073a05d409f82c3056f42cc1f4412b9f8e094a07cc0ad01de002c0568339062a0c1c188814906be0e74038806f01f205d409f805b019a0b0c095925127020bec15b82c506c726f478542fb8016016c056806f00e2053c19c814906be0e741838175027e0c449c082fa825705240958b890ace190c59242fba1664b6c0f28ef70ef2157c17d902f08890d7e19c834b8622097219cd00901590b0e934855d250249a42b2856702561322056c05b032642cc7dd805b07ea0d2c19c8311149e002c0ac901b04ba05640999067222e46cc1888307062a0bb4493803505420b0c64280ac86970acc19cd05900b61aa217bc3ab149d0a8e5e482a2815b02b469c877885870ae463a40ad815a299a140c5b722a109ee0458503119d097e4d28aec84b30b0c4a0898b0b6226220eac43116dd016e02d80ed03aa139c02d814b00e201bc00580ef039a32d48509009180e42cc3dc855d0abe4c548fb8cd31092111412c85350a2a3cea12cd02f088a2f0a11ec259101d06de0db8a0883ab016c0aa814b09d2075407691bd00de1ee411e82011f42159c2cf812b09ad08f68de8fe3023a040c1ea8c4a83ab016c0aa8a0502a2052c038806f01de03b40e68cb504f61ee48048c07185e42cc2ee855f0ac23f4c09580170a6e112c21f813b16d106de52d8b7c827f2c844fc412b8f721d6208ec4431fc502b60db82fb16122d344c28b3f06be047204fd30b252e28e202dc28101d607548ee805b015a054c460809f09ce2b44111901713e242cc67c825513be314a04fc28101d607548ee80ad1182339407d83eb02a61d240a3803300b602043578223269e13a420a8563066604ac29f825d201a3ff404f90ff153229645a3924f047904ae6218504815b0a040ea91dd01d602b409581371f7a055c09f831120b104fe040800b16a64d3c01a802102e204ba056c05b050207548ee800b216604ac09b84c5097e055c971834b026e055c07591dd1f7a11c432880dd015a097411c8c2506ca2d2a095c28103aa020424b828103aa020435780eb23ba2e4422a84e880b70a040ea91dd01d60ce40a387491182016c111934e80b70a0407581d523ba0ce44608ce501f60fac3a480330102097c09584bf027e30ec02d8255206e4744859817926bd016e14081d523ba03ac19c8ce501f60204019825f02a604ac80b84e715a21d2409f83eb0016016c8598235270e0bdc1b183bf06be279479e42f7a6d22cac4b782f706be29042368a4682570a0407581d523ba0ce407d88c119ca0fac0a984e90256310c29f412b81021abc07583df0a0a40349c38a99025510568ee86b10d7a10545a443df9fb624bc3e3855d07bd0ce614081d501020ce424bc03518210ce6859828103aa020435791dd01d6002c9718b91191e194422a803517d64164493900b054233e49c3828906222c142af856118c60c6c19c92ef12fe13a425b813f092e26844f14497940e296c24b8b1d12de0d7c53f4497992e21047b7447181021abc12a83af16aa233a22ad1dd0d721b2c67d841586722a421a5c0351ee50756140900d03a908f67608e9b1c7e3c4c11e8f1084bf016401041d585020d2c0e6825f082a14fc12e81d5026a20ac868856303ea2bd20eac25f082a14fc12e828109ce03ac68d918d039a0d2c048800b08aa043c0a3847119ca2a640b090b3191e493c0ea8acf1e0911564a38a9920b1105612f81cd06960a040758415026a20ac86882a908e110565cc825f09ce07341a5828101d6002c49d88cd128e09743b4803520b2249c37880bb08aa2e4c65d853d27aa2bf424b8bc3191e10524a3c93b001627e468d8c8f0de22ecc5e189f11dbe35cc1058f76919b2334649905892771bc489548cd8ec2055c09990af039a4164493896b002e32ec558425f86961fe4274825f0cff19ec7f1425f839a0a04075834b0ff2051c5ba847109d2002c12f8255206e27445ff8927201642cc33d855d133207f409f894706ae4e2411a8b0512764da44c6831d0cfe34c417c86fd159119fe4dc88cd0cfd24ee1ab8235166a38cc6988d711276179a59ac9b31371251e005938713e226f4654425f839a0a04075834b0ff233940b0814716ea0fac2388121021e0244005825d13f22cd449390b30cf6251c5a8924f191e08d45828fa104be094c3a0833c96a307549c389df1d792cd61a589d095eb2dd40198cae83ab2cac4b781d5030e1ecc403910d21fa2efa4a3c71d21824c7a2bec57d08110d2e140834b062a41621a5c153050213a45f59059054242cc183831106962bd4859800b137a3bd21a5c25d0502249c82c80eb191e4e1c7d084bf04a6005c3a0833d069626844a34af5a49e43049c048219a5a0a0a140c0f101960324140936f10412b4600585c8836f2cd45b08b6b16ce06dc5b64acf95a229ac5ab85e916b51416044832d19fe05ec567838880b702241968cff071205ec5ff852b00b6141224bc15723d604ec098849688f7051c07d8ce518d211ea525c1eb186220ac8578ae094771b042e445038a06107a502d0170ac613a217dcb3514ce17ac5a642f185f60bc451d4619827634f200bc00b206e005c62044979a8a4cd4797441594ce) (ReplayFast.packedGroup 6 0x5b41cc8017034a06844b98cb30e5621bc0158533224a1ba48a2824f19f5043600b86c702e6043206ac01704c900de00b8199006e1d345968bbb01aa0436029826681ab066400b80370e9a2cb45dd80d50e62099a06ac199006e1d345968bbb04b902c60838342806f005c01b80d9149a005c058803701b205cc13140b1806e1d9c0b980d903e100de0cc816d073200dc0d181a506e602c458580170d9a177489240b1802e06640b68037034a0dcc1334037806e0dcc2368767160e014e35a8b2e806f014c122819902da06840588053178a071c273810d093a03541f080370356005c0cc816d034202c41cc8840835705540d54053833205b40d080a9006e071c2738399002e17d43ba8b6305d6014c24e912503571b343628c8f069506660b68399023e04946728995035614b40cd83bd035614c4273812502da0e64672811f178a26540cc812702a6463c45987350946158c42481ae877b4aa41de855f18c106ae273812502da0e64672811f178a005c4ca8199024e051c83f87fb16c601442b184a30cf215a41de41998332067422380870b7606ac210844b0abe102242acf491ebe12b47084849891e436a420cabf224920be1bd88258ece0e6427787090cc2199c358894e901b0c5c00b856321a22f340268a491f16190417b828482e70c5c0b94801837e070c67e40ab815638423f5d00712ed1f1e2e98ff5246d1ef63dd87eb189d1ee615390088f6f040c16e8ca300411eae100856717f51a3e73c82311b7d0d261a492a684eb09d4347478f901a3bb23acc6fd0b6d0b5639b82d519291d2659982608e8718d4602473d8eba0c0496547318ece4442395cca70bea02e2101d107231a080a393c01d002608745fb470f85420b4466c46f18b9242ec05346b9809a2fd2357c68b16291aa600b891c8d47005c1304073802e01ca349d0b31d6119c685980a68cc712fc5094643804e038405187930f1e1eac3c2930d022918462bd859524ed177601592c1157d17562bb86c10a2a20122dbd173063a1f44400836c8b4711445a490fa8b3f24f46fb8dfa8b3b405c7e4852884cb029c132422b97c208aa2a7c73711491456387870916061672282cd0d0402029a281c015003648e4635442b9c2238342158e0489bf2fdc130405ba2b2016a26ed1810bb2114226dd1d7227e09aa26bc8ed146201844d344c9983a1b3a262c8f514e904ae0e0816d0255130e0a18a1c895315842ae8bec892f005c9fd447b87f21ef2065c74d019511c627a874288db005c133445b981a2f3222ac63701ea33ba221c7b7271d008e50f8023134d10c68c08a868433174c10c44159b961bf46d643eb84ba1bbc44843e78aea1f943f387e110ee156c44785ef07bf169c32d42c589be136c16243d597aa0e721e1c125023e00846198bd2877b051c092811f073a00640428a1d08f50e761148227178a1d321bcd1fd00aa2f2c6724365922a024c4c5435f8526495a1a6c23f044645521a5cb4b134227c219cc01719b9080e900885504050bde00a801b00e50bae02480da85a7074c15e42c39402137215acd5b11e608c44ba8e7084bf15c47af8f331c223abc74183b50baa0c743a542558a621c720dbc44d08f9063e0578aa282eb2634752401f8e4e007a0a6c4a919bd04863958b3681db0ef496c40eb85a634fc0e840d187762e042f48b7e81972cc417540ad89863512055c17f1b9102968968e4c811f15642a785f68113327c1f340718b1607ca02dcc7f171e1c5a00bc1cd002e403402d401780b64284005805b002e4dbc0789103104a032403892e30e7901c600b80c901962f9c88b406f8ce231c435d8af880b7016c077805b00e201bc00b80890286047c0688963031e03b442d4089811e016c038806f002e002c1bc80a506fa03b412e8bf319ea32d46098fbd003a321461786d521660222052d00900b5023e02d8b13002d016e00b8121024e016c09082bb0016048400b8127125a0c4452780ab015e0294895817518ea023c12e814d01d61d346658cad02de3e845c6831520160a847fe855f097e3f1c5e1813b015a34720bac1210622005c0938a4f015e44ac0058c8f011e3144075874d19960aec8958311062a4f0c5d98ef71eb62ba42f3408f82420c4400b808f149d048682c801701e24dbc06480cb0e7a005c07880c92206032c17b89d681f339444a140d197de12ba056c9a504be27c2047ca330ddd016e15a8017839a005c850805b002e033480680f080b7005c850805b0326005c1a58fd0802f42cc056805b01f20ce400b883d180d005e02d80ad011e050c00b80cd00de01c407c89810e62118416183e9148a216c12a8c2f02ea4e0402d8b99088a203c3518b3a811f005c19c8255015a01bc066807100b603e44c0801d0016056c62d8137190a4a0407780890f9641bc36a8669244203445a986111806023c650844b083103462d180d10cc5022694083e913be30bc0f2856108b606dc76a4017815a01c419c835f028604841a69161078a15748898bef17f21ee442d807f0116022422380170a6d0d3619c835f024202b40a180f900e2016c0058c2f112a2e6433d8bef17f21ee436a855d0ac2216c03f90a92226022c0448445101e005c29d83c3069a32621afd0b3015a016c07c815b026e01bc1af83e918160f921afc0ad0672016c62d80f902b604dc0e380710016))) (q (q (ReplayFast.packedGroup 6 0x3cf21acc29b01ea18dc45a433b86763da21a5c0ad19950d0e00b80b886774f6437b43378382200216ac35912b9098e3a2826284ef1d1c16a41ad80a206b20b8c17104ed0bce0288c4685d70ed44cd41eb83d630c43b1894e85cb07044b842a587362bfa151c4c11e5d0a761cb82f284cb15cc5cd42638c920cda127c1cd1231044e2ca81128493072468a422787261d54340873283e307c451841898312271a10fc8db12ae26c4472421d883e2f3c20c4089897e0222101d09704b907fe42589fe83e323f4049895e83d32b1417c8aa6839742cc70941afa142064a0d5c017121d067e026807283332e542a3819282e725ec2fc4159808a48141eb414d9d5a3d741af8e0e827b0384660413992da255a098c90108de2aea083d2f7220e0b92019c1cd020e1aa4019410d980e029a019c10722ce01f482c803319b60ae40e6885b0325041e093905881b704f417140c58aba07fa05ad143214a12e2058c08507622ccc39c84de810b099c12e860d04a501be2898a8e80db045c86e91c6808f14fc1334037802e0e640b68037008e01bc03681590e9a056c36483170d6e11b4209860b0c1a3f7c06d406d80de00dc023808502be298c0238037010a01b40af4085806e02d40378047038e0214426816d002e052482388ad1f6602c41a18253149a28d2058c037008e02140a488ad01620dcc7d9806f002e099c10f83d28163052400b89290162463a05ac06f006e428405a408580de011c01b816d0732005c361815f010a04348c9408580de011c01b86c302b6057c42681c70aee05b41cc8017020e3944283848f0cee1bb426881cb1fbe1834113406f806e01bc3e593f9006e011c426806f0daa41bc0ad81c7010a057c0628bbb08d9031600b80b180562cb494f408582da4ddc058406f806e05b403781490e9a031404286cf06860cfc12086ee810b0314023806f02921d340b683990d661afc09881a1010a0d0c633806c810b021426e413180de005c0b68399021b00ac55f40c5806e0c5c06285690ac219047c7876708d90316023806f002e00dc426831505ee0a0a037c315006e011c426806f05463942037c037008e05640988133222e0c5c18a884d02da01bc15280c506861d04247820118d90316036806f0d7e0c5c12e82430c6101be18b801704ce00dc939406d862e11b2023c11f024a011c18b8145121a1d32023c125023e00dc0b68399002e018c00c810d0986011c2b1868b222a293436b4047873205b4086885b008e00dc08f812500c601f47c984a1002e265400c84c300da451409380c5027222b4580806e8273252c81386410c8a2934369410d806e064a062c6d520de41a44a5406d873205b401b811f024a018c0238081010a209c0c940638e763052023c127023e00dc0b6819d0a7e018c023806d018a066c0ce8125024e047c0b68399178a087414e8c14818b005c131406d82da128c19d4063824a047c01b816d0732005c2b18f99182601545e289950d4a4454837918e808f1d9c023833f1f3a1a12023cb0120dd00de0b6839909ce00dc023811f024e04946728bc5132a018c0ce80f912e6127443785330ec2451441283c300a2158c4104063806e005c023811f02da0e646728125132a122c5e29303024e054c0a381511a063e4c250837b00c6158c02a837917ce021c2168a770d1e3cfa031c2630ece029c4248ae0808f00dc273816d0732005c08680c5008e01b40318e5101f214cc1b986f310de240c20b8b71231a2d2467d84cd01ab24fc1334063802e031406a918d149a00dc03680c501aa04e429986f3002e139c023886f080a4634086816d07320534031830f026a20ac2148ab8829b1584320875119d211645c84063873200dc03680c501aa04e429986f3002e139c023886f133a4ddc031929108b233ec8048156827305b41bd852f228a06849d4812081ab01b401b84e702da0e6406a85330ec21ba437540d5818a139c0b683991df6159c8838563002e00dc02386f310de193420b874d00c62f5401a919280db005c2738037018a011c0b683990346273c0d288530a0646bc1b9837b027201b48838efb0ac63122036c017194e140c273918d029a404403685650bb6175c415820301a90536653861308ba21c41244139a35e04e40a6926b02410536813863b0e82404422e4139a35e0e648838efb171a15945d8902718ce0982023c16d0732127472880470a06126c84a86f31f0a442c2b38efb1339011e24e8399027214cc279834308c2048477d80470aca437c309412188ba176422f40c5806e139c00b80c5093a053409080f8829b12740b681a30a06329c24d83e10de63e144ce910a824304340628121038e139c24e8e51006e005c0b6839902720d0c5d5864719f6055c12082ea8243139c24e803702da0e6465a84c71712351445b8f850ace15844ce83c10a16323c0cf8120818b00dc00b810d02da0e640b9874d196a304c09880c50a7e06944b9886f0a6620bc13340c5873205b4263848b06e60ddc1bd80c50a661bcc43785f912d215a42b0841d002607a2062c37b06ee0dcc0b681a310a6323c0629299029905ce01b801709160434273816d0732071c0b9837306f606640d18853194e32cc1f0802b224a323c362813b018906660b9837b06ee071c01b83990a661bcc43780872692107467d855f21ea055a0b9c1c7006e) (ReplayFast.packedGroup 6 0x22c18a81a10b8e164c77081c50a561fb20e2d233038a127a1b6c26b1b210cee4fd817f0673214477c426585720aec025857b06720c549198bdb07e2171c2c9923322fa124c88b87710896111423184f9171e00745328b4a838715d477b408b8386022c22241c3838215ec0e1856913c2197423141c38896111427d81c3038215ec53089e115de33ac2b285470b8d083e7938e750eb236ea0d2cdbf02fe3bb20b4c16909fe132c7cb417182fe00a407a8637063a40ec08d41498e5e0d64799408d9d523d4c79683591cf901b634f806c80970554046804b005e07942af90b3060e432c00182b305420aec00b8311029207342368cb3041e06940b890e10cd608a445b874d09de188c248417188da0974306808517ee22c4613817112a625540b384b3115d069618881a508d9083e00b802f21664284106d31b07d1023685990a105660aec15c8779011a0c547788ef51df21a7c54041ed8bd61794468885c811b0aec15082b3214242cc0e6804b005e005c18a81491966023477b89771b5a3bc477a8ef9078a3ffc8ff408da6360fba025c02f03ca157c18390cb009603bc188808c82cb06dc25981651ea106de742822f1ebd05961178e7c811b01cc7ef82f700924a841ea808480970aec15082b3005e0c1c86590b303ca157c211808d036e0c1c02e82ed00e626bc4638a3d0032006c0258017062223bc52b831503ae29bc3ae83a91012202c40387c9100621fc106820f0b1607b42f385b1144218345fb839d0452255c45b84ef14d229c4927851b02ca1c142788c791ded06de01790b32142005c98d815507d1023615982a121660ce4005802f263602320d2c00b005e07942af830721960acc15d8073062201240e68cb9010a3f1c277906c811b111404687ea830b0c44927417399ae32b465940f38b62244a047ce0f1c0e0fe46934003a166000c15c8e1080df341480540078592431a001c2b9000601bc8598d7e800742cc00182bb0572072c1e086fd01e6023c7078e07086a187c2a6887d02aa349c1fc8006811f0ae404782b90006184419d82bb03960f0407982b305420a240d2808da0fa16ec45b8d1280070ae400190b3011a4284707408f886a381a046c2b905760acc1e081cb0dfa01bc85983c71c160a846f78185067603cc1448265111e224c7df883910ee45cc6f285df011a023c2a684231f9649ac70488ab0e45023e15c861f1c0d000e15c80032166349a001c185067601bc15d82b903960f0437e80f30aea0a84144836d2166382c70380e1086a0fdc0d2808d0006197c867800702e620dc0db400781c200943c5879700ca001c7fb4003886a223c44b88930f2a21dc001808f0bee15445fe43c783521c742588ba1132d0f1693588b720f90db615c82a106d9061619d806f05760ae40e583c10dfa03cc2ba82a10aae18dc6be862b0bee21ec3ca8def007a16041e283c71a4a37cc6f8818501450db68598dee86770ae415d81cb07821bf403790b301e615d46bf8e051c0e3ed4074844f10f6380c3ca91f5092e349a0d2cdef04d63792037d227201a01bc01a82bb0572072c1e086fd01e615d415082890812069419d8def03ba18dc1ef80811aae402c05d800b0abe05f4631831b1ca20db44df88cb15261ff42f1848887bf18dc37e8575051238146f2886b063a0f843ea8873111e0f7c9e641a58812069415d82b903960f0437e80f3051210a46f2826b083110a601a82a12016335c53d855f24fa318a204c03505760ae40e583c101e60acc14484230812095420c826b085610a46f4442b85120aec15c81cb01e60f04211806f083218dc0ee82b308124ac45cb86fd0aea381470383b50ba245fc30f8e6510f226ec43385ad0cb510a600b8fce88330ae41508dee84d71bf42ba85d304d621cc1f0cfbf0fc20f8220bc31d0a811026211806f05760ae40e583c10dfa03cc15982a10812383c07982bb0572072c1e086fd05420a2420b86371bdd105e2ba85f710f2219c46588c91cca196c2d689be881317342e885d31c2e38546f3861f01022ec46318a93001644447c8884687c318dc35541a5834a01bc9138440834b0acc15d806f05720f0407992270e3a072c37e842b14f501be03783e1010600d415982b9201602ec2af8f970349101601a8a5887c30a84159806f0786020c2e0833d07c200d415d82b903960f0437e80f3080a0c7480580bb14aa157c2979010880b315c6f243e185720a840378c571bdd01be15c82a1087637bc15d843d08760ae41f0806f201a297a037c3e105760ae40e58637056610f438e843b08460f0437e80f305420a247068e070c3e15344398fbf0fc201bc6f285d30d5501be2ef8c63116e01ba1f0c2b3057610f438e82b903960f0437e80f315050f4e2ba89b70cbd0f0e2ef8a7d18c50ee61d983b887830acc15c826e81e70ae415980f304df42cc6fe40f387820aec15c81cb05660a841448233216607341a68de31afe37bc67c900d201618dc11c8e0f0abe1584631831b116e0f0c693892b0f861f9c1378a5301e6127c70443c399f20904077933b02da32e21e0c2b9056642cc1e0822f1bf90f0615c90b31bc90ef66a9822f1a6d03c601a80ba819333e48aa80f122060a8406487248737189c2f4875711050e661168956872f1d6c5ce40318062067a1bdc2ab25490de607a86370f590cee19d842727b2)) (q (ReplayFast.packedGroup 6 0x8e423d8e2881130a240018041029a0f5400280c9078e187c1fc86fd0ae6108c15088750ee6045c75582cf087a0c6c75185411cb60d34044411790f6417425a8116859f21ec82e88730ede0a8400180050082053414483d501920f1c755843d1d464714750811705420a240018041029a0f5400280c9078e009c2b986fd18523a9c1fc82b3057612cc75482cf16ca0c447148b1104120d221e3c61f0dfa009c2b980f508aa12d408a86fd0f4a1ea43f0887706be0c6c18e84230bde17342e88c631cee10f473f40c987aa1bf40018005029a010415982a1057603241e38dbe81931114013857305121bf4211823309b603247528e7901ea0f7c60c87e887bf0d7c18d907c8193187c9c680a2800b0f540a685730082012c00182b305420a248598d531ac2350437e861f000a0f7c43987e106be0c6c18e8d3724ba012c0a6857307aa42cc1598d530dfa358430f82890542000c020800507be21cc2878d410c6e0774048843d0192357c2c583b515cd0f7e211854d0bde08cc2e88d1f087a357a002cd410c6e03d437e8423089611046b38083096a226c22a872f111e224c0028d3710ee50145fe43d5a166000c1508eaf01ea012c6b58027029a3cfc1fc82b31dee0f54020828907be046c3d287e106be0d5453343df829a0f54329804b1ad63cfc1fc831516b10f560a6804100960acc15d90b31e7e35ac1e3c3f906db2d6c167c255130d05360458abd0116012c0a690b31ad105362ba808b0082000c15982a10512009c8598ef51d5a1bf407a8637029a196c60c8896829b0b3c859808b05da0a2415c82bb0542000c2118041178e12cc1598ef51e7a05346e385751d5a1bf425a8f55087a3cc420b8e810ba20ed431b80f503ba12b47a38027078e0db4340867d0f790f1e21e8f310ba23ab407a84230bde306443d436d806a3cf46558bc705660a84176861d0c423f0444e886103ca1b6c2af856118c64bbc19f414d9d5a18dc37e8cab0aea08cc051878d0f261e5c3f0886710fa05345f1865b207e153418f86810eb61ab42e78cd4859f000c01385750082022c15982a105120b3c22a86fd05d742cc77a42cfa1663ab212fc23301450106859804081bb1bf431b865f111e0f7c449406981ea481a020c17d0116108c025800305660a8415d857107aa0f1c0c18041160a3d647a08f5d1ebe35b46e5843d0c3e009c79a80691c9e3174625908b168a4bb41a68ff3067a0d5a034c61f02fa32dc2c5820901ba469c99d886910da3a147df88770cd90106001817d07aa0f1c0c182bb011615c4211804b054201040ba8eab1b3a3a947568d411d5e10f430f86fd1d4617442f7887310f621d43b7881f106a1dcc8e28ea100d211349dd80899c520824166406993ba11fc72d80dd26750106001817d07aa0f1c0c182bb01160a8415c808900823d5c7ad80ab1c9a10f46258f270b120d3412f404187aa05f41e380890006060c15d808b0ae2108c37e80411eaa371c725843d1e62105c1a68e80808305f41ea83c70dfa000c0c181dd0c6e0224064802700d60aec045857108460a2417682eb0aa215542c3858507ce2f8c1af839306a60c7c81f887b10f21e24433865b0d3a16ac2d6886300d21fc402082ce85d705f41ea83c70dfa000c0c181dd0c6e0224064842305120bac6c4834d200e0db2175c00302fa0f541e381830576022c2b8842305660bac041843d0e3a3cec30f83f916ba002c42342eb800603d4144840907de0ed41758c4b1c8910262e8886b069a39121f7c1dd0811032615d808b0ae2108c0258d671ac235ac6b48d1f1a5210f430f86fd1896357c6ae82eb0ba2162406440898c6e077400181830576022c2b88423009602246b38d611ad635a468f843d0c3e1bf42c58d5f076a1744064c85d10e617ba044c637000603d40c182bb011615c40be82a105720a24013804301123cfc7ab8f5b01560fe421e858b04123ccc12f83b501024cec5fe80dd2585022600181830576022c2b8817d0846012c15982a105720a2437e83ef1eaa371c21e8f31076a174420b8e8101024cec80580c90aba157c2b0846104520c6c45b814d0e9622ec3f0858d1e9e223c7928fe501123d1a1f7c6fd0c6e03d40ee81830846162c10483ef034a3cec21e8f2b076a1744204cad906a639921f7c6fd0c3e469c434886d07bf1f8443b835f06a615321e3c2bb011615c4025800305660a849c38eed1aa63a5c77b8ef91dea36b4013861f078e38ec4ec847b19820b3406e886926761f8473489af04260d7a1e3c08b05663bd47768ef70c3e0aec77c82a11d2e18dc00180f50096354c0138dad270e15c42118289042a3ba49dd83c71896103c06e8846842b187c0ee83b3008a16241a68e690ba61f1c3dd8ad9042a003a1eac2bb011615c4211804b00060acc1508289012200a40bf81a5270e354c74b8ef71df23bd407081dd01ea18dc30f813d1c760f1c7748589069a25dc73483b30f8d0f1e7d093bb059211345e843c1896e12fc1eb8f2686270d7c18d806e86131ebc08a41c583ba115431b8005004e197c6b58d5f1ad2219c39785d11a6e156c2c5834d1a51022e859808b0af616542e3830906260714005900d14c6111483e8fa104ba02144fc83ca875304fc12e439d8c6e4392132cf5f1b9635b41198642838b022c2ca8d22811715ec80590b30896099415c82b30af6) (q (ReplayFast.packedGroup 6 0x1e448b98e85078a3cd40b391f281930aec01e80010096000c1448f410192372c0bf826481930734000800500960aec15c80c9036e005c6ab40c9862a419c88b8fbd188901b60bf80a2807f315c7af400185660aec000803d1df1000602582b3007a000467b8001056600f41e483131dd9000614482b30006063c020806d007a18dc01380f505760ae401f80c91dea0464308877921ca046c3d3878515ee000208cc2b3000600140c7804100da00f41ac8ee9023200fc01380f505420f1402283b3012225dc73481b10f1a028c776411985120acc001818f008201b401e8359007e009c07a8eeb061220a492981191dd2113c7764119807a0acc1448003031e010403681c306b23bac07a803f004e07741da8079061220a492986370ba21eec301889901923bd463d82bb05720f2430887791de2197c8e390e524761be434d82270086163a064c03f05120acc0018005031e0104036803d03860d640488637004e03d40348ef10f1e3bb430f813d1c7608540e28ee91de63f241668239095a41c47778e69097e0db4509403f856601b401e80910f1e0acc01e800300da024401f81a480030b24000403f85120acc001818f008201b401e80c91dea009c07a82bb057203841bc87791de2046445c87a705921e14000c00100ca07bc01f93af1c750de6036804101c20acc0018005031e00f40648ef5004e03d40ee86111dd20ecc02280650f061e1c3b681b1106201e4734847d198e3baa064c2b3007a0a24001818f008201b40e183590c6e009c07a8eed01c2187c1ff84851c7620b410a87e11dd203245f14359807a0acc77b406d856601b46db922705663bdc036c2b300da001462b83bc838b15d401384b50df60de2036c00518ae01b40be8575031e18dc020800500060acc6d68ef5006a071485882b3000a0f0c2e98dad006a07340018041004e063c07a81dd1dd60d6471d85a105ae3dca1e1cdad069239a20e2c5750c6e009c07a81dd1b5a3bd40e283490ba639a20e2cdad1dd200d41d980450b121dfc3bd8075017501b62ba818f0c6e000c020802701ea0774002804b05660a240e285d30786315c6d68ef51dda4e1c036861f1de20f5408d82cd0f4a47c477443d598ae174c2ba8637004e03d40ee84b5095a3bcc77783d51dd61d3c1ac8e3b042a31ca1eac08309e6100c20d8ee9089a01142c48bde859b000c0208027031e03d402582b30512439408d82c90f4e3e843b98e3b13b20b321e1c00518ae0acc1ded00d1b590d661da807b22d107160018041004e063c07a8289038a046c3d287e106be0c6c01e82b31b5a01bc73441c5800a000c15984b5096612b462b8ef31de207346d68e691dde402c6ab83490abe15840e243138082001415983f707f2315c7788ee90c223bd20e2cba9069501060258041000a315c6b54041800a315c02582b31aa6063c002804b00060a2418980410aea1bf40e28c571a3e05fc11981d50b6e12d469b8d6706da2a340458d5e838b000c020818f000a012c15981c502fa060c62b8d67069234dc1de8359080a357a0e2c0410dfa0c4c0c7804b00060acc1449227039a07141e18d37077a0f1e18e80a0878700d400282b30542402c6ab806f0692157c66b833f1f222ea43a08470838b1bf42ba818f000a012c00182b305420a246b384b50e5e34dc80683c303890d2601a8be48627001402582bb0626315c6b6431385720aec02580050692063c00182890aea1bf40ea83128693315c6b143138dfa15d415d804b054218e40c7800305121cbc32f888f0fc20d7c18d83132166347a189c04b00de489c69b41d5805205fc22a418f800a012c150818f000a315c00180270692075415082bb0d2600141598e97201a0c4c0bf8d9c86db13cc93543498542075400291e91d5d0c4e37e85751b3a2e9411984db0116396c1e28ea283ab0a8415d800500060acc189871d0692315c3498eab1d2e3a9425a86ff03a90c4e150800506260d2662b8eae86270a8415d86930566001462b8e970dfa3a94756861f009605d418984271d462e941e18083006a402c72d855f045e404405d852f14e10c4e59e8b39059f4ac45cb418f98ae350201ec03d000a3f0a0c2caeb003a100a0a6c4b3022f009c1bc40c985923e82050d24106bd022e11985d100f240fc89f80a0811342cc15d8f5e80830aec0258088800b012c15d8005008202268598d6c80830aec002804121663d02020c0410116001415d90b31eb9010685982bb0566022c020800507f20324044804b05723be47af87010c3e3d640c2818f022e244c68880e1082a10f487b411785720acc025818f000a0aec7af8ef9022e372c11980e111dd045e04592ed05760acc0028ef905421a4c0ca900b2416157c6318e85036e4842064d2b104aa2e5c85989890c3e3d7a044c3f9000a0acc15d90b31df229c44fb81b704120d347274005a1660a241598003009601040a6800505423a5c03683d51dda187c044808b019101b62b984b300d903269c38ef10192194c5a540c986222d5c5ac825d0d964442044c2b3000a022c025938700820aec1b640058006001401383d5029a15cc020842305420a2437e80c901123a940ee863708aa12d479d843d1e560ed42e8841707ce0c4c73c408981920f5437e8005029a15cc020842300060a84144861f078e02242a685ef045e173472d8bb1069a) (ReplayFast.packedGroup 6 0x18dc32d86990b9101ee15d82b9201a022203ac3930d024aaa037c3b3076a01d473a400d8dfa15d431b822f063a174c1af83e10fca223c3e7865b04321a6400685c30b061d2a003c03f0002063c1448007045e174c1f0813c800f00f41448003031e010401f857500021bf40a68027022e00742d2863701ea001415d82b905da01bc80680890c22001c0bf8233230e022c0508391063e01d402281150f4a1ea482e876f0fc21ffc43b889717c60dbc2f8865b0eba15442e786812556150c2a283d880eb3c8c78d836d1e3d001e00e828905720aec0018005031e000401f80410aea1bf40a6900d011218440e68027022e03d46e28dbb00f605f422a89fb00ea36f42e881150aea18dc0ee87a50fc20ee45f180071b1102262ba80891b8501ee00e900d000200fc0c780030082001415982a105760ae430886fd0aea009c144807b08aa03744078a85132501ee37e84ad011a0db403d880f0a7622dc08c408d867627d479b8233014610d49c6407b8a9e4ac41b6880f0a6a22dc110895280df07341448003031e01040138001007e045c2ba800505760ae473f806f1b22461c04580891cf639dc279853500eb001415982b9175a05a45c8406fa01a00760c7803f0c6e00040018041004e0014144801d00ea15d437e807b022e0274046806f08aa197c0be888f06921f8441c8e7f06be0d4c05683d30b9a21ac80880831f9613ac0c58e7a815b187c73c408d8dfa15d431b822f063a174c1af83e10fca21cc44787cf0be2196c10c85a7001a1d2a037c06f02fa0074002834280df01bc001803f095a023403d82890082063c0008075039a009c08b801d006a00140668e7b1cfe03c466b80b9017601f48058561015a32b2078c06f00f6000c01f84ad1cf6073400e8035000a03c40e3817281e3007404681cd006a0d2c2b081e4819b1bf411783c680df000c01f84ad011a01ec0208075013a073400e800505660a8415c83491aae01bc805800b02da394413c8b630aba0b0c4e780cd0412332c1a582d71c91023603d82890006010401f818f000201d437e809d00d2009c08b801d000a0acc15082bb1e9a03c4046817d023603e4037411b9cfa05941e3408d869210140b2808c81e31bf42ba872f08aa39f40be8348813b0a24001818f0082009c000803f00ea045c03d86fd0aea027407888bb1e9d045e37e8575096a060c22a40f180f6000401f8075003a00d40c78005000607347aa809d06be1f844478fe51e8e402c0b98561038e02b204ec07b003a00040c7831b063a01bc740407ba44e007203ac01d244e0aec2b8801d031e00fc31b804103ba001400182b905123d6c0348f5102920d7c3f487e7013a340442a807500f6020c08b8fcb1e4e17342c483b30ab501ee0018041004e063c07a81dd1e660ed43bd8043008a39343318f2680eb0ae415d8855007e000c680818f02920d7c3f48819051201040348f51000a003403a80f1032a01ec793858924be1d2c2e6840123f63cca03dc00505660a8408b84bf1e6611cc03d833f02350276001803f031e00740a4835f0fc20aec2b8800100820014144809c829300040c7831b063a046e0378e82813b00d431b802701ea1e94447811b0cbe05f40c1836b06923d5c7418a59029100760c7803f0c6e00040018041004e03d40ee800505760a2401e8571003a37240bf8f5b02b202740b8811b1d061e943b781671e4e0ecc022858924be48ec42e844d080217e47994167800600040bf8041004e0a240c780f502361e9c3c2803f073a0b247d08f3f1c9a0384021820900cd027600e8289000600140c78041000200fc01e82bb1eb601a47a88dc902fe009c07a81dd0572340442a8167030a3c9c08b84bf1e660ed479f8a13101e0384726809d00864a3a0c2c2891b92340442a816702fe009c07a81dd07660114271877682cf341c03c836d1e65056600e8041007a3d6c1fc8f3e803b0aec01e8571031e00fc0008041000a000c15c8289003a02246e180691b8d022637e817f046607542db808b096612c44558f2d06da39f200ec001007e1bf415d803d0ae2063c002800305720a2400e8dc702fe08cc0ea85b70116430c52f8e8106da3cc200ec001007e1bf415d803d0ae2063c020800500060acc1448089003a3644073831d0ba60f840508873279a187c0d2401d8dfa009c07a817f0466461c0ea85b7096a39ec73f801d1cee022e217808a803b18dc0ee84f3022e083c0ac84b715d6126400e8569083d05662c483b302b20f5c03a88131936107a08bc4bf0309022615d803d0ae2045c044413d90e64f3208bc289000600fc00082330dfa063c0bf80a1063618dc020802701ea077400282b305420f141a691db0472045c021858b0412324446187bf03b2217c03a8aca822f2a240458e448113000401f82bb007a15c40c78637000601040ee800505720a2404484b513f637141b68dbd076a174408b87bb0e961e0418d8041069a476c9368d88822f16242c58dbb0cc63622044c6fd022d00fe00282bb011200fa08cc31112a5032611782331b31022615d803d011200040018041004e063c00282b305420a2408c4089802e02240028035039a02dc03f807d1721022600282bb0112315c7a94089811200040018041004e063c00282b305420aec14480c907f6315c7ae900d023303d46e5817f046604543d287a91f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x35405dc0a51fa102b605d80ab0a7e0c3c345801701aa158c055853f0d16005c85a80ac8177434413e80a5275502b62098266815702942b180ab0ed202b405e8ab9019e02ec1239113179a3fc499e40bd8ed204d42b190d10c92098c12280dc817707343b48563061e2ae40678247222612f417440ad839a02ac3b481350ac6434418783291d8e074406781ac815702ac09a856321a20c3c34580ad006e09f476388d91bae02ec85a80cc8177166c38a8667184207ac5f080bd07b902b60e680a5026a158c868830f002e0e1c1c287610a6202b40e0805101921d0405d8b8305ee20aa064c1cd0ec21a2c55c80cf04a21c5c221860f0ff61092056c1cd0ec22cc413193228157073405281350ac6434418780ad0c824bac05586bd0192304c12280dd1d8e0ba206ed0d116f22032064d0d10c82029400b80df0d820c3c3458017006e2364303826681570294187868b01561fbc23b80c88157073405290d1015a190497580170d760374055900501fe3f7c39d40dda1a202b432080a5002e037406fc387070a0a145bc87150a05037634580ad0d76158c2cb90d10c82005c2bb856d094a099a056c0a5061e1a2c06680ad18de1b4c3b080c8819b0294187868b0d5e2f04064c8d9018300dc1c340ad8ac6029409a90d1061e1a2c00b86c7015a03fc05d808d048e098205dc1cd1f02242a056c6c7014a02ae2b18597026a43441878a49035a091c1318ab8814b04d434580a51fd614fa052c1cd0d1645042b190d1061e005c2368767014a4f2c15790b3125a42bc36890db0d1216fc60e900d093a154c579850d0a6e112430c40a5855a4342051c9e913a5028604e869305362dda04ec28f0522072a04dc1cd033102665e1800b091502360e6862d15c902260e68cb080f704d43d84079839a177203ac001058d01be8c6825c80db46342dd812080d7182c8c68c7680d307343ef40678b02301a032c0170c45017e0e6823f1e8a09741d6833705d1012e0648e91045a3782021c60b022621c2020c5b50e7900fe2ca914a807b179c12c8093090e03cc1b24027813213144ab40258002416200ec5971869003e15492ea800f00048304005804a00140b680071f76000482c81a0800b003c74180071dee000482c8dc9045a003c74180071dee0bb400080031f76009401e803f1d5e3fe4013804106423d7c7a486351c2203dc42a817d03b63d6c03b8029230600143d287a920ba3eb441c8791112e123404d91ef01823d440aa8d6b00be037c00e81bd1385010642a8aa8807f00f40078e83000e3bdc000831d20b2400c51640259f76003c74180071dee000401240278002009a01ecfbb1c22001c77b8001051e21647578027984a00549524025a0b237240558398803b0b2416880a4801f000482c80071dee000c7ad800d1ad60d347dd81e303c2455c72680ab0abe004c42c82090452438c49c400d80024022003c00725b635ac0e680031eb600047dd81e303c24554708855f260228a400982391fa608a4757831b05260d7c03487e31ea21efc4958e4d04962e42003c00725b635aa003cbeb1b92001c0018f5b00ba00940068093250a305c00786ef0aba004472682390906010c104892b0f8a1e2403383e319d900360068e4d001f2fac6e4800702fa07340008fbb14361bbc66c8e11048e0b640c087131ead00365f58dc9004a341c00380031eb60004021858b04123eec37789a71186384411c811103b1001e0038fbb1c21001e96d80071d5e2fac6e4802900063d6c0008d6b001a078c0f0855f0ac24c04009801504520a4c18d806906be3d443f4905d10323f647a483c1212900366b58beb1a0e001c75780f517d6372401481cd00063d6c00092850aba4c0437782930c6e08e40068e4d19b20b640d682d7048e0b248728d0112b61c4c50d400d8086162c10488c503b1001e5f58dc90052000c7ad800125b6078c0f08d6b0abe158451484a92602004c00a8e831a0e3934141828503b6010c2c5820905920c6c0f987c50f82215c3e786ef0472120c10d855920f21dec20e842101ee108c2758f4909e63d5c6808526800b3d2442a83b701ee48ea001cfd10003001400e91e90002000c003801d057240340554003800e007401f80030082009c0c780f50512003401e8f270c223d4425988a9117249ec3d382c902921e147d08dc91c9a010c0258f3f01c20192006c00518ae00748068041008a0ecc0068007007e00040018027031e03d40ee800505660a846e4800f0eda1ddc3c687e706be0d5479f80e10135003e6e48d0700f20f14799400d800a315c0258007003a00fc00080030082009c0c780f503ba001415982a105720a2480680ab1b9200341e2834d1e6639341da8079008648ec00784b310363d443088f270b523cfa025c00518ae001c00e804100963cfc7d483ed0c223c9a006ce83063a0284116900d01cd001e01e818f0002000c01f8089111e1f841af831f17c6224c43b88970f2a4174144801d0af6001c30d800d008215d437e814d004e045c31b80f503ba001415982a105da01ac03786cd0b86160c806807503da01b40d2811480db03a403683c51b7901d66c88e7902fe097a037c2890006063c000803f003a01042ba86fd029a001403d406b8c36169434c875b0b8601ac2ca80750bf60edc03740898512063c000803f003a001c30d85750dfa) (ReplayFast.packedGroup 6 0x41e138810683b315dc0ec42fb826a0bea03cc0ef00f103fe64a82df01fd0ade2058c5c843f002c50b821f19c2246c4f84259a20e029a11dd0611986095c5cc900904b1031e063809311f6241c490823b122d031e4788a3f144629cc97d806103a6181489380c681a3034453c42b58eca0dd48a987188147028c17f429f87560a7a0c6c1a90319086e2918a0d13fd0836017935683cf18b407b418d92da26420c4c1bb10e2122a0afc60d0c164be2073c01101de4b040734113802a044a0aed15503ce416400182b4813f027c95c41299f924e2c2314127802e3442080cc0f172d01c60a28a3a80131f847d682cb040e313c0048070812f005c9e5403d824e00f40808129012e0064073818d194904a60938bf50079049e01e80170066057a04bc013043500f601e8b330a7e005c04b81290b92049a094c15d203a04cc8598d3a824f019c106411f812e005c0af891101e5025e017803902bd00f601e80971251040629f8b33032600f400b93fb0b920ada01ecb330a7e00f408085c906c504061d887370a7e040201ec193002e14fc599811f07621cdc84b8357007a049601780f2807b005c7ef91850b9224440bc8129168e14dc98d917d058a376401e8f7a823f425c08f8ab712be0dac518411f96b60da44c34101858a04dc08084d4812f0ec439b8125012e047c0938017031209fc0b680f30325062629f8b330b920ec439b8125012e049c84b867315663e440c48193024a005c039931b009a45f41628e550432081c7bf431f8d820ac405d863f019a1722189c6c1056216542c98ee08613165496342f581360e9a04bd005033e22fa04ac095012e255a178c48307950bbe484897c83970a5c14a81ca85d312ac76942e79262055a0b9c6c70d6a05ca07fc0d5065603fa16bca190a3a281a166ccc5126d0b1e32e845c8577139c84a42b9a16637e2159c25d08ca1d22155c017173d0a968e2844f10462052150c1a70a7907f689291e3014d052605c838d249e188c8598dac825b07f40a48331025901662d080590241099606a84f9209908ae005803320b2249c1634203802200642f08c2283f3223416d415b826a3132080c017026e4074835815b009e3f7c08041db8da232ec345812c83633d6c1fd8d6a82e703542928172834f3e7c29b419b839e463c1a341919d0a39ec2568de4830b0b84067413182622ad20a3c02b04c9051600586c105620bdc05d85930b2a033431f8ee081bf1c7c13040b587d60952058c2ab22ad01a632082ab0ce9018e330866700c602c403183810e160a8c3b0866900d21f5c23640b197c20faa031c037054a1d8433486670cc222440588063054206a43848bad002e068462f8929030a05ac35881db05ce08ac2a4808480c702c415286610cce1d840318017024a02d438480d517c233c205ac8910ec21c6c05a8ba3034e1b947e381f904b9018e15286670e7e1d1c3588c2b2286064408f812500c61f740a281b081630a94058819b2286063444880df01ce130c12e40df83261b040a340b181621ae4152889105720acc15286610cce1d84101819317c21ac406a80df0e1207e45bd40b185660a9444886610cce02c415c800b04062f8462042b995420d6c13340b185660a940778891016214c46668084816303bc0158fed247201f405842b3854a198433386690ec24744631808117c2159437281db016a064c2988fec854b1acc361814786b6011a0a2c1450286051c0c942a38e221c2c06a42a193ce1c54498428fa47218fa034c4a700d10a1647b8a6b08f22a2a12dc25b050a029417889ad05de26a2128c251031d0a2602a8200850b269c517825b05ea02945154281826a02220d9ca5d0366235213ec36115b909e61d5853e81ef15dc07b856c84cb07bc05b40e981d2171a131c0170065097e9db9233100a15dc8a8861503b1096652580a6849715ec85d422798ae029a110c02b032a03ca0e8c69703a1086e0158fc484333b4460381928083075c020420f841e18c20b4c0d50dce05a210ac0550299083e140876300d1081638e898f0e2d07ce0b1832283df01f403f815883db33ac12941cd839a1eaa031c1cd00c507ae0e687b6816b073405a41db839a168a0ecc1cd0a29032e0e680ca83ab07342ea41d1839a10c2075c1cd01d5071e0e68332838b073469f41c3839a32f20dec1cd0c2d06de0e683348363073425741ad839a0a8a0ccc1cd1995063e0e682e8831707344444185839a2cc20c1c1cd040905f60e6865882e7073458b4103839a040a0b8c1cd15e505a60e689ea82cf07344a64165839a1c4a0acc1cd196905360e68dce82930734773413d839a32fa02ac1cd00a904860e68cce823707342cc4119839a2e2a08bc1cd16bd04560e684fc822707342dc4111839a2e4207fc1cd170503ee0e68b7481f3073459440f7839a2c0a079c1cd157d03c60e68fbc81d307343be40e7839a1b22070c1cd0a8d037e0e684b881bb073407d40d5839a1142067c1cd03a103360e687630dce1df205ec04f17e902ee9198804815b005c99d4047802e011c54e8b14815727c447584791429011e00b8a9d039a005c3f780470cce19845f086a2808f182402340a5814a0c3c34580bb162a199c86886410ac61fbc2739107054a02ac29f825c814b02f486880ad014a4a9400a907a819314fc23640bd815614fc187868b002e)) (q (ReplayFast.packedGroup 6 0x3a600690b31ac1007e00f840681a73ce47a084b31c0d033629f85c8813b211404e8693053637ba05dc1710889021e001803f035d01c617482b8807f03a401f86c10176084c220844b010601c401f86c10aee172464086f10046021c12e403f8d822b44360803f056216442c982a30cdd00fe01f82b10b221b049db856703aa18cc0d480cd20320ac42c983db0d8219bc812828f1dc1033615885910d824edc2b381d507b615dc53080d301ae33340918886807f0ac4360866f0d8204f42e482b10b22164c31780cd02d203dc15885910d824edc2b381d50b260f6c04c8ee1007e48c431f413d8562159c36093b707b615dc2e48af1019a087208cc83b224903de1588597028903a68998313002a0c7a05ac68b2111001e08c824b201a001a043c1f9276e1d8c2bb815d03b20f6c07480cd088246345c740418b2a002c12e82f10109001e3168007111a428404d40078af60104003876301d21c3409e844b2386064c003862d008203dc3b180e9027a1c3422584470dd241f48e186e70e7e18b43b181fd04a602d4043413d800e47a485080a681ef1d8c2bb80fd0e1603a2020c0070c5a04f43b180410aee03f49db90ef01d203dc0ec80cd0b2a1ba410e817a828b051427280a682f743bc2ca800b0312139421f8eed031a2ccc319895281fb223425340f78aee18b43b193b721de03a40ec80cd0b261ba4225857d0352021c07b4041800e18b43b1800b12b2229c38c854f09de010412a808701ee029c2228fdf20fa2bbc5998b1881ef470c0c94087a76e13a409b80870af20e3c87381131599021e00580a7088a3f7c17b8aef02f6045407e81590b2a4fb2020c959276e153c3b18719114e001c00581c709b247a40538fdf05ee054420f8b33117e203c86b81cb00ea272455288ff158a2ab43408040800f071c04381910ec6229c07b80070c5a059c9db802302a614d40d0812b04b9064607b862d02ce05942c9914a81ef021c9d8871c810f001c3168167276e04f43b181d90aee03dc07480cd0b2a1c2c10e862d276e03dc2ca8577058e026401f84e5101e0fc40a7818c807f13940a9880f0319001e003844b088a002c31681670a56021c0c8862d02ce00fa043d3b70842205c00c80871fbe423408883f0807700ec0b2413d8ace15a42b0813d2465084e38a825e83f717fc1cd41ef8c66055a0f6c7210e5218a20f3cfad03873cf4723892b1ac104e60d4813883234634011825c82bb18bc0f3406380c6227c133406380c6046608c86b50d6e06ba031c06327f218341f582ce825318cc9aa40a1a17642243b3827517b62ae204fc24518260a22011c31100460782028c1fb00a204a2011c00d04ae0c2c00881fb002a0eac3b58311062e005c05c828d03c630e47dd91550ac20a0c011809f0142012e0c8804b1b71028600a81e30ac20a0c2af91551f7630e4859801103f602840ae8d190009045e72e822d1b3d0286229932d114e127c08b409f83c6157c8aa8fbb18720a3485981c30456027c50b856b0cae4cb454f89ef13b602841098e58813f30e47dd822b22aa057468c829b1be9008e00a81e30ac20a0c14690b3002207ec01181c3013e08ac453849f03da285c4d08a8083db195c53389b5144e16d471641c38d26027477c4023958a269c518802309ae16d46974191809612020a3c63315c5045e4e289c11396084c0c840d18386045a063c63307a100ae00b802b04ce031c64783e902aa04140158c8f07d205543ed80970fae22fc2fe40c7a012323a015c14701a23cfc01580c708222ccc29f8dbf1e7a08cc2f3414787d2055464740d181a21dac0158017191e00bc7ef80f303ca404c2af89e10131034600b8c2d124500ae05c8017191e0fa40a381ef005602cc17b86b9044203cc220816d02de41f41308bc501be07b2063c01707d2323c017809702aa30f43dc814b180e40247ef82f700f201cc07982e31e7e157c0248fd3010a40dc1d6837106fa034408291112026278411e8991043e031c6df40d184c2037c5fb89e1244a2f5c068423d847a10fa0e1c27f02be070a148c02d107d0a1e3b493be850308a45fb421b80ce3d7a0e5c1cb163507fe10d81fe81a30eec0684271a0c2402459380a6849f281c12782d70a1e1444508816f0c66219482c9312849f251428f8a06837f005c0df824f215d03161c280c5071909ae5c993f884570274149826e82030a4413540c5a13a1b6205cc00b006a02a405b807d253e329c82c8001017227f480580850aba0a0410040bd93fa2e9a054c101201615842ae800b00664164062892700ea42cc30680b9015200044fe900d006a1f5c97680bd014e088c9bb822b17b20a1a115c20317d102f6805855f216600d407980bd044204860b782e4820302e482c800101cf27f412e40c5a0b202e401a800b258202a400089fd201609742ae80c50ce2039c03940c5848a015409040b9a0b2000401a800b254202cc05c8257201642cc0628fdf014d02e680688df20b240340809227006a002c059807d01062e1405c92a105fe108c7e7905900024034115892720160974042855d04020b7c138893f2526234c9c393bb13e20a943818ec2854b1c0c75e8d491d76397c1528eb8851b15ec00190b30de10026146800885ff182c5db41cb8396167a13dc17104f5071e00181ae838307040e341c5838207120afc00b02bd) (ReplayFast.packedGroup 6 0x18dc7d28be2812f0bac105894880cf021c36b4049812e42840aa804900ce02d40938008816b005c9fd8c2c812f402404b8001023d025e1488151029e00f400b8143012e410c85086d52012099c15680f705c60efc3488218803b02d400e40e78d060962060c023166640dc11d40bd80460c62044cead1d420fcc6a0407b826a00bc0f7406980d2283c7cd404d94863b7a005c00b018100be8048029001603dc64e860b005e01ec2318b23009901ee014800b01ee327406c80e6809b013407b869100f608640a58029001632744fe874d075101ee07b8633009a27f403d8c5b077d01ee07b804d13fa00bc50283be809b1d9c00590a1017900be4fe804d04ba091403d814b005e022203dc04d13fa097403d90ca8093054404b802f01ee002c6178c07201201cc079855f0092152c0058101010a1dac0149013193904060e08fd300e903de08080f701724284005802f180e42cc079855f1fa629b2080c10501ee02e404b81010246046410d87b9216e1a4c092820705962752092cb0f1c4d046608080970172046485981230d42285c1038d211b11048e005812501ee3f4c2af8c0682330414850826a820b306c07b40c180c6030207bcb332142040407b9009020a03ba080c0b90202019c7314101805e428408c8101216601cc3a9806d0e621f5c4bd846700f1040600581010219046600593fa821b0264014410b8052404c04c41018c160832038c07116d103de033800b01ed03ee001857b216604342cb90c7014a171a07bd3fb005503d68598dbe81df03bc58640d78c163e3423180d7023103be5ac830113e103a631982e681a718cc98940af814609f464e40a3926a2d6a04ac01701e501468c68050811703c40c14079858a13a410c4077867209ba022c1cf02da0d1a019c5af0b66285a014d0b3001100861d781b704820c14075400d9c66353469582071ae1002600b8009001a2e64703400d804236fc0148009001a099c130823900663ee47e890a10af613b4970801306e235847528f3f1e3a077407a83b3008a01dc73c82430452460417a407780ee1f4c10b4033812a3b340048c3d1e820a6400682610472099c1cf80211b7e00a479e8bd70ae600cc6b0820b142e22f41818bc11e3a1fd47d081e68067002461e8f411e7a15cc04a8bd71d9a00341338261004236fc0148c0711c2402401787b91e7e157c2b083711d4a00cc0a582f70ae60a6411c8bc5019e3f1c73c8231042e255c3e8818110ce3cec3a189a31e6d00ce08780d3107a470450b402180120254006900d006a4de400b80331c0e41640f282670ac20df45c2807917ae3d0479e8ecd1ac2064c1058495142e0aec79b4009812a3b340048dbf201a3cf40108e07006603bc6b0820b20862f5c776800d20b2285c79f8a9908d20b0c05782cc804300246df900d1e7a00d404a8ecd001a043c0458d61201203bc617807504ce2f5c29f8a17040e391c865804d05ba09cc07d80208117025476680091b7e403479e820b00ba043c01a819303ca478482c85611e822f5c03a8495142e3cdc08582ba80133cfc7768233012a3b3409180a30116381c0da88950cf6410c79e8bd70ade3a947a086370dfa196c4478fbf001245cc72382231cf1022e04a8ecd1dda048c11980a30122043c699813901d235846178f4100ea022c8c38f2b0c7a3cda074c10f012a017462f40a3812a3b347e89009134e3cf41058d60812b00047dd8f3f187241640f081e31c0e3d046df8013002a157c2b0809501463bb409c808b230e34cc7958f3719ce3f2a051c00d0355025600090591b7e028c79f400d817236fc04a8f3f001a028e11982311dda39e41d580e8801b02540068d6100063cf40518e47041226e2051c0950002078c2ae81e100223eec7038c391e8200346b08f3f017236fc1a6925b1cf23a9411880f7045628da04ac0b91b7e3b3404a8087185e30f48ab90431e7a35840538eed055e381c105822302fe3a9473c831d045a26ac4598956812b3d0476680b90c363cfc81480951e56203c051815d1fde0974138887313fa1f844ab813d034a3bb470386fd036a0402051c0b9012a203c2228f3f1d9a36fc00582311cf20d3405390a105661f5c49f82570145025679f8f411d9a02e46df8095028a3bb45cc8e07005205741188e7920fa0d341208327065a391c3388ea518fa056479c415d9d9a3d040a28eed1732381c14c82571e7e096c1538ea50c6e03d40ae87d7127e447c1df415d847202e46df8fb92142004433882230b2e080473c82c904da085a0a2c2571e7e3d0476680b91b7e0d1411986fd04b604047dc81b52142004470380750ce234cc2cb820105ba07ba080c7d7127e0b3c5eb8a94812b40a479f8f411d9a02e46df861b0b7609741388e7913fa08c42e98957012a17cc43987e1027a3bb40d281011c0e19ec752413d97320a9c7038ea517c60b2416583a31c8d025605c8dbf0846025421f813d133e3bb209ecf3f1e8202e46df800b068a34cc37e8e0711f206d41674123852e0a547a090431c0d03de07b805d0dde000c11c81c30f9a085a07bc10f00ba02443878ea5052603d431b8983063600041d586ef000633641c38385048e0b645cb8165220a1e8a074c25d047200040f0801303c6157c85991571f76000c074834d145208a418d8f411c0e0174752829301ea1b843f187bf0385))) (q (q (ReplayFast.packedGroup 6 0x2f402490b319b2029a00ec04104f20144338804100a2014c12b81930d6a0074887801b011a014c0208257221e42242df85bd27421484050852502f9014e020825700a21d9c85980a701d6076a028c767214203dc8098145005101060208b0a8087029401780da808318b40e390a10d9a19c485985bd0b7e0b6c29286b508261b340fc80b92142010405280430dea2bbc00c86650a09010e35a8767014a02e405d40418ece182c80985bd0b7e010c0708525008202bc037804300821d9c80985bd0b7e182c070852502ce298c3b390e700221a340c5404180de182c3b380a5202602e4222840d183a03e40218a6320fa1b342678040808702e43b380a5202642842df85bd0c16010c0fc82db00a614940798445014e103403580510dea0c241d240f381e6010e3b380a52026021c2df8325079e103402140f38ece404c2de85bf0c160b6c2928053036a07e404390a121ce004434491250316118a057c11321cd0296057802304ba0294230810c81d70e8c61e830c812b017404a40af814a02bc62e810c815f012411340a5805202940578a6a814b043407590b30172182c02480a5000230e400181e303c2404c9fc8b970abe004c3b5841f00160a7c16a804b270e2aca052c0490c1603ac8598193014e014400780e90fae4bb49fc8b9704ba080c8c681f707ca2d949638fe320be19ec07980fd01aa145c1c485392526029207ed18d16ca0bf4857850881e74634028800f020e078c0f0855f0026107c93f817905fa3f52074c0e9019503ae85985f9133a41f42dd926b08ae05e412b804901d608fc05340eb8092182c859800100062e5c005811107ea0522074c5971f7215ec0098172805f002c01740d181e606040c8935d01a1039e0c880e702b102ce02d80b281cf0c040c040db8016035459680e881ab002c0f7405582fe01540c28518810b0b440758084814b25241758ec11e2609bc24a8f08812b01245da400f801e01245e640739fc6050434a80730656192461b81bd0b3901ce7f181410d2a03541288e35065214a2007c67f014a13a4802803d005a053c0398095033e308c06d8645001d019603280f481bb0d4421b8b688127063c10a8c09182501c62198070807f19cc3b1803f028e03740af820e807f064c33980c10ec600fc583400780c603f4082810b12c21d8455a8101008e018c102850f01e603241a28129158602e40038123155e024c3f9880b07420bb407b93bf2166039c6e6412982462abc3af81b2821703f455a80fd018205ec082806309b2258409189cd1586024c03085b301c644243ce410581fa28da080c17b0262001c80940fd820203241bf825d0c1a03f2080c0c906fe11b2064c0472562040407e80c8820314fc0238cd10dca1b8c264846c81fb07e45cb4047810e03f408280fd0202254402341058d66011a080c669102103f6330866717b603f45cb40d384e21a8a068cad7020902d614980b48197012414640a98c66317a045c64f045501de0118b3280b718cc6084045960a023c14d9386801701140058377060e013c08680230751002e027805b001601140cb80bd0116304a027c0a9009e016c0058045032e02f403b8c128153013c022830706ee04fc377404f8002002c296853100b601141a2850f00460bb402780288117043403bc0d90ddd016e0228023006e0c540318386808b002c02290b30ece18cc02d81892142053c0d0810b02de2dca02dc029008a0c3c01b83150ece034400590b300c6143c319802305da016c08681310302028c296835d02721b7458f864f0139016e3b3863315b6182c80984630d9a419c04540458002005e005863300460bb402d85310a5a011400b90e3175a0d1c28782ed005240c402740178a5a14c4287843d005221c400b804f826206440c081390caa028a022c05b015202f4005805b0a6219cc31981a1233a2eb4859800b0a6218cc01180450a5a04a403b804f02aa2d2c08080d3140d013e09a863320ce013c41980ca8253127c2b081e281a701844a4405b804643c402d80d28197134c26783e50ace032a069c633175a0684086800b08d618cc0d0810d0c16002c9db8b9724c5016e086800b00462b4c0cc400b8c6604f400181c103521d8c0858003038206a43b190130c6602e40d18023001606ec1f583190c1a322c02d84e909764eec280405b8c66000c0e081a90172068c0b5802300160fac3b1860d2026034c094805b089200c4505812a80b7016c40b41c1870607020ddc6330375070600081a98c66008c0d48387037705b401281a2835318cc09ec0b9035103ce09e80f2831b082c68f40f381e6063207fc24701fd06de4fc812680a33e8402840678ed2019a0b4c30700f503ce0eb80f2815f05a453b4017802e02ba051c017014506be00b8c1e80c7005c03141a5802e07c20c8c0172311063600b82ee81bf005c06f4149802e0522098c0170261062600b8220804f005c0134183802e0a120c0c01715b9021600b808482ff005c179417b802e32320b8c017037502ae00b80aa82d3005c23a4165802e121a0aec017123d056600b89f282a3005c950414f802e3f7a0a5c017108d051600b8c9c8287005c66d413d802e242209cc0171a15049600b8922816f005c05b40b3802e02ca091c0171201047e00b89328233005c4734105802e2412080c017124903ce00b88e2816b) (ReplayFast.packedGroup 6 0x14c74e4039802e012401c845b19b100e600b83b1002e0dfc9cb8049004e42cc225853709f613e40494027804e30e401c8017004e455c2bf91e1055e004481b866f247a3f741004039802e0aac0139043187a01f2013c01d048e009c07481c6804f018400e8245048e005c859804900ba00e40f081e5000215742af807517320eb41bf837100a2009c63280cf05120b841324051872a042408a80cf05c20a22013c13b004e014406e8b6900e2019c6ef4075807207840008017076200e40f0800100c22fc4600804b03ca157c2ae805d003a091439b807503ea07ac88f4075802e1d94155806121662fc410082890032319420f927f00ea2644512897680eb029421b86a1108500e600e824500922fc40088013007201dc0428cd9040201d42b28cc9039902165e6801680fb01245e680a1076101de01c801500260044030805d003a091c00b90b300920eac1d68193035a2f3466c814d06fe17040ff813b004e01446ef4067831a093a030c083006a02da02ec049002e01745cc837d179a336202ec0490152005c00e8247004a0eac1d780a105b23eec13d81a080b706bc00b884f20b1013e1e68d0e808f402c01a90590aba0dc4290804702a202b40a5814304020d0403e874104a60072023d059004a1484805855d006a01240b6939705121ce400e872700b500de4a0807713da27dc1698118804714fc00b4007802e00dc0038a970a7e011a003c037000e2b1c51b809505da008c02781230c02030c45190ad22ea220455589610fb20ec40b690490e6a0842023cac5006e28dc0118007158e17a404a82ed009e048c4e681e90c4a220409a87f707621cdc45f911f048a08fc13480cf02c2011c555874d24fe25843838ac0808f0d548d24037946e008c0038ac70bd202540278037158a011c4e681e90b6218944428633103a2f340ad805d09b20ff455a4047806e28dc0118007158e17a43ab8095009e048c4b0808503a61c1c89c82bd15822a5c55d92c901b22734067813503d100de1a28a370046001c563804f024600dc5558373010a01840234037814e28dc011804f000e2b1c8568a9706360e2c36f83450246008c0278095146e001c5638061008e02441768067018e00dc28781fb1575029e51b8023009e001c5638061139a17a426c8ab50b66490c8848884808f038c2f482370f35001e1cf8a37012a0bb4027812311221d944b0808503a6029c1a28baf02c602ac0038047032622b438b805d0a1e1e7a055c0a7073e2ebc51b8345139a048c04a82ed112225840e980850046013c56281e905f202ac07280e3017e017460981bf01e902ae2d8875b02c61e743cc879b0f4222843fb87b3111643b40c383970c4a07b4087872d03e6056c05a84d90d4d029e04a82ed212d025604a8023139a41648308a37002e455c00181e1005a004c0558ac50b620bac00285e9014e365a055c095062e005a053c2b5158d01860308122812b048c04a8bb500c32ad403089cc814b108c1a18964814716d401940a180023362046cb5b0bd201ea042cadf024500de01b813e80cf0c3c345806718dd019623c811e806700cc03b404380860192005c00b036d01ee0058b5680f3002c066407780162852039c00b01bd01be00589bc80d7002c0c1405f8016348a028c00b01d9013e005817a8087002c0b84041801602aa01fc00b0b8900ee005824c8063002c9c1402f80160492016c00b035500ae00581268047002c561401f80162ef200ec00b0d45005e236800b81f6012401180172166029c7d0801d03260e8c2748257026e035400583bf140629aa005c017014a008c0538fa10016035c1d1825703260d341a7801d01723d9c0778c0100522e5c1a2801e8047008c005802d02d2005c502802b005e07247e4817712ce0a82017c017003a002c0b480790d2a029405c914d023a14ac85987ec805b00ac00b801d014a01e47f190170d2a092483582b70c9500ae00e802b01821d8c80980e7005100ae00b807b002e002c00e802d005e00ac12b807705f60aa4274815a805700bc00b802d1686007407780170fae00ac01888be805f00b400b801d12f100b601180170016007405281411fc6405c34a802d005e467c32584f509ee035c01480e70ed60942017c023005a005c80b800b25ee007405281c91f922f7423080ef07124a4c21c9386805b005c80b80a5005a07240bb81a6805b005c80b803101721fb48cf4023814a02e4859844a803f136405180d1030205640c888d70b6a20244038987114221fc00f8b4a802f0004005c0a5005a013c011801d017a002c16c8017005e183462a402f805a1bbc00b402d8016005c00e802d005e1dac0608257025a01cc274402f84ba005c024802f005a002c00e860d00be0e141c6803f018a00ec020403f8dd200fc0588f6a805f0074021819d0ff100b60058017005e1dac06082570326067c096802d02b500be0058017003a064c01785ed01ee0e341c2825b0ec61ba436c82190a921a54622400b809219c400180170016008c61f838c802f00740658077002e078400a81e30ac2157c02892ed0fae010400e84e114a2172c0424017a0c2455c1678c0d00a24bb4024801d01721c3c1a68b27067a095c1a38017270e36b404e81a480a7366c8388e5880a34bb48308049003a029c1a6915701a60b3c12b819b270e03bc75b4041803a)) (q (ReplayFast.packedGroup 5 0x32c0058241003200840378edc80330dfc00c402180ae0afa00dc00d008100560068041002e0eac000802518723eec0f0800715f6316400a824304ee0082006c0030d32005c065807b0b6200341d582eb00363ddc119802501e9006e00b800d0036002c015848308c241f481b915706e9006e046802d16b5003600186990196002c00d84830056003200dc0030d32005c065801b0063001401e401b8092000c34c80cb006e39cc046401980061a640658038800b00141768019002e425c01c4019800a0bb4024800300320bb434c801b0062005c84b80a9136500c600580370466006411240238d32028a00dc2eb012e00ca00cc035010202ca002c01704820014088831102a6071400390b322ae0272002c017212e006c8598039000a006200dc017212e42cc01c9059003323a402240058486402c0408047025e012a001c01700462e648598019010e008c1d580030ed20014005804926f215fc1608cf3002a006c0dc837b1f3601a47b3832b08ee046c963401b8032008c16080070092021c1d58005011e05d414582348033008c1d5800b0032006c1b880491f7200c400e803f002608a45c3401b9fa20066024800300460eac3b486d10d0e0a1c5c98005003a00441b88c870032006c90b804b8016157c0ef82808023012400381e100220f940278a02808b01249c3404391ba4dc411981b11ea1008e01180038006005a01dcd0f14060a2c044401f854e0c9c8df40038092007c1d58003000a42cc7dd800118720114003401f800a00ec032801e8077285c065800b001b0124006402d809200b2002cb590076018c00b93a1011a42cc7e88005007100ee5ac800b002e007401d80c9216639cc241802b001100ee02489f116b6023400b800b216600b401c8fd11f724034018805f00f2026c009859506e201cc5778042805b002c01680030002001c1b38d5a8073012404689f1006f002c69887b4804f059401b400b804e002c5a0803b0ca2012c00580388097009c005804b0ca200ee1a6803b004e002c025c04b15f500ee005803b007300e4025cc5d013100e6013800b01ea42cc61e802d1732013400b801d101e0eb401c8fe1000e0df40ae403b847e01b47a2833704ba00ec1d680550539009e805855d003a005c82c803504c642cc0058027013e06540a14027888202dc1a1807f109d002e01390b3003a091c122800b010610f41318035201606bc02d855f00b2048201cc245054e040c07f400b803a005c5f8804b00721cdc1d68afb0016014433d911e80a30124042404b803a08e400b804917e20eac61c870f1f76000457d804b000e022c028829b022e08cc6be40519292) (q (ReplayFast.packedGroup 3 0x9461c8fbb000e365c68b400f8006003400580490d32032c1d580252166010a005c00d0016003c241802f0051003e120800f075a000c34c80cb001a01248598c3d173242bc0ab8bcd01e204cc00f801306e20cbc0038011023600ea009d0b300061a6406581d1190e004c864400f80060034011869901960bac0188003001a008c34c80cb0016120c0178f77045e3a22006c017002a006c006909700061a64065802a801b0054006801700160eb400c8483001e0dfc9cb8026801f005c00a801b0032008400680030d32003c15f402b811a01bc7bb40219dbe013404680f506fe416200cc0170036005400680030d32) (ReplayFast.packedGroup 1 0x1216601ac0044001803a005c00680030d32032c011800b0756003c00282eb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31010 : (runProg 6 (evenMask 217) (s31010,get4 s31010 0) p31010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h48 h76 h80 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5284 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1887,Z6092,Z1887,Z1887⟩,⟨(R u63 Z2815 63),Z7127,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u81 81),(R (R Z5401 u86 86) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2054 u48 48),Z6504,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3025 63),(R Z7450 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4822 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z5694 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2340,(R Z6683 u118 118),Z2340,Z2340⟩,⟨Z3197,(R Z7714 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z689,Z5147,Z689,Z689⟩,⟨Z1542,Z5816,Z1542,Z1542⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6894 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3328,(R Z7848 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3663,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1065,(R (R Z5317 u86 86) u100 100),Z1065,Z1065⟩,⟨Z1923,Z6151,Z1923,Z1923⟩,⟨Z2873,Z7295,Z2873,Z2873⟩⟩,⟨⟨Z272,Z3860,Z272,Z272⟩,⟨(R u82 Z1316 82),(R (R Z5495 u48 48) u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2135,(R Z6548 u34 34),Z2135,Z2135⟩,⟨Z3086,(R Z7588 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z488 76),Z4875,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1455,(R Z5737 u106 106),Z1455,Z1455⟩,⟨Z2367,Z6726,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7736 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5189 u48 48) u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1627 u24 24),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R Z5344 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6312 u34 34),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z7350,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1332 82),(R (R Z5577 u48 48) u112 112),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2218,Z6588,Z2218,Z2218⟩,⟨Z3111,Z7639,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5063 u84 84) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R Z5763 u100 100),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6808 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7753 u34 34) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5208 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5871 u48 48) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),(R Z6995 u34 34),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3771,Z160,Z160⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5372 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),(R Z6444 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z7424 u34 34),Z2992,Z2992⟩⟩,⟨⟨Z366,Z4763,Z366,Z366⟩,⟨Z1387,(R (R Z5639 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2256,(R Z6643 u104 104),Z2256,Z2256⟩,⟨(R u63 Z3140 63),Z7679,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R (R Z5111 u48 48) u112 112),Z618,Z618⟩,⟨Z1515,(R Z5789 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2527 113),(R (R Z6841 u34 34) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R (R Z7780 u104 104) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5259 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1813 u100 100),Z6011,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2750 u118 118),(R Z7036 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R Z5295 u84 84) u106 106),Z980,Z980⟩,⟨Z1897,Z6108,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z7131 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z5410 u86 86),Z1288,Z1288⟩,⟨Z2102,Z6519,Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z7471 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4855 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R (R Z5710 u100 100) u106 106),Z1424,Z1424⟩,⟨Z2344,(R Z6695 u118 118),Z2344,Z2344⟩,⟨Z3209,Z7719,Z3209,Z3209⟩⟩,⟨⟨Z694,(R Z5154 u100 100),Z694,Z694⟩,⟨(R Z1550 u86 86),(R (R Z5828 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),(R Z6922 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1928,Z6160,Z1928,Z1928⟩,⟨(R Z2884 u24 24),(R Z7322 u34 34),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z282,Z3866,Z282,Z282⟩,⟨Z1320,(R Z5525 u106 106),Z1320,Z1320⟩,⟨Z2142,(R Z6556 u34 34),Z2142,Z2142⟩,⟨Z3093,(R Z7592 u34 34),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4890 u48 48) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1479,Z5746,Z1479,Z1479⟩,⟨(R Z2372 u48 48),(R Z6769 u34 34),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3238 63),(R Z7740 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z5195 u84 84) u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1631 u24 24),(R (R Z5853 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2654,Z6979,Z2654,Z2654⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1165 88),(R Z5350 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1975 u118 118),Z6340,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2956 113),(R Z7356 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4309 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5597,Z1341,Z1341⟩,⟨Z2229,Z6607,Z2229,Z2229⟩,⟨Z3115,(R Z7643 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z599 76),(R Z5071 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1502,(R (R Z5769 u100 100) u106 106),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6818,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7757 u34 34) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5226 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5903,Z1765,Z1765⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6999 u34 34) u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3510⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1235,(R (R Z5377 u86 86) u100 100),Z1235,Z1235⟩,⟨Z2033,(R Z6456 u34 34),Z2033,Z2033⟩,⟨Z3004,(R Z7434 u34 34),Z3004,Z3004⟩⟩,⟨⟨(R Z379 u24 24),(R Z4775 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,(R Z5653 u100 100),Z1392,Z1392⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6655,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),(R Z7688 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5127,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2534 113),(R Z6845 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7800 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5267 u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1823,Z6031,Z1823,Z1823⟩,⟨Z2768,Z7079,Z2768,Z2768⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1905,(R Z6131 u34 34),Z1905,Z1905⟩,⟨(R u127 Z2847 127),(R (R Z7135 u34 34) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3843,Z247,Z247⟩,⟨Z1295,(R Z5415 u86 86),Z1295,Z1295⟩,⟨Z2109,Z6532,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7488 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,(R (R (R Z4864 u48 48) u100 100) u112 112),Z465,Z465⟩,⟨(R u76 Z1432 76),(R Z5716 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2353,(R Z6704 u118 118),Z2353,Z2353⟩,⟨Z3216,Z7727,Z3216,Z3216⟩⟩,⟨⟨Z704,(R (R Z5161 u48 48) u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5836,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6936 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R (R Z5330 u86 86) u100 100),Z1086,Z1086⟩,⟨Z1938,(R Z6254 u34 34),Z1938,Z1938⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7333 u34 34),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1324,Z5541,Z1324,Z1324⟩,⟨Z2149,(R (R Z6563 u34 34) u118 118),Z2149,Z2149⟩,⟨Z3100,(R Z7596 u34 34),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4898 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1483,Z5750,Z1483,Z1483⟩,⟨Z2394,(R Z6777 u118 118),Z2394,Z2394⟩,⟨(R u63 Z3244 63),(R Z7745 u34 34),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5199 u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1655 u80 80),Z5860,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2665,(R Z6985 u104 104),Z2665,Z2665⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1174,Z1174⟩,⟨Z2001,Z6407,Z2001,Z2001⟩,⟨Z2968,(R Z7380 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z340 79),Z4615,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z5607,Z1369,Z1369⟩,⟨Z2237,Z6616,Z2237,Z2237⟩,⟨Z3119,(R Z7647 u34 34),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5078 u86 86) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1507,(R (R Z5773 u100 100) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6827 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R (R Z7761 u34 34) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z5237 u84 84) u100 100),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1785,Z5931,Z1785,Z1785⟩,⟨(R u49 Z2706 49),(R Z7018 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3799,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1262,(R (R Z5381 u86 86) u100 100),Z1262,Z1262⟩,⟨Z2040,Z6479,Z2040,Z2040⟩,⟨Z3013,Z7441,Z3013,Z3013⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4790 u86 86),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1396,Z5661,Z1396,Z1396⟩,⟨Z2319,Z6663,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7692 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5134 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1527,Z5802,Z1527,Z1527⟩,⟨(R u49 Z2542 49),(R Z6866 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z7822 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z940,(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),Z940,Z940⟩,⟨Z1827,(R Z6064 u34 34),Z1827,Z1827⟩,⟨Z2775,(R Z7100 u104 104),Z2775,Z2775⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1048,Z1048⟩,⟨Z1918,Z6140,Z1918,Z1918⟩,⟨Z2855,(R Z7152 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z267,Z3849,Z267,Z267⟩,⟨Z1304,(R Z5464 u100 100),Z1304,Z1304⟩,⟨(R Z2130 u106 106),(R Z6540 u34 34),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z7581 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z483 u12 12),(R Z4869 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1442 u84 84),(R (R Z5728 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2357,Z6716,Z2357,Z2357⟩,⟨(R Z3225 u118 118),(R Z7732 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z714,(R (R Z5179 u48 48) u112 112),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6945,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3697,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R Z5339 u86 86),Z1129,Z1129⟩,⟨Z1955,Z6280,Z1955,Z1955⟩,⟨(R u49 Z2932 49),(R Z7341 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3880,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u82 Z1328 82),(R (R Z5555 u48 48) u112 112),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2191,Z6571,Z2191,Z2191⟩,⟨Z3107,Z7634,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),(R Z5059 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5758 u100 100),Z1493,Z1493⟩,⟨(R Z2398 u112 112),Z6784,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7749 u34 34) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6991,Z2670,Z2670⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R Z5364 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2019,Z6436,Z2019,Z2019⟩,⟨Z2984,Z7412,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4696 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5615 u100 100),Z1376,Z1376⟩,⟨Z2242,(R Z6624 u118 118),Z2242,Z2242⟩,⟨Z3123,(R Z7651 u34 34),Z3123,Z3123⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5086 u86 86),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1511,(R (R (R Z5784 u48 48) u100 100) u112 112),Z1511,Z1511⟩,⟨(R u49 Z2519 49),Z6836,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3268 63),(R Z7765 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5248 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5960,Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z7027,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3814,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,(R Z5388 u86 86),Z1268,Z1268⟩,⟨Z2049,Z6492,Z2049,Z2049⟩,⟨(R Z3017 u106 106),(R (R Z7446 u34 34) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4798 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R (R Z5676 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2329,Z6672,Z2329,Z2329⟩,⟨Z3182,(R Z7696 u34 34),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z5139,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1533,Z5808,Z1533,Z1533⟩,⟨(R u113 Z2570 113),(R Z6876 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,(R Z7831 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z962,(R (R Z5278 u84 84) u106 106),Z962,Z962⟩,⟨Z1837,Z6083,Z1837,Z1837⟩,⟨Z2779,(R Z7108 u34 34),Z2779,Z2779⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u81 81),(R (R (R Z5288 u48 48) u84 84) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1892,(R Z6095 u118 118),Z1892,Z1892⟩,⟨(R u63 Z2823 63),(R Z7128 u34 34),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u81 81),(R (R Z5402 u86 86) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2055 u48 48),(R Z6508 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z7451 u34 34) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1420 u12 12),(R (R Z5698 u48 48) u112 112),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2341,Z6688,Z2341,Z2341⟩,⟨Z3199,(R Z7715 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z5148 u100 100),Z690,Z690⟩,⟨Z1545,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1545,Z1545⟩,⟨Z2594,Z6917,Z2594,Z2594⟩,⟨Z3351,(R Z7852 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5318 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1924,Z6155,Z1924,Z1924⟩,⟨(R Z2881 u24 24),Z7296,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z273,Z3861,Z273,Z273⟩,⟨Z1317,(R (R Z5499 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2137,(R Z6551 u34 34),Z2137,Z2137⟩,⟨Z3087,(R Z7589 u34 34),Z3087,Z3087⟩⟩,⟨⟨Z491,(R (R Z4879 u48 48) u112 112),Z491,Z491⟩,⟨Z1470,(R (R Z5739 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2368,Z6728,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z7737 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z719 u80 80),Z5190,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1628 u24 24),(R Z5850 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,(R Z6972 u34 34),Z2645,Z2645⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R (R Z5345 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1972 u104 104),(R Z6324 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7351 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4191 u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1333,(R (R Z5581 u48 48) u112 112),Z1333,Z1333⟩,⟨Z2219,Z6592,Z2219,Z2219⟩,⟨Z3112,Z7640,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z593 76),(R Z5064 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,(R (R (R Z5764 u48 48) u100 100) u112 112),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6811 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7754 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5222 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1761 u100 100),Z5872,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2695 u84 84),(R Z6996 u34 34),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5373 u86 86) u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2028 u104 104),Z6448,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,(R Z7427 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4764 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R (R Z5643 u48 48) u112 112),Z1388,Z1388⟩,⟨(R Z2263 u48 48),(R Z6644 u104 104),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3151 127),(R Z7680 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5114,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5792 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z6842 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7788,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R Z5264 u48 48) u84 84) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1814 u100 100),Z6019,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2756,(R Z7058 u34 34),Z2756,Z2756⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,(R (R Z5296 u84 84) u106 106),Z990,Z990⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨(R u127 Z2840 127),(R Z7132 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1291,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1291,Z1291⟩,⟨Z2104,Z6520,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4859 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z5711 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2345,(R Z6696 u118 118),Z2345,Z2345⟩,⟨Z3210,Z7724,Z3210,Z3210⟩⟩,⟨⟨Z695,(R Z5155 u100 100),Z695,Z695⟩,⟨(R Z1551 u86 86),(R (R Z5832 u48 48) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2598 49),Z6929,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u81 81),(R Z5327 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1932,(R Z6163 u118 118),Z1932,Z1932⟩,⟨(R Z2885 u24 24),(R Z7325 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1321,(R (R Z5528 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2143,(R Z6557 u34 34),Z2143,Z2143⟩,⟨Z3094,(R Z7593 u34 34),Z3094,Z3094⟩⟩,⟨⟨Z502,Z4891,Z502,Z502⟩,⟨Z1480,(R (R Z5747 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2382,(R Z6772 u104 104),Z2382,Z2382⟩,⟨(R u63 Z3239 63),(R (R Z7741 u34 34) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5196 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1643 88),(R (R Z5857 u48 48) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2655,(R Z6980 u118 118),Z2655,Z2655⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5353 u86 86) u100 100),Z1167,Z1167⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6343 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7359 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4311 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5598 u100 100),Z1343,Z1343⟩,⟨Z2230,Z6608,Z2230,Z2230⟩,⟨Z3116,(R Z7644 u34 34),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z600 76),(R Z5072 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1503,(R (R (R (R Z5770 u48 48) u100 100) u106 106) u112 112),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6819 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7758 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5228 u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z5907,Z1770,Z1770⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7000 u34 34),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3794,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1236,(R (R (R (R Z5378 u48 48) u86 86) u100 100) u112 112),Z1236,Z1236⟩,⟨Z2034,Z6464,Z2034,Z2034⟩,⟨Z3006,Z7435,Z3006,Z3006⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,Z5654,Z1393,Z1393⟩,⟨Z2295,Z6656,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7689 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5128 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R Z5799 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R (R Z6846 u34 34) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z7810 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,(R (R Z5268 u84 84) u100 100),Z917,Z917⟩,⟨Z1824,Z6032,Z1824,Z1824⟩,⟨Z2769,Z7095,Z2769,Z2769⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5306 u84 84),Z1025,Z1025⟩,⟨Z1906,(R Z6132 u34 34),Z1906,Z1906⟩,⟨(R u127 Z2849 127),(R Z7136 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3845,Z261,Z261⟩,⟨Z1298,(R Z5416 u86 86),Z1298,Z1298⟩,⟨Z2121,(R Z6535 u34 34),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7567,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z478,(R Z4865 u100 100),Z478,Z478⟩,⟨Z1433,(R (R Z5721 u48 48) u112 112),Z1433,Z1433⟩,⟨Z2354,Z6708,Z2354,Z2354⟩,⟨Z3219,Z7729,Z3219,Z3219⟩⟩,⟨⟨Z705,(R (R Z5168 u48 48) u112 112),Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6939 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R (R Z5333 u86 86) u106 106),Z1096,Z1096⟩,⟨Z1939,(R Z6255 u34 34),Z1939,Z1939⟩,⟨Z2912,(R Z7336 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z3876,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u82 Z1325 82),(R (R Z5544 u100 100) u106 106),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2152,(R (R Z6564 u34 34) u118 118),Z2152,Z2152⟩,⟨Z3101,(R Z7615 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4899 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,Z5752,Z1490,Z1490⟩,⟨(R (R Z2395 u106 106) u112 112),Z6781,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z7746 u34 34) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5200 u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5863 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,Z6987,Z2666,Z2666⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5361 u86 86),Z1181,Z1181⟩,⟨Z2002,(R Z6411 u34 34),Z2002,Z2002⟩,⟨Z2977,Z7389,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4636 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5608 u100 100),Z1370,Z1370⟩,⟨Z2238,Z6619,Z2238,Z2238⟩,⟨Z3120,(R Z7648 u34 34),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z607 76),(R Z5079 u86 86),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1508,(R (R (R Z5775 u48 48) u100 100) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z6829 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7762 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z5238 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1786,Z5935,Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z7019 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3810,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1264,(R Z5382 u86 86),Z1264,Z1264⟩,⟨Z2042,Z6480,Z2042,Z2042⟩,⟨(R Z3014 u106 106),Z7443,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z406,(R Z4791 u86 86),Z406,Z406⟩,⟨Z1398,Z5662,Z1398,Z1398⟩,⟨Z2326,Z6664,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z7693 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5136,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R (R Z5803 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7825 u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z941,(R (R Z5274 u84 84) u100 100),Z941,Z941⟩,⟨Z1828,Z6067,Z1828,Z1828⟩,⟨Z2776,Z7103,Z2776,Z2776⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R Z5311 u84 84),Z1049,Z1049⟩,⟨Z1919,(R Z6144 u104 104),Z1919,Z1919⟩,⟨Z2859,(R Z7154 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1307,(R (R Z5466 u100 100) u106 106),Z1307,Z1307⟩,⟨(R Z2131 u106 106),(R (R Z6543 u34 34) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3074,Z7584,Z3074,Z3074⟩⟩,⟨⟨Z484,Z4870,Z484,Z484⟩,⟨Z1447,(R Z5732 u106 106),Z1447,Z1447⟩,⟨Z2358,Z6719,Z2358,Z2358⟩,⟨(R Z3227 u118 118),(R Z7733 u34 34),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z715,(R (R Z5183 u48 48) u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6960,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5341 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1957,Z6283,Z1957,Z1957⟩,⟨(R u113 Z2940 113),(R Z7343 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3881,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u82 Z1329 82),(R (R Z5562 u48 48) u112 112),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨Z3108,Z7635,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),(R Z5060 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5759 u100 100),Z1494,Z1494⟩,⟨(R Z2399 u106 106),Z6785,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3251 127),(R (R Z7750 u34 34) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5205 u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5868,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,(R Z6992 u34 34),Z2671,Z2671⟩,Z3465⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u88 Z1228 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2022,Z6439,Z2022,Z2022⟩,⟨Z2987,(R Z7413 u34 34),Z2987,Z2987⟩⟩,⟨⟨Z349,(R Z4751 u84 84),Z349,Z349⟩,⟨Z1377,Z5623,Z1377,Z1377⟩,⟨Z2244,Z6628,Z2244,Z2244⟩,⟨Z3124,(R Z7665 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5087 u86 86),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1512,(R (R (R Z5785 u48 48) u100 100) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R Z6837 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z7766 u34 34) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5991 u34 34),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z7028,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3816,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z5389 u86 86),Z1273,Z1273⟩,⟨(R Z2051 u48 48),(R Z6495 u34 34),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3018,(R Z7447 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4804,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5679,Z1405,Z1405⟩,⟨Z2330,Z6675,Z2330,Z2330⟩,⟨Z3194,(R Z7698 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z669,(R Z5141 u106 106),Z669,Z669⟩,⟨Z1536,(R (R Z5811 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6881 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3325,Z7843,Z3325,Z3325⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5281 u48 48) u84 84) u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1838,Z6087,Z1838,Z1838⟩,⟨(R u63 Z2808 63),Z7117,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,(R Z5291 u84 84),Z978,Z978⟩,⟨Z1893,(R Z6096 u118 118),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z7129 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u81 81),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2056 u48 48),Z6512,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3045 127),(R Z7452 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4834 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1421,(R (R Z5704 u48 48) u112 112),Z1421,Z1421⟩,⟨Z2342,Z6691,Z2342,Z2342⟩,⟨Z3200,(R (R Z7716 u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z691,(R (R Z5150 u100 100) u106 106),Z691,Z691⟩,⟨(R Z1547 u86 86),(R Z5822 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2595 49),Z6920,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5319 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1926,Z6156,Z1926,Z1926⟩,⟨(R Z2882 u24 24),(R Z7297 u34 34),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z275,Z3862,Z275,Z275⟩,⟨Z1318,Z5512,Z1318,Z1318⟩,⟨Z2139,(R Z6552 u34 34),Z2139,Z2139⟩,⟨Z3091,(R (R Z7590 u34 34) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1471,Z5741,Z1471,Z1471⟩,⟨(R Z2369 u48 48),Z6735,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3235 63),(R Z7738 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u80 80),Z5192,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1629,(R Z5851 u106 106),Z1629,Z1629⟩,⟨Z2647,(R Z6975 u104 104),Z2647,Z2647⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6328,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7354 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4199 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1334 82),(R (R Z5582 u48 48) u112 112),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2223,(R Z6595 u118 118),Z2223,Z2223⟩,⟨Z3113,(R Z7641 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1500,(R Z5765 u100 100),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6812,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7755 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5223 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5883,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6997 u34 34),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3505⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3774,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5374 u86 86) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2029,Z6452,Z2029,Z2029⟩,⟨Z2998,Z7429,Z2998,Z2998⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4768 u84 84) u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R (R Z5648 u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z6648 u104 104) u118 118),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 Z3152 127),(R Z7685 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5116,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1517,Z5795,Z1517,Z1517⟩,⟨(R u113 Z2530 113),(R Z6843 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R Z7794 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5265 u84 84),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1815 u100 100),Z6020,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2757,(R Z7072 u34 34),Z2757,Z2757⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5297 u84 84) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1900,Z6120,Z1900,Z1900⟩,⟨(R u127 Z2841 127),(R Z7133 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1292,Z1292⟩,⟨Z2107,(R Z6527 u118 118),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7480,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4861 u100 100) u106 106),Z455,Z455⟩,⟨Z1427,(R (R (R Z5713 u48 48) u100 100) u112 112),Z1427,Z1427⟩,⟨Z2347,Z6700,Z2347,Z2347⟩,⟨Z3213,(R Z7725 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z702,(R Z5156 u100 100),Z702,Z702⟩,⟨(R Z1552 u86 86),(R (R Z5833 u48 48) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2610 49),Z6931,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,(R Z5328 u86 86),Z1084,Z1084⟩,⟨Z1933,(R Z6164 u118 118),Z1933,Z1933⟩,⟨(R u88 Z2892 88),Z7329,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R u82 Z1322 82),Z5533,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2146,(R Z6559 u34 34),Z2146,Z2146⟩,⟨Z3096,(R Z7594 u34 34),Z3096,Z3096⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4894 u48 48) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1481,(R (R Z5748 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2383,Z6774,Z2383,Z2383⟩,⟨(R u63 Z3241 63),(R Z7743 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5197 u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1647 88),(R (R Z5858 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2656,(R Z6982 u34 34),Z2656,Z2656⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R Z5354 u86 86),Z1168,Z1168⟩,⟨Z1977,(R Z6344 u118 118),Z1977,Z1977⟩,⟨Z2961,(R (R Z7360 u34 34) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R Z4557 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z5599,Z1364,Z1364⟩,⟨Z2235,Z6611,Z2235,Z2235⟩,⟨Z3117,(R (R Z7645 u34 34) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z601 76),(R Z5074 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1504,(R (R Z5771 u100 100) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6822 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z7759 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z5911,Z1782,Z1782⟩,⟨Z2700,Z7011,Z2700,Z2700⟩,Z3519⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3795,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1259,(R (R Z5379 u86 86) u100 100),Z1259,Z1259⟩,⟨Z2036,(R Z6468 u104 104),Z2036,Z2036⟩,⟨Z3009,(R Z7437 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z385 88),(R Z4785 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R Z5656 u106 106),Z1394,Z1394⟩,⟨Z2300,Z6659,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7690 u34 34) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5129,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1525,(R Z5800 u106 106),Z1525,Z1525⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6847 u34 34),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3317,(R Z7819 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z922,(R (R Z5269 u84 84) u100 100),Z922,Z922⟩,⟨Z1825,Z6056,Z1825,Z1825⟩,⟨Z2773,Z7096,Z2773,Z2773⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1031,Z1031⟩,⟨Z1911,Z6135,Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z7145 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z3847,Z262,Z262⟩,⟨Z1300,(R Z5417 u86 86),Z1300,Z1300⟩,⟨Z2122,(R Z6536 u34 34),Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7577,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4866 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1436 76),Z5723,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2355,(R Z6712 u118 118),Z2355,Z2355⟩,⟨Z3222,(R Z7730 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z706,(R (R (R Z5174 u48 48) u106 106) u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6941,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3694,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5334 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1940,(R Z6256 u34 34),Z1940,Z1940⟩,⟨(R u49 Z2920 49),Z7338,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨Z1326,(R (R (R Z5547 u48 48) u100 100) u112 112),Z1326,Z1326⟩,⟨Z2155,(R Z6567 u34 34),Z2155,Z2155⟩,⟨Z3105,(R Z7617 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4900 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,(R (R Z5754 u100 100) u106 106),Z1491,Z1491⟩,⟨(R (R Z2396 u106 106) u112 112),Z6782,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7747 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5864 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,Z6989,Z2667,Z2667⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1216 88),(R Z5362 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2015,(R Z6412 u34 34),Z2015,Z2015⟩,⟨Z2978,Z7391,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z5610 u100 100) u106 106),Z1371,Z1371⟩,⟨Z2240,Z6620,Z2240,Z2240⟩,⟨Z3121,(R Z7649 u34 34),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5081 u86 86) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1509,(R (R (R Z5779 u48 48) u100 100) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2516 49),Z6830,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),(R Z7763 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,Z5939,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩,⟨⟨⟨Z194,Z3811,Z194,Z194⟩,⟨Z1265,(R (R Z5383 u86 86) u106 106),Z1265,Z1265⟩,⟨Z2043,Z6483,Z2043,Z2043⟩,⟨(R Z3015 u106 106),(R Z7444 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4792 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R (R Z5665 u100 100) u106 106),Z1399,Z1399⟩,⟨Z2327,(R Z6667 u118 118),Z2327,Z2327⟩,⟨Z3175,(R Z7694 u34 34),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z5137,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,Z5804,Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6873,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z7829 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z960,(R (R Z5275 u84 84) u100 100),Z960,Z960⟩,⟨Z1835,(R Z6076 u104 104),Z1835,Z1835⟩,⟨Z2777,(R Z7105 u118 118),Z2777,Z2777⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R Z5312 u84 84),Z1063,Z1063⟩,⟨Z1920,Z6147,Z1920,Z1920⟩,⟨Z2862,(R Z7157 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨(R Z1310 u18 18),(R (R (R Z5469 u48 48) u100 100) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2133 u106 106),(R (R Z6544 u34 34) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3082,(R Z7586 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z485 u12 12),Z4871,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1452,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1452,Z1452⟩,⟨Z2365,Z6720,Z2365,Z2365⟩,⟨(R Z3228 u118 118),(R (R Z7734 u34 34) u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z716,(R (R Z5187 u48 48) u112 112),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6961 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3701,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1154 u24 24),(R (R Z5342 u86 86) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1959,Z6304,Z1959,Z1959⟩,⟨(R u113 Z2943 113),Z7344,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3883,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1330,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1330,Z1330⟩,⟨Z2214,Z6583,Z2214,Z2214⟩,⟨Z3109,(R Z7636 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),(R Z5061 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5760 u100 100),Z1495,Z1495⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6786 u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7751 u34 34) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5206 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5869 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6993 u34 34),Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z6440,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2989,(R Z7421 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z353,(R Z4758 u100 100),Z353,Z353⟩,⟨Z1381,(R (R Z5628 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2245,(R Z6632 u104 104),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z7670 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5104,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1513,(R Z5787 u100 100),Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R Z6839 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7767 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z5992 u34 34),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z7029 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1274,Z1274⟩,⟨(R Z2052 u48 48),(R Z6496 u34 34),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3023 63),(R Z7448 u34 34),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4816 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1407,Z1407⟩,⟨Z2338,Z6679,Z2338,Z2338⟩,⟨Z3195,Z7702,Z3195,Z3195⟩⟩,⟨⟨Z671,(R (R Z5144 u48 48) u112 112),Z671,Z671⟩,⟨Z1538,(R (R Z5813 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u113 Z2575 113),Z6888,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7846 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5282 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1844 u34 34),Z6088,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u63 Z2811 63),(R Z7118 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z979,Z979⟩,⟨Z1894,Z6100,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R (R Z7130 u34 34) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2084,Z6515,Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z7458,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4840,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1423 76),Z5707,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2343,Z6692,Z2343,Z2343⟩,⟨Z3201,(R Z7717 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z692,(R (R (R Z5153 u48 48) u100 100) u112 112),Z692,Z692⟩,⟨(R Z1548 u86 86),(R (R Z5824 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2596 49),Z6921,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5320 u86 86) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1927,Z6159,Z1927,Z1927⟩,⟨(R Z2883 u24 24),Z7306,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z277,Z3864,Z277,Z277⟩,⟨(R u82 Z1319 82),(R (R Z5517 u48 48) u112 112),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2140,(R Z6555 u34 34),Z2140,Z2140⟩,⟨Z3092,(R Z7591 u34 34),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z497 76),(R Z4886 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1478,(R (R Z5743 u48 48) u112 112),Z1478,Z1478⟩,⟨(R Z2370 u48 48),(R Z6738 u34 34),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z7739 u34 34) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5194 u84 84) u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1630 u24 24),(R Z5852 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,Z6977,Z2652,Z2652⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R Z5349 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6336,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R (R Z7355 u34 34) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4273 u86 86) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1337,(R (R Z5583 u48 48) u112 112),Z1337,Z1337⟩,⟨Z2224,(R Z6604 u104 104),Z2224,Z2224⟩,⟨Z3114,Z7642,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z595 76),(R Z5070 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1501,(R (R Z5768 u100 100) u106 106),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7756 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5225 u84 84) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u106 106),Z5895,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6998 u34 34),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3506⟩⟩,⟨⟨⟨Z164,Z3789,Z164,Z164⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5375 u86 86) u100 100) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2031,(R Z6455 u34 34),Z2031,Z2031⟩,⟨Z3002,(R Z7432 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4774 u84 84) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,Z5652,Z1390,Z1390⟩,⟨(R u76 Z2278 76),(R Z6652 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),(R Z7687 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5125,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1518,(R Z5796 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2531 113),(R Z6844 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7798 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5266 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1817,(R Z6023 u118 118),Z1817,Z1817⟩,⟨Z2767,Z7074,Z2767,Z2767⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R (R Z5299 u48 48) u84 84) u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1901,Z6127,Z1901,Z1901⟩,⟨(R u127 Z2846 127),(R Z7134 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3842,Z244,Z244⟩,⟨Z1294,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1294,Z1294⟩,⟨Z2108,(R Z6528 u118 118),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z7481 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4863 u100 100),Z459,Z459⟩,⟨(R u76 Z1430 76),(R Z5715 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,(R Z6703 u118 118),Z2348,Z2348⟩,⟨Z3215,Z7726,Z3215,Z3215⟩⟩,⟨⟨Z703,(R Z5158 u106 106),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5834 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z6934,Z2619,Z2619⟩,Z3373⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3690,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1085,(R Z5329 u86 86),Z1085,Z1085⟩,⟨Z1934,Z6168,Z1934,Z1934⟩,⟨(R u88 Z2903 88),Z7332,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨(R u82 Z1323 82),(R (R Z5538 u48 48) u112 112),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2148,(R Z6560 u34 34),Z2148,Z2148⟩,⟨Z3099,(R (R Z7595 u34 34) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),Z4895,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R Z5749 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2384,Z6776,Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z7744 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5198 u84 84) u86 86) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R (R Z5859 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2664,Z6983,Z2664,Z2664⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R (R Z5356 u86 86) u106 106),Z1171,Z1171⟩,⟨Z1978,Z6348,Z1978,Z1978⟩,⟨Z2965,(R Z7361 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4608 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5604 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2236,Z6612,Z2236,Z2236⟩,⟨Z3118,(R Z7646 u34 34),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z605 76),(R Z5077 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1506,(R (R Z5772 u100 100) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2512 49),Z6824,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3261 127),(R Z7760 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5234 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R Z5915 u34 34),Z1783,Z1783⟩,⟨(R u49 Z2701 49),(R Z7017 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3797,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1260,(R (R Z5380 u86 86) u100 100),Z1260,Z1260⟩,⟨Z2037,Z6472,Z2037,Z2037⟩,⟨(R Z3012 u106 106),Z7439,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4789 u86 86) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R (R Z5659 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2318,Z6660,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z7691 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5131 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1526,(R Z5801 u106 106),Z1526,Z1526⟩,⟨Z2541,(R Z6854 u118 118),Z2541,Z2541⟩,⟨Z3318,(R Z7820 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z925,(R (R (R Z5270 u84 84) u100 100) u106 106),Z925,Z925⟩,⟨Z1826,(R Z6063 u34 34),Z1826,Z1826⟩,⟨Z2774,(R Z7097 u34 34),Z2774,Z2774⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1046,Z1046⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z7149,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨Z1301,(R (R Z5427 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2125,(R Z6539 u34 34),Z2125,Z2125⟩,⟨Z3068,(R Z7578 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R Z482 u12 12),Z4868,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1439 76),Z5724,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2356,Z6715,Z2356,Z2356⟩,⟨(R Z3224 u118 118),Z7731,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z707,(R Z5177 u106 106),Z707,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6943,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5336 u48 48) u86 86) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1944,Z6279,Z1944,Z1944⟩,⟨(R u49 Z2921 49),Z7340,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3879,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1327,(R Z5550 u100 100),Z1327,Z1327⟩,⟨Z2189,(R Z6568 u34 34),Z2189,Z2189⟩,⟨Z3106,(R Z7633 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5057 u84 84) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1492,(R (R (R Z5757 u48 48) u100 100) u112 112),Z1492,Z1492⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6783 u34 34),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z7748 u34 34) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5202 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R Z6990 u118 118),Z2668,Z2668⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),(R (R Z5363 u86 86) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2016,Z6428,Z2016,Z2016⟩,⟨Z2981,(R Z7395 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4680 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R (R Z5613 u48 48) u100 100) u112 112),Z1375,Z1375⟩,⟨Z2241,(R Z6623 u118 118),Z2241,Z2241⟩,⟨Z3122,(R (R Z7650 u34 34) u118 118),Z3122,Z3122⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5084 u48 48) u86 86) u112 112),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1510,(R (R (R Z5783 u48 48) u100 100) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6832 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7764 u34 34) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5247 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1789,Z5959,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z7021 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1267,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1267,Z1267⟩,⟨Z2046,(R Z6488 u118 118),Z2046,Z2046⟩,⟨(R Z3016 u106 106),(R Z7445 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5671 u100 100),Z1401,Z1401⟩,⟨Z2328,(R Z6668 u118 118),Z2328,Z2328⟩,⟨Z3177,(R (R Z7695 u34 34) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z5138 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1532,(R (R Z5807 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2569 113),Z6875,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,(R (R Z7830 u104 104) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z961,(R (R Z5276 u84 84) u100 100),Z961,Z961⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨Z2778,Z7107,Z2778,Z2778⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5313 u86 86),Z1064,Z1064⟩,⟨Z1922,Z6148,Z1922,Z1922⟩,⟨Z2871,(R Z7170 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨Z1315,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1315,Z1315⟩,⟨(R Z2134 u106 106),(R Z6547 u34 34),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z7587,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4872 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1454,(R Z5736 u106 106),Z1454,Z1454⟩,⟨Z2366,(R Z6721 u34 34),Z2366,Z2366⟩,⟨(R Z3229 u118 118),(R Z7735 u34 34),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z717,(R (R Z5188 u48 48) u112 112),Z717,Z717⟩,⟨Z1606,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6969 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3703,Z88,Z88⟩,⟨(R u88 Z1156 88),(R Z5343 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1968,(R Z6311 u34 34),Z1968,Z1968⟩,⟨(R u113 Z2946 113),Z7349,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u82 Z1331 82),(R (R Z5573 u48 48) u112 112),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2217,Z6587,Z2217,Z2217⟩,⟨Z3110,Z7638,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),(R Z5062 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5761 u100 100) u106 106),Z1496,Z1496⟩,⟨Z2401,Z6788,Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R (R Z7752 u34 34) u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5207 u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5870 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R (R Z6994 u34 34) u104 104),Z2684,Z2684⟩,Z3500⟩⟩,⟨⟨⟨Z147,Z3767,Z147,Z147⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5371 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z6443 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2990,Z7423,Z2990,Z2990⟩⟩,⟨⟨Z364,(R Z4761 u106 106),Z364,Z364⟩,⟨Z1382,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1382,Z1382⟩,⟨Z2250,(R Z6640 u104 104),Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5105 u100 100),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1514,(R Z5788 u100 100),Z1514,Z1514⟩,⟨(R u113 Z2526 113),(R Z6840 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R (R Z7768 u34 34) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z5258 u84 84) u100 100),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1812 u100 100),Z5995,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R Z7032 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u81 81),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2053,Z6499,Z2053,Z2053⟩,⟨(R u63 Z3024 63),(R Z7449 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5692 u106 106),Z1409,Z1409⟩,⟨Z2339,Z6680,Z2339,Z2339⟩,⟨Z3196,(R Z7710 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z688,Z5146,Z688,Z688⟩,⟨Z1539,Z5814,Z1539,Z1539⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6891 u34 34),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5283 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1873,Z6091,Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z7121 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31010 ok31010)
