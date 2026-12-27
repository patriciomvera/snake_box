import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 9002758786880050085908) (lf 57349)) (node (lf 1826967) (lf 119854821228611) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 119858042454068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 1099000914557960212) (lf 16577896691) (lf 16577896691))) (node (node (lf 92918464454791) (lf 92369916657680) (lf 97863514603556) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 8855220860888101011472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 9298023799943902789678) (lf 16443482261) (lf 16443482261)) (node (lf 70926889558125) (lf 1099000916034355242) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 44533509398543) (lf 864780749122306076) (lf 97861903990832) (lf 44533509398543)) (node (lf 29140480991253) (lf 11274715160) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 8855364999165921312826) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 129755190755396) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598996) (lf 119859854393396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 92369446420508) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772246187) (lf 891817738707189768) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 1062924286098276360) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335431) (lf 3342697) (lf 801722102096216084) (lf 1335431)) (node (lf 12953329821) (lf 1135039058432458864) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682572) (lf 105564391342144) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724936103172250681444) (lf 122608834625572) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033385995) (lf 878307490117713936) (lf 134148203872292) (lf 5033385995)) (node (lf 1433647) (lf 8043600150440423374864) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 9298239972726016966702) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549869) (lf 115455096930352) (lf 16980549869) (lf 16980549869))) (node (node (lf 87970662170760) (lf 11275624500) (lf 5369266224) (lf 87970662170760)) (node (lf 93696104730989123407855654) (lf 95663954444312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315726437) (lf 1080969471202164800) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 990902975072010314) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 100066497577014) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 9297942725255005323292) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 122604942032908) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 1062926485121433612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1134986279256260624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 999912930287337614) (lf 131952670539872) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 134155384815652) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946263557) (lf 11275624472) (lf 9002812839971183280166) (lf 1946263557)) (node (lf 1071961176664227982) (lf 8855301925681393827856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 1080977167783411764) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 1004413779524010034) (lf 2105535) (lf 2105535))) (node (node (lf 12013756563) (lf 11275624568) (lf 1098999263142838320) (lf 12013756563)) (node (lf 1515577) (lf 1080963973643681816) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 131948912312406) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 129749620686943) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 1135009371618508858) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 864776898415689756) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 122604942393356) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 76971183046668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 1098971775351734308) (lf 4765048839)) (node (lf 101166412513416) (lf 837761899331797008) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470512453668972421186) (lf 8043600166933097791534) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615731) (lf 122606955397162) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 10939531288) (lf 9002812842170206535722) (lf 5301985295)) (node (lf 63225878437907) (lf 1134986279256850448) (lf 63225878437907) (lf 63225878437907)) (node (lf 70925010313297) (lf 7084387493895012302902) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034801) (lf 1098983324787834936) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312403) (lf 107214061436974) (lf 1098979471933440056) (lf 10537312403)) (node (lf 105565532897448) (lf 131948912230424) (lf 105565532897448) (lf 105565532897448)) (node (lf 1621361844068098148) (lf 122606687084582) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391789) (lf 801715503818375176) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 113262784593998) (lf 221207) (lf 221207)) (node (lf 56630687883271) (lf 1134992876326813724) (lf 56630687883271) (lf 56630687883271)) (node (lf 111225898279994892218925104) (lf 105013292957716) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293521) (lf 9003074034455920082956) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 8707628896098669903892) (lf 548869)) (node (lf 1318945) (lf 131948912312355) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 138549740404788) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 4228251684) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907717) (lf 878297594512916496) (lf 101160438923300) (lf 9731907717)) (node (lf 7315267627) (lf 837748699420852240) (lf 7315267627) (lf 7315267627)) (node (lf 12618104422856248672278) (lf 9298086850338686091310) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619436) (lf 122607894986800) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 44533509398541) (lf 981874339434151964) (lf 1098976173398310960) (lf 44533509398541)) (node (lf 64325255864357) (lf 119858042454040) (lf 64325255864357) (lf 64325255864357)) (node (lf 1876131) (lf 102262635233338) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 134148203995204) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 131952334995508) (lf 1269787) (lf 1269787)) (node (lf 12953542813) (lf 92369446699036) (lf 12953542813) (lf 12953542813)) (node (lf 8389501035) (lf 105012487913480) (lf 8389501035) (lf 8389501035)) (node (lf 3359031) (lf 666609713886167052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3375473) (lf 828743700665794580) (lf 1597579)) (node (lf 319523) (lf 92368640606224) (lf 319523) (lf 319523)) (node (lf 61028331806795) (lf 981897979739455566) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724936101522781798452) (lf 12818448420) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476770955) (lf 107212048089104) (lf 134148204068900) (lf 11476770955)) (node (lf 61026049777679) (lf 9297978747454954586128) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029609626) (lf 100062001020980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 6980100144) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 107214867333178) (lf 129749620391984) (lf 3422724115)) (node (lf 101717107957911) (lf 100059182432280) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852630117) (lf 981897974504931406) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 122610311200848) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 100066497855542) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1080949679992504348) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 76972189679628) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 8707610877302113878028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 91264834125860) (lf 10000343173)) (node (lf 96218610196615) (lf 6715317483540607893520) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 1135039058768003184) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528440393833) (lf 860288695038050342) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246859) (lf 10939170840) (lf 828755793683021866) (lf 10537246859)) (node (lf 7583703087) (lf 927820694518611984) (lf 7583703087) (lf 7583703087)) (node (lf 139103053766813) (lf 131948912230452) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 122607492726834) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 95668450787374) (lf 828760193340211250) (lf 1220629)) (node (lf 35737953558553) (lf 927847081589604376) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986798631) (lf 1080983764853325914) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 1099008066416705644) (lf 3522847) (lf 3522847))) (node (node (lf 14832345243) (lf 105564055715904) (lf 14832345243) (lf 14832345243)) (node (lf 680003) (lf 8855364982673246896156) (lf 680003) (lf 680003)) (node (lf 62129856913457) (lf 76972794044428) (lf 62129856913457) (lf 62129856913457)) (node (lf 3162443) (lf 1098955282677366796) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 108856349163556) (lf 13355786375)) (node (lf 12349415560) (lf 981877087407915024) (lf 12349415560) (lf 12349415560)) (node (lf 16309248211) (lf 9297978763947629002798) (lf 16309248211) (lf 16309248211)) (node (lf 8255332411) (lf 105014769516586) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892722831) (lf 10939727896) (lf 9002839863767970807850) (lf 13892722831)) (node (lf 102816619585683) (lf 92369445945368) (lf 102816619585683) (lf 102816619585683)) (node (lf 12987084341976450695200) (lf 8043645207327418089526) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 111063492804676) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677910035) (lf 107214061633582) (lf 6979977284) (lf 1677910035)) (node (lf 67623924949035) (lf 119854821228568) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742763) (lf 1004384089891045384) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 1062924286098178056) (lf 3359023) (lf 3359023))) (node (node (lf 778255) (lf 1080977171206242382) (lf 778255) (lf 778255)) (node (lf 15503843527) (lf 927837192024866862) (lf 15503843527) (lf 15503843527)) (node (lf 140753663541484) (lf 105013293121556) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359063) (lf 801722100888141844) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 81368424251412) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 10939727968) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 864793394311331898) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 105015306240036) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 107212047810576) (lf 1098979471933243428) (lf 1138699)) (node (lf 3288637453) (lf 79171280076816) (lf 3288637453) (lf 3288637453)) (node (lf 67626206978131) (lf 981880382721572910) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245805) (lf 14965833776) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 82209907429036952849072140) (lf 1080953531236483100) (lf 101160438923312) (lf 82209907429036952849072140)) (node (lf 11363716797751741530148) (lf 138549740404760) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1892515) (lf 927847082797678656) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 122608834707526) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 10939727924) (lf 3959644179) (lf 3959644179)) (node (lf 12886425756) (lf 6862972507520915324956) (lf 12886425756) (lf 12886425756)) (node (lf 139104396091627) (lf 1062954524547579912) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 765688905285795852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1062930883168206868) (lf 1089541)) (node (lf 1400995) (lf 837748699420622864) (lf 1400995) (lf 1400995)) (node (lf 61028197556239) (lf 1135020367070330958) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554908754148) (lf 122610311200804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476885643) (lf 107212048171024) (lf 801731996492890150) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 837748701971038224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 1080966172666970164) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 129757338239024) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 113262785265742) (lf 1098987168514752560) (lf 5570256915)) (node (lf 100617327796375) (lf 119852807651352) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 981897976518230094) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1004423677276291154) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 878307492936286266) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806208975238511067168) (lf 819740902141902876) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175194319) (lf 860288693293219852) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 765688909446594572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 801734195516096548) (lf 1006706695)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756686) (lf 864786790262145070) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 66528306077753) (lf 1004413778718703654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537246853) (lf 102265520603160) (lf 93465468076074) (lf 10537246853)) (node (lf 4362477585) (lf 1080943082923016208) (lf 4362477585) (lf 4362477585)) (node (lf 16980353181) (lf 119854821228596) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 1099000916571226162) (lf 1958079) (lf 1958079))) (node (node (lf 15944596496389) (lf 837765199141748782) (lf 1062947375842721842) (lf 15944596496389)) (node (lf 66524816023605) (lf 105561169854488) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781959) (lf 9298239996915272777818) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8707493781512778776584) (lf 3260709) (lf 3260709))) (node (node (lf 10537312397) (lf 105564055797824) (lf 10537312397) (lf 10537312397)) (node (lf 178127595151426) (lf 85769960734748) (lf 178127595151426) (lf 178127595151426)) (node (lf 70926084186193) (lf 1098983321835044876) (lf 70926084186193) (lf 70926084186193)) (node (lf 3440975) (lf 828739302619283468) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 13086654499) (lf 120952453464100) (lf 13355901063)) (node (lf 7181033515) (lf 1134999474738790416) (lf 7181033515) (lf 7181033515)) (node (lf 1810643) (lf 8855274920576303972398) (lf 1810643) (lf 1810643)) (node (lf 16980598971) (lf 1004411579963850794) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 92369916755996) (lf 9002920928561263624234) (lf 13892706439)) (node (lf 837769598262853778) (lf 864776894657298456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942181) (lf 8855364996966898057270) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 115461539381316) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159251) (lf 107214597963828) (lf 134148204068932) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 138546787385368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040960235) (lf 74771018940424) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 765686706665242632) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 10939531350) (lf 1319055) (lf 1319055)) (node (lf 1622152) (lf 1080959579355742254) (lf 1622152) (lf 1622152)) (node (lf 8255348851) (lf 909808494965243924) (lf 8255348851) (lf 8255348851)) (node (lf 3539287) (lf 81369229459476) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 81370840170516) (lf 1335429)) (node (lf 4362346513) (lf 131949449314339) (lf 4362346513) (lf 4362346513)) (node (lf 15839494346) (lf 102265856655418) (lf 15839494346) (lf 15839494346)) (node (lf 68727329415221) (lf 12818350116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 878304191582781456) (lf 1098987168514752548) (lf 5033271307)) (node (lf 1351106279309082636) (lf 6863008529720864587792) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 50033349713947) (lf 1080959575597514798) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719085) (lf 122609103093808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 1062950674377408560) (lf 720655664502898824)) (node (lf 31339772796967) (lf 864786790262095896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 1080969471202082880) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 1062972120894373958) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 138551552344116) (lf 10537361555) (lf 10537361555)) (node (lf 16912957596) (lf 8043564128240474112028) (lf 16912957596) (lf 16912957596)) (node (lf 16175177957) (lf 860268902083624972) (lf 16175177957) (lf 16175177957)) (node (lf 3440955) (lf 76970377641996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 1062930883168305172) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 981863889643962384) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532717255) (lf 119858042503258) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 129755190755364) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 107212048367632) (lf 91264834207782) (lf 1155085)) (node (lf 131403384938639) (lf 7600923328666862616592) (lf 131403384938639) (lf 131403384938639)) (node (lf 1567305453124927516) (lf 1080969471201902644) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105595) (lf 1004403883919212594) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 11275624544) (lf 6979977264) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 138546787024920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 1080977168320561230) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1099000918718709842) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 102265520914490) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268019740704) (lf 7600923335263932383260) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911055) (lf 122604942295052) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 828739301008605196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 945849385739436068) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 9297861653864642740240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756624) (lf 1080959575597154350) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13872496543863466164280) (lf 122606687420454) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 113262784528408) (lf 801734197529428010) (lf 3154255887)) (node (lf 11216124835161333678096) (lf 981863891657768976) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 778327) (lf 138546787385396) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 1004418177973239864) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182728842672787832836) (lf 107214061355054) (lf 101160439021624) (lf 10182728842672787832836)) (node (lf 105565532897448) (lf 113256140750872) (lf 105565532897448) (lf 105565532897448)) (node (lf 66528037642343) (lf 138546787582048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 8707529810309797806088) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 105564055994432) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 85769960816668) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991999184944) (lf 1004393986301149204) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3178833) (lf 1062926485121695756) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13745036271621) (lf 107212047581200) (lf 97861098684452) (lf 13745036271621)) (node (lf 129205167055019) (lf 7084333429808762830864) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 8043645202929371578414) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 105014769811498) (lf 16846119099) (lf 16846119099))) (node (node (lf 9346855575561) (lf 89620667072540) (lf 1062942977796407338) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 1080949679992307736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843811) (lf 100063611977782) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 122610311200836) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 107215269134388) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824091) (lf 783718704608559132) (lf 12550824091) (lf 12550824091)) (node (lf 16040943819) (lf 860288693024784392) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 74771354484744) (lf 3326257) (lf 3326257))) (node (node (lf 1269903) (lf 138551552344150) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 102265856147508) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896947) (lf 122605479460884) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 1098959680723779604) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 765693303735009300) (lf 90117)) (node (lf 1564815) (lf 119859854639194) (lf 1564815) (lf 1564815)) (node (lf 14698537163) (lf 11275075636) (lf 14698537163) (lf 14698537163)) (node (lf 16846332147) (lf 122606686879780) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731907719) (lf 92368640958480) (lf 1062947375842476068) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 783705508053106704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259220) (lf 927837187193028654) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926889558109) (lf 105015306240048) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 18143082815497) (lf 878307490923020316) (lf 990889780730806320) (lf 18143082815497)) (node (lf 64324987412517) (lf 100066832859160) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 927843785873408058) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 129749620613188) (lf 3326211) (lf 3326211))) (node (node (lf 10330428896601853558792) (lf 10939531316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 981877088213221404) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224444023324234301610) (lf 1004411577682149384) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375413) (lf 1098953083654111240) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3244397) (lf 7305712375291212873748) (lf 1597575)) (node (lf 12953329809) (lf 1135039060579942512) (lf 12953329809) (lf 12953329809)) (node (lf 15839494284) (lf 1080969474960392256) (lf 15839494284) (lf 15839494284)) (node (lf 112434676557187077582389300) (lf 111063492804644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 1062970465587003428) (lf 5033517067)) (node (lf 26941189349415) (lf 819734303461523472) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675210) (lf 1135002771931463726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 122609640030256) (lf 16980549853) (lf 16980549853))) (node (node (lf 87970662154376) (lf 13087604788) (lf 115454224400432) (lf 87970662154376)) (node (lf 93696104730989123407855638) (lf 1080959575597105176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 105561170116672) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 111057654505546) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 100066497658934) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 864776894657495068) (lf 516151) (lf 516151)) (node (lf 7584211047) (lf 1004393985764278284) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 1098955282677268492) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 91262686642212) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 756690508969115664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 11275272288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 1004396186532397094) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 13087604760) (lf 8707691956389057855526) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 864770301345923088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 113257751363636) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 1004418177570586674) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 13087604856) (lf 129749620686896) (lf 14161240211)) (node (lf 35737953558581) (lf 100063611633688) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449927751) (lf 8053850198) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 129757338239080) (lf 3408159) (lf 3408159))) (node (node (lf 10478164982626875768844) (lf 1135014320964337722) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 565315) (lf 9298023790048298139676) (lf 565315) (lf 565315)) (node (lf 62129856946281) (lf 945860934504169484) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 990868890009862156) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 97859890708516) (lf 9597689991)) (node (lf 12349415590) (lf 864783497096069136) (lf 12349415590) (lf 12349415590)) (node (lf 12470404365078690807826) (lf 819750796135940142) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615723) (lf 860285396771553322) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956875) (lf 13087014936) (lf 828755795293700138) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 1080943083460100112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555735073) (lf 8855274924974350483510) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034785) (lf 1099000916973879352) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 9003002001051137835064) (lf 10537312389)) (node (lf 12886417576) (lf 8053768216) (lf 12886417576) (lf 12886417576)) (node (lf 1925227) (lf 122608834625599) (lf 1925227) (lf 1925227)) (node (lf 3440941) (lf 828737101985251336) (lf 3440941) (lf 3440941))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 12027736550504854511682) (lf 95668786331694) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140753663541484) (lf 122605479002132) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162451) (lf 747678904554389524) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 9002776801278559600660) (lf 155655)) (node (lf 2214830105) (lf 131952334995552) (lf 2214830105) (lf 2214830105)) (node (lf 15772246155) (lf 864791195288076342) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 12818186276) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342520453) (lf 79168327147536) (lf 990893079265738788) (lf 11342520453)) (node (lf 2885984269) (lf 864770297587728400) (lf 2885984269) (lf 2885984269)) (node (lf 12618104422856248573974) (lf 95663954772014) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619420) (lf 4563918896) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 44533509398537) (lf 981891931620196380) (lf 101159633616944) (lf 44533509398537)) (node (lf 64325255864341) (lf 11275075608) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925351) (lf 1080966173204283450) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 134155384815684) (lf 3227913) (lf 3227913))) (node (node (lf 1946378259) (lf 131948912074804) (lf 1946378259) (lf 1946378259)) (node (lf 16980123835) (lf 1134999475544096796) (lf 16980123835) (lf 16980123835)) (node (lf 8389533805) (lf 1004423672310235144) (lf 8389533805) (lf 8389533805)) (node (lf 3408183) (lf 666609715228344332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3408241) (lf 8707691946493453205524) (lf 1335443)) (node (lf 352291) (lf 783705503086870544) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 113260972736590) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250566708) (lf 14965932068) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624254603) (lf 981874338628845584) (lf 1099008059235991588) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 7084387473004291375120) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9224371956382669815962) (lf 1080963973643681844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 14966128688) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 105564391891008) (lf 134148203774000) (lf 5570207763)) (node (lf 135802102669491) (lf 102258474123288) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 113256140816462) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 14966128720) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 107214598504502) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 85769960456220) (lf 1564855) (lf 1564855)) (node (lf 110620845065368920025317422) (lf 122604942131212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506497) (lf 765688905688498188) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 1062940778772611108) (lf 10000375941)) (node (lf 127005338443943) (lf 6862891436130552741904) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 138549740404856) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528440393785) (lf 1004403883113906214) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86321394720901) (lf 13086654488) (lf 93463052156970) (lf 86321394720901)) (node (lf 35737416622097) (lf 927820696129224720) (lf 35737416622097) (lf 35737416622097)) (node (lf 2072797) (lf 8053768244) (lf 2072797) (lf 2072797)) (node (lf 2023663) (lf 1062954527366152242) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 107214061076526) (lf 8117396152626348228658) (lf 15944596496403)) (node (lf 66524816023607) (lf 981890277923356696) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 119854821277786) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 5460866824533992112136) (lf 3178789) (lf 3178789))) (node (node (lf 10805813397) (lf 107215269314624) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 927827293198991388) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 122604942589964) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 8707664920497642422284) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 111055640854564) (lf 11208351879)) (node (lf 1400875) (lf 92368641196048) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7084387489496965791790) (lf 14698569875) (lf 14698569875)) (node (lf 8255266875) (lf 93464864260138) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222795) (lf 13087211544) (lf 990885382684442666) (lf 11745222795)) (node (lf 133603213631667) (lf 783712100156669976) (lf 133603213631667) (lf 133603213631667)) (node (lf 106390194929471084095471648) (lf 864791190456238134) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 111057050353732) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 129749620490308) (lf 3691192343)) (node (lf 67623924949019) (lf 1135026961187029016) (lf 67623924949019) (lf 67623924949019)) (node (lf 7449960523) (lf 122604673597448) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 1098953083654012936) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165191) (lf 95668786610222) (lf 13893165191) (lf 13893165191)) (node (lf 17181843694) (lf 81370236354580) (lf 17181843694) (lf 17181843694)) (node (lf 3408215) (lf 828743699055018004) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 891794094777827348) (lf 1106053)) (node (lf 2214797329) (lf 13087211616) (lf 2214797329) (lf 2214797329)) (node (lf 14832722061) (lf 927843789094633530) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 122607492284452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739467) (lf 819744752043212816) (lf 6979878948) (lf 1006739467)) (node (lf 7315267621) (lf 1080943082922737680) (lf 7315267621) (lf 7315267621)) (node (lf 51133398278171) (lf 8855419035764380090414) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 108858027065392) (lf 16980599029) (lf 16980599029))) (node (node (lf 82209907429036952849072136) (lf 1080971123422527516) (lf 945857082320945200) (lf 82209907429036952849072136)) (node (lf 11363716797751741530132) (lf 95661001654296) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990891) (lf 8855365002464456196160) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1004418178912763974) (lf 3326221) (lf 3326221))) (node (node (lf 3959644171) (lf 8053612596) (lf 3959644171) (lf 3959644171)) (node (lf 16913006778) (lf 7084333436405832597532) (lf 16913006778) (lf 16913006778)) (node (lf 16175177963) (lf 1062972116733624328) (lf 16175177963) (lf 16175177963)) (node (lf 3522871) (lf 76969035464716) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3506545) (lf 1098959680724041748) (lf 872488965)) (node (lf 1466531) (lf 864770297587499024) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 11275075670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 12818645028) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 828753594659766310) (lf 13624369291)) (node (lf 96218744414351) (lf 8855274904083629555728) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 102262634922036) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 134153237332016) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 11275624534) (lf 1062960569982206000) (lf 5570453523)) (node (lf 135801968418983) (lf 6442876952) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 1080977167783559246) (lf 6778560549) (lf 6778560549)) (node (lf 3244315) (lf 115455701016658) (lf 3244315) (lf 3244315))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568816) (lf 837755299040804892) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175194287) (lf 1004403881369075724) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 8707628891700623392780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 828755793682972708) (lf 1543577607)) (node (lf 127005875364007) (lf 702640713149677584) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513262256791076880) (lf 927837185984856110) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926621024313) (lf 122606687223846) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 702640716170477700) (lf 105564055535640) (lf 1062942977795948586) (lf 702640716170477700)) (node (lf 7583834161) (lf 79172890968080) (lf 7583834161) (lf 7583834161)) (node (lf 1826911) (lf 1135026961187029044) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 122607895085112) (lf 1827007) (lf 1827007))) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 1098976173398556722) (lf 29139004497941)) (node (lf 66524279119897) (lf 1135012667535654936) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 1135026961187274842) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 666607514057605128) (lf 3309861) (lf 3309861))) (node (node (lf 14832345237) (lf 107215269396544) (lf 14832345237) (lf 14832345237)) (node (lf 178125514752004) (lf 8855419025868775440412) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129722499121) (lf 1099000914021089292) (lf 62129722499121) (lf 62129722499121)) (node (lf 3457359) (lf 828739304229896204) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 107215269134371) (lf 6979715108) (lf 13356032135)) (node (lf 58827831894059) (lf 783705503489703952) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007251) (lf 837765196256067630) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 122606955659306) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 107213659275292) (lf 1062942977796210730) (lf 13892968591)) (node (lf 1089973376620322978) (lf 927827290380009496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876647) (lf 1080963973643943990) (lf 876647) (lf 876647)) (node (lf 141304157569216) (lf 115455096930372) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12282159239) (lf 102265520603188) (lf 1099008059235991620) (lf 12282159239)) (node (lf 11585104751532957909018) (lf 131949449314328) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846266603) (lf 74773166424072) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 8707628889501600137224) (lf 3522863) (lf 3522863))) (node (node (lf 1564833) (lf 13087014998) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 95668786888750) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 122605479264276) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 990873288056274964) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1062930883168043028) (lf 1597573)) (node (lf 6509830161) (lf 131952335061104) (lf 6509830161) (lf 6509830161)) (node (lf 14765605004) (lf 927847087629516864) (lf 14765605004) (lf 14765605004)) (node (lf 68727597867109) (lf 6375899172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885804043) (lf 864770297587589136) (lf 120952453726244) (lf 2885804043)) (node (lf 1351139265060618252) (lf 7084369458605781860368) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 67626072694811) (lf 95665565466670) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050869) (lf 6375997488) (lf 17249050869) (lf 17249050869))) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 1098979471933243440) (lf 720655664502898824)) (node (lf 30239992635415) (lf 927837185984806936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990819) (lf 981890278326222912) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 1098987173548294214) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 864791194952532022) (lf 10537361547) (lf 10537361547)) (node (lf 16913006748) (lf 783712103512260636) (lf 16913006748) (lf 16913006748)) (node (lf 16980517101) (lf 1004384090159480844) (lf 16980517101) (lf 16980517101)) (node (lf 3473723) (lf 76971182948364) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1098959680724140052) (lf 1409392645)) (node (lf 1368103) (lf 79171279847440) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 1080983768611553370) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 129757338239012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957195) (lf 1134996725959720976) (lf 91266444820518) (lf 1140957195)) (node (lf 855780147877691534) (lf 864770299064221712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846287716380) (lf 105561169854516) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105591) (lf 105015306387506) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 13087604832) (lf 129749620490288) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 864791188308672536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449944167) (lf 9298239990318203011150) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 122610311299164) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 1080966176089964602) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526433) (lf 8043645193033766928412) (lf 12953526433) (lf 12953526433)) (node (lf 16040911023) (lf 891789698409218060) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 76970377740300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 990885382684229668) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 783718703803252752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 95665565106222) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 1062972118746890278) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 10939449368) (lf 7748434245155675324458) (lf 5301739535)) (node (lf 1466419) (lf 9298140877041540218896) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 131949449314356) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 105015709335608) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836929063844724740) (lf 981880387217866798) (lf 1062950674377506872) (lf 10182836929063844724740)) (node (lf 105565532897448) (lf 1080977167783411736) (lf 105565532897448) (lf 105565532897448)) (node (lf 1621357445551800420) (lf 1135039055815180400) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309863) (lf 9002677715489687502856) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 107215269593152) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1134992876326617116) (lf 1630279) (lf 1630279)) (node (lf 111225344864161882050265136) (lf 860280997248581652) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3211601) (lf 990868890010124300) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188959098322862084) (lf 734172510832263184) (lf 891810587452260388) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 7600842263873569800208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007261) (lf 864786792409727022) (lf 2007261) (lf 2007261)) (node (lf 2072701) (lf 93465468461098) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854093) (lf 107212853116956) (lf 9003074050948594499626) (lf 26939175854093)) (node (lf 31339638579237) (lf 85769960259608) (lf 31339638579237) (lf 31339638579237)) (node (lf 942187) (lf 1080963974181027894) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 12818645060) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 113260637044788) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856947) (lf 92369446141980) (lf 16845856947) (lf 16845856947)) (node (lf 16040943787) (lf 1004403881100640264) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 909801896485978120) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 119857706958938) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 105564391079988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332435) (lf 1062954525352886292) (lf 8255332435) (lf 8255332435)) (node (lf 3277149) (lf 747678905225494548) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 6567806583544469602324) (lf 155653)) (node (lf 1826959) (lf 1135026963804553306) (lf 1826959) (lf 1826959)) (node (lf 15772278987) (lf 131952670539828) (lf 15772278987) (lf 15772278987)) (node (lf 16443662547) (lf 105014769303588) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520455) (lf 107213659176976) (lf 101159633616932) (lf 11342520455)) (node (lf 3288686629) (lf 9297942718657935556624) (lf 3288686629) (lf 3288686629)) (node (lf 65426781003847) (lf 8855364992568851546158) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889492573) (lf 122607492284464) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 26939175837705) (lf 927831143905607708) (lf 97863514603568) (lf 26939175837705)) (node (lf 64324987412501) (lf 105564391079960) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 981886981401952314) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 129757338239044) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345598984) (lf 13087014964) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 92369446502428) (lf 138001260044443) (lf 138001260044443)) (node (lf 1941613) (lf 909832137216704520) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 9002812823478508863496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3211631) (lf 801722102901522452) (lf 1204363)) (node (lf 1335331) (lf 138551552344184) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 105564391538752) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 111057050353700) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9597722763) (lf 927848735286345744) (lf 1098999263142838308) (lf 9597722763)) (node (lf 26941189316623) (lf 8855256889685120040976) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191345281055680184474) (lf 864791188308672564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980484317) (lf 122610311200816) (lf 16980484317) (lf 16980484317))) (node (node (lf 1204243) (lf 100066833752118) (lf 120952453627952) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 95665565057048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 1080969471739166784) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 122609103339594) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 981870486713958428) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 860280996711710732) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 747674507178983436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 801731996492808228) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 6420169578360718196752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998018190) (lf 138549740404832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 122606686961702) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 95668450738200) (lf 1062940778772955174) (lf 86321394720907)) (node (lf 4362477615) (lf 9298023783451228373008) (lf 4362477615) (lf 4362477615)) (node (lf 16980353243) (lf 1135020364117164084) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 1004423675128807474) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 138549740724348) (lf 134148204068912) (lf 14161436819)) (node (lf 31339772813337) (lf 1080966172666970136) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449927719) (lf 138546787385430) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 134153237332072) (lf 3440927) (lf 3440927))) (node (node (lf 10537361557) (lf 927847087293972544) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 8043708243428550230044) (lf 581699) (lf 581699)) (node (lf 62129856946257) (lf 1004418175020449804) (lf 62129856946257) (lf 62129856946257)) (node (lf 3293511) (lf 76972793659404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 101158828245028) (lf 10134560903)) (node (lf 11342758024) (lf 927833891879370768) (lf 11342758024) (lf 11342758024)) (node (lf 12470512451469747699730) (lf 8855256906177794457646) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 860288695306485802) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 131952334995480) (lf 828755796904312874) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 9298239956233342550032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12987084341976450695248) (lf 7600923349557583544374) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034753) (lf 108858027065412) (lf 8658034753) (lf 8658034753))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 1062950674377801784) (lf 85771907383428)) (node (lf 1531963) (lf 119853210615832) (lf 1531963) (lf 1531963)) (node (lf 7449976939) (lf 14966128703) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 74771354386440) (lf 3457325) (lf 3457325))) (node (node (lf 188431) (lf 113260637192270) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 837765199477293102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541484) (lf 860285395295158292) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277139) (lf 765693303332306964) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286727) (lf 3162467) (lf 801722100888240148) (lf 286727)) (node (lf 2214830097) (lf 131948912312387) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 1080963977402253366) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 6375735332) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342585993) (lf 89619861766160) (lf 101162049536036) (lf 11342585993)) (node (lf 7315218469) (lf 927820693310439440) (lf 7315218469) (lf 7315218469)) (node (lf 1794139) (lf 1080959575597432878) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553884) (lf 12818350128) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 44533509529617) (lf 89620667432988) (lf 891813885987192880) (lf 44533509529617)) (node (lf 64324987297813) (lf 131952670539800) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 927847082126590016) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 909835982755938374) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 131954482479156) (lf 3959660571) (lf 3959660571)) (node (lf 16980074653) (lf 783712100559470620) (lf 16980074653) (lf 16980074653)) (node (lf 8389501029) (lf 74773770788872) (lf 8389501029) (lf 8389501029)) (node (lf 3424567) (lf 8707529812508821061644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3441009) (lf 909808493555908628) (lf 1597587)) (node (lf 417827) (lf 79168327057424) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1080977171541786702) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 115455096930340) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 981891930814890000) (lf 765703199339659302) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7600896307069098344464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810525) (lf 100063611633716) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 129749620351024) (lf 1056863) (lf 1056863))) (node (node (lf 5570224147) (lf 107215269986368) (lf 108857020432432) (lf 5570224147)) (node (lf 101717107859607) (lf 105557411659800) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 981897974907617358) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 129757338239056) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 7084369465202851627036) (lf 1564847) (lf 1564847)) (node (lf 16175194347) (lf 860285394758287372) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 6789167508031340363788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81373256810629) (lf 3187075) (lf 1098969576328445988) (lf 81373256810629)) (node (lf 100616656707719) (lf 7084252365015470014480) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 819750793317351470) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440295481) (lf 122606687125542) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731940485) (lf 100066497314840) (lf 891806189405732906) (lf 9731940485)) (node (lf 62126769446959) (lf 9298086833846011674640) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810589) (lf 119853210615860) (lf 1810589) (lf 1810589)) (node (lf 2023647) (lf 1062972119552196658) (lf 2023647) (lf 2023647))) (node (node (lf 29138736029715) (lf 819750800632234030) (lf 1098976173398458418) (lf 29138736029715)) (node (lf 66524279136281) (lf 105559559241752) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 1135026961187078234) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 630578717038575624) (lf 3195173) (lf 3195173))) (node (node (lf 10805813389) (lf 981890282822516800) (lf 10805813389) (lf 10805813389)) (node (lf 1663171) (lf 9298086840443081441308) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 1062954524816015372) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260747) (lf 828739301813977100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 89619861889040) (lf 5369102372) (lf 13355835527)) (node (lf 3959808043) (lf 1080956279210246160) (lf 3959808043) (lf 3959808043)) (node (lf 16309182611) (lf 7600896323561772761134) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 122606955561002) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 138549404860440) (lf 1062942977796112426) (lf 13892706443)) (node (lf 133602945163411) (lf 85765396856856) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450596896) (lf 8855301946572114755638) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050865) (lf 122609103093828) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 134148203872324) (lf 5838675991)) (node (lf 67623924883483) (lf 131948912312344) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255266891) (lf 1004393985495842824) (lf 8255266891) (lf 8255266891)) (node (lf 3440943) (lf 747672308155727880) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 113262784872526) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 981880387553411118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17181843692) (lf 122605479165972) (lf 17181843692) (lf 17181843692)) (node (lf 3424599) (lf 81368424153108) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 909808493555744788) (lf 1138821)) (node (lf 4362346521) (lf 138549404860512) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 102265856458810) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 105015708942372) (lf 2007157) (lf 2007157))) (node (node (lf 1812045835) (lf 878301992559493136) (lf 129749620391972) (lf 1812045835)) (node (lf 7315267597) (lf 79172890689552) (lf 7315267597) (lf 7315267597)) (node (lf 67626206978123) (lf 981880384332185646) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599021) (lf 122608834625584) (lf 16980599021) (lf 16980599021))) (node (node (lf 79724190736521) (lf 107212853674012) (lf 990893079265738800) (lf 79724190736521)) (node (lf 11363716797751741415444) (lf 819750793317302296) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1925315) (lf 927847084408291392) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 1004423676470984774) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 13087211572) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525532) (lf 7600842270470639566876) (lf 138551351525532) (lf 138551351525532)) (node (lf 16980484331) (lf 1098983321566609416) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 801717702841630732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 3557072901) (lf 927820693310210064) (lf 3557072901) (lf 3557072901)) (node (lf 100949364644900102929465358) (lf 131952670539862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147507) (lf 6980100132) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 91264028901414) (lf 13624500363)) (node (lf 131403384971431) (lf 837748703581650960) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 927847081589604404) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 134148203995184) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 13087604822) (lf 1098989367538040880) (lf 10134659219)) (node (lf 135801968320663) (lf 131948911951896) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443613413) (lf 113257751511118) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 122609640210514) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 102265520832570) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705568800) (lf 8855274910680699322396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943823) (lf 105012756250636) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 9002776796880513089548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 909820588183601188) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 8855139796094808195088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271052884099088) (lf 981880382318608430) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13872528070710259515496) (lf 1004418176765280294) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 107215269134360) (lf 1098971775351783466) (lf 1171471)) (node (lf 7583703057) (lf 981863890047156240) (lf 7583703057) (lf 7583703057)) (node (lf 794719) (lf 131948912312372) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 1004411580903374904) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29138736029701) (lf 878307492130979886) (lf 1062947375842918450) (lf 29138736029701)) (node (lf 66524816023577) (lf 113255469662232) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503777959) (lf 131949449314400) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 6567707497755597504520) (lf 3326245) (lf 3326245))) (node (node (lf 14832345229) (lf 1080969474624847936) (lf 14832345229) (lf 14832345229)) (node (lf 1459221259480481796) (lf 981870488727535644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454063665) (lf 105013292859412) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490127) (lf 8707691942095406694412) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 10939531331) (lf 129749620228132) (lf 1122313)) (node (lf 58827026554891) (lf 6715398548333900709904) (lf 58827026554891) (lf 58827026554891)) (node (lf 1728661) (lf 7600923345159537033262) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 990885382885965866) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 783715955829489692) (lf 9002956957358282653738) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 981870486713761816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942183) (lf 981884782378696758) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 122609640030276) (lf 3162371) (lf 3162371))) (node (node (lf 100065692762246) (lf 107214866432052) (lf 1062970465587003472) (lf 100065692762246)) (node (lf 11585104751532957843482) (lf 1135039055815114776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906726091) (lf 122604673695752) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 801715503818473480) (lf 3178801) (lf 3178801))) (node (node (lf 1826977) (lf 131952334995542) (lf 1826977) (lf 1826977)) (node (lf 50033081278475) (lf 1135002774884286510) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 1004418175557320724) (lf 7852679219) (lf 7852679219)) (node (lf 3440987) (lf 81370840072212) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1098959680723877908) (lf 1138823)) (node (lf 6510092321) (lf 131949449314371) (lf 6510092321) (lf 6510092321)) (node (lf 15839346828) (lf 105564391260224) (lf 15839346828) (lf 15839346828)) (node (lf 68727597867061) (lf 14965833764) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033287691) (lf 864780748316999696) (lf 6979977252) (lf 5033287691)) (node (lf 1351139264657915916) (lf 7600878292670588829712) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 104576584825608357357961242) (lf 1135002771931267118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050861) (lf 14965932080) (lf 17249050861) (lf 17249050861))) (node (node (lf 79724123619464) (lf 95668787241006) (lf 108856349327408) (lf 79724123619464)) (node (lf 65424633258023) (lf 95663283355672) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 8855419045659984740416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 1099000917913403462) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 927841589735833654) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 8855220867485170778140) (lf 1564735) (lf 1564735)) (node (lf 16980484325) (lf 105012755988492) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 990868890009763852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 1062930883168501780) (lf 2483134469)) (node (lf 56628540203047) (lf 1080943082922508304) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 119858042699866) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 134153237332004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957189) (lf 1135014318145765392) (lf 1062940778772693030) (lf 1140957189)) (node (lf 1071961176664260774) (lf 8043645186436697161744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567320846489067548) (lf 113255469662260) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105583) (lf 122607492431922) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 131952670957680) (lf 134148203872304) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 981884780365135896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986815079) (lf 119853210615894) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 1062972122370768988) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875818004) (lf 102265521111098) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559289) (lf 864776896805077020) (lf 17248559289) (lf 17248559289)) (node (lf 16040714415) (lf 1004411577950584844) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 891789696731316236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 93465468026916) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 92368640835600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 1135002771930906670) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710125199416) (lf 1099000915765919782) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301723147) (lf 13086933016) (lf 8117369126630537445418) (lf 5301723147)) (node (lf 32439284441139) (lf 1080943082923098128) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827035) (lf 1135039055815114804) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 122607895380024) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182836931262867980292) (lf 981891932828155950) (lf 101162049732664) (lf 10182836931262867980292)) (node (lf 12886417590) (lf 113257751363608) (lf 12886417590) (lf 12886417590)) (node (lf 1621361843598311524) (lf 105012756471820) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326247) (lf 765686706262540296) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 1135012670153392192) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 1080949680529866780) (lf 56630687948871) (lf 56630687948871)) (node (lf 111225898279995991998988336) (lf 765693306889125908) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244369) (lf 1062926485121794060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496369373188) (lf 878287698908119056) (lf 97861903990820) (lf 1188963496369373188)) (node (lf 1053944579064422562) (lf 8043564121643404345360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810581) (lf 8855301942174068244526) (lf 1810581) (lf 1810581)) (node (lf 68727732084845) (lf 122606955855914) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44531361898509) (lf 878301993364799516) (lf 828760191729549360) (lf 44531361898509)) (node (lf 31339638579221) (lf 1134992876326060056) (lf 31339638579221) (lf 31339638579221)) (node (lf 876579) (lf 9298239977124063477814) (lf 876579) (lf 876579)) (node (lf 3227907) (lf 6980100164) (lf 3227907) (lf 3227907))) (node (node (lf 84626873552489231146975240) (lf 113262784528436) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550758555) (lf 864783497901375516) (lf 12550758555) (lf 12550758555)) (node (lf 16846250187) (lf 74773166587912) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 74772159791112) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 113260972589108) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332403) (lf 1062930883168428052) (lf 8255332403) (lf 8255332403)) (node (lf 3318163) (lf 6567788569145960087572) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 6789167512429386874900) (lf 286725)) (node (lf 8191210140627507527822) (lf 1135026965952036954) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 11275272244) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 122606955348004) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454789) (lf 783715955024183312) (lf 891813885987192868) (lf 92918464454789)) (node (lf 3288686605) (lf 819734300642934800) (lf 3288686605) (lf 3288686605)) (node (lf 47834326425623) (lf 927837188803641390) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 105015708942384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44531361882121) (lf 927848736091652124) (lf 1062947375842476080) (lf 44531361882121)) (node (lf 31339638464533) (lf 113260972589080) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876163) (lf 1080966172667281466) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 134153237332036) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345582600) (lf 131948911951907) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 1080956280015552540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584194667) (lf 909801897895477256) (lf 7584194667) (lf 7584194667)) (node (lf 3424565) (lf 666609713080860684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3285391) (lf 801722104512135188) (lf 1335435)) (node (lf 303139) (lf 702640708586242064) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 1135012670488936512) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724918087124272316468) (lf 122609103093796) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403029131) (lf 89619862044688) (lf 129749620686884) (lf 10403029131)) (node (lf 25841409253391) (lf 819734305072136208) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675162) (lf 981884780365135924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 12818645040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1812111379) (lf 102265857007674) (lf 6979878960) (lf 1812111379)) (node (lf 101717107957927) (lf 1135002771930857496) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 9298239982621621616704) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1099000918181838922) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 85768349843484) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 105012756086796) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 7305658327697637818380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 828753594659684388) (lf 9463472261)) (node (lf 100617059377319) (lf 702640710196887568) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 131952670605424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 135805928259766) (lf 1004400584578973734) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731940491) (lf 107214061027352) (lf 801734195516145706) (lf 9731940491)) (node (lf 3288719377) (lf 927820693847523344) (lf 3288719377) (lf 3288719377)) (node (lf 14832853149) (lf 6443155508) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 97863514972210) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 138551552704636) (lf 1099008059235991600) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 102262634922008) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986798663) (lf 131949449314390) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 134155384815720) (lf 3490079) (lf 3490079))) (node (node (lf 10537361549) (lf 927848738507571264) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 927827291588378652) (lf 614467) (lf 614467)) (node (lf 62129856913489) (lf 1004423672578670604) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342663) (lf 1062926485121531916) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 4563796004) (lf 11208302727)) (node (lf 101166412513416) (lf 92368641114128) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470512453668770955282) (lf 819750797746552878) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 1004403883382341674) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 131954482479128) (lf 8707691958588081111082) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 1134986279257047056) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12986944728738600452128) (lf 864791189785149494) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969249) (lf 122608834625604) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 95668451344430) (lf 9003074058645175894072) (lf 1237015)) (node (lf 32439015923739) (lf 1080983764853276696) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315742795) (lf 1004379691844468744) (lf 7315742795) (lf 7315742795)) (node (lf 3522861) (lf 74772159692808) (lf 3522861) (lf 3522861))) (node (node (lf 516111) (lf 113262784675918) (lf 516111) (lf 516111)) (node (lf 12027736550504384708614) (lf 864786797241565230) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175186156) (lf 1004400583371014164) (lf 16175186156) (lf 16175186156)) (node (lf 3293523) (lf 81367081975828) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 828743699055116308) (lf 155659)) (node (lf 4362346525) (lf 131954482479200) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 100066833399862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 14965669924) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 79169333919760) (lf 1062950674377408548) (lf 756683911430455428)) (node (lf 7315218445) (lf 981863889644191760) (lf 7315218445) (lf 7315218445)) (node (lf 51133398278219) (lf 95665565384750) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824900700) (lf 6375899184) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 82208726765350394861289480) (lf 107212853477404) (lf 909828284765110320) (lf 82208726765350394861289480)) (node (lf 11363446580124630417428) (lf 11275272216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1892547) (lf 8043708263219759530048) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1004413780866187334) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 8053489699) (lf 6107144219) (lf 6107144219)) (node (lf 16980123805) (lf 6715398554930970476572) (lf 16980123805) (lf 16980123805)) (node (lf 13429788193594314408036) (lf 122604674154504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473719) (lf 747674506507878412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 990873288056537108) (lf 7158066364012550996100)) (node (lf 1368227) (lf 819734300642705424) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 113260972933198) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 122609640030244) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 89619862126608) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8043618164838932889616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057755) (lf 1135007169977434164) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 129755190755376) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 113260973285454) (lf 1062958370958917680) (lf 3422773267)) (node (lf 135802102669479) (lf 113254932578328) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 8855419053356566134862) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 134155384815696) (lf 3473689) (lf 3473689))) (node (node (lf 15944730714125) (lf 864793393975787578) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8855256896282189807644) (lf 1581121) (lf 1581121)) (node (lf 16175194343) (lf 1004400582834143244) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 765688907835981836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3219847) (lf 93461709930532) (lf 1105927)) (node (lf 127005875314855) (lf 7600761199080276983824) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 837765192095268910) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122665) (lf 1004411579695415334) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537279629) (lf 107214597963800) (lf 93463857463338) (lf 10537279629)) (node (lf 62125695688721) (lf 79171280355344) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980353181) (lf 1080983764853276724) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 1098983324385181746) (lf 1958111) (lf 1958111))) (node (node (lf 29139004465171) (lf 878301994572759086) (lf 9002902918560800620594) (lf 29139004465171)) (node (lf 35737953542169) (lf 1080969471201902616) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911015) (lf 1080983765390327898) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 630578717843881992) (lf 3227941) (lf 3227941))) (node (node (lf 14832378013) (lf 981891934036115520) (lf 14832378013) (lf 14832378013)) (node (lf 1728707) (lf 1080949679992782876) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 1062972117002059788) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359055) (lf 7305739392490930634764) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 11275624515) (lf 115454224236580) (lf 11208417415)) (node (lf 3154468875) (lf 92368641392656) (lf 3154468875) (lf 3154468875)) (node (lf 1089990970752647314) (lf 837765194645454894) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 891817740988891178) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 138551552344088) (lf 8707755008982864412714) (lf 11745222791)) (node (lf 133603213598867) (lf 819740897712504856) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 864791192066850870) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 14965932100) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838921751) (lf 100066497314868) (lf 129749620686916) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 8053850136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181262891) (lf 860280996443275272) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 8707610875103090622472) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 95668786692142) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 1004411578487455764) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 891794094777729044) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 81369229557780) (lf 1204357)) (node (lf 6509830169) (lf 138551552344160) (lf 6509830169) (lf 6509830169)) (node (lf 15906611341) (lf 1080966176425508922) (lf 15906611341) (lf 15906611341)) (node (lf 66528306159669) (lf 122607894986788) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 134148203773988) (lf 2885787659)) (node (lf 7315169293) (lf 1134986279256490000) (lf 7315169293) (lf 7315169293)) (node (lf 67626072694859) (lf 9298140893534214635566) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599005) (lf 111057050353712) (lf 16980599005) (lf 16980599005))) (node (node (lf 88520417976457) (lf 1134992876326117404) (lf 101162049536048) (lf 88520417976457)) (node (lf 1499191) (lf 837765192095219736) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 105559559422016) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 122608834904134) (lf 3408145) (lf 3408145))) (node (node (lf 85232590957988797898440714) (lf 138549404860468) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138551351525532) (lf 783712102841171996) (lf 138551351525532) (lf 138551351525532)) (node (lf 139104396091621) (lf 1099000913752653832) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 828739301008506892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 81370840432660) (lf 2483101701)) (node (lf 6778429477) (lf 79170608758800) (lf 6778429477) (lf 6778429477)) (node (lf 100949364644900102929432590) (lf 11275272278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147495) (lf 14966128676) (lf 8121147495) (lf 8121147495))) (node (node (lf 7453250302387237781643) (lf 89619862323216) (lf 891803990382477350) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 9297996761853464100880) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846489067610) (lf 105559559241780) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 115457138689183988937637950) (lf 134155384815664) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 119859855032410) (lf 120952453726256) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8053489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16376496357) (lf 1135020364117311566) (lf 16376496357) (lf 16376496357)) (node (lf 3391773) (lf 1062964968028889170) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 981886984287633466) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705503264) (lf 837755300651417628) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943791) (lf 76972189843468) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 801717702841729036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 93463857414180) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 702640714760290320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12396716473473078771728) (lf 95663954493486) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13872528070710259515448) (lf 1004423674323501094) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 113260637044760) (lf 7453286339975785627690) (lf 1140973579)) (node (lf 62126769446929) (lf 8855419019271705673744) (lf 62126769446929) (lf 62126769446929)) (node (lf 778331) (lf 8053850164) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 1004413779926663224) (lf 2105473) (lf 2105473))) (node (node (lf 29139004465157) (lf 927837191689322542) (lf 1098976173398753330) (lf 29139004465157)) (node (lf 106115288719529) (lf 981897974504865816) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108016365720617126) (lf 1135039055815114848) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 666607516205088776) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 1080971125838446656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 1080949679992864796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991999184976) (lf 122605478903828) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539279) (lf 9002839847275296391180) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 89619861536784) (lf 134148203610148) (lf 13745036271623)) (node (lf 102816082649227) (lf 6862972500923845558288) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482323) (lf 864786791738638382) (lf 16443482323) (lf 16443482323)) (node (lf 16846250203) (lf 1004423674591936554) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 878297595318222876) (lf 9003001993354556440618) (lf 1187857)) (node (lf 1089973376418857106) (lf 85768349646872) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843843) (lf 1080963973644025910) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 120952655151172) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 105564055535668) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824107) (lf 138546787581976) (lf 12550824107) (lf 12550824107)) (node (lf 15906726059) (lf 1004400582565707784) (lf 15906726059) (lf 15906726059)) (node (lf 3309873) (lf 828737101985349640) (lf 3309873) (lf 3309873))) (node (node (lf 1269911) (lf 131954482479190) (lf 1269911) (lf 1269911)) (node (lf 58829979607051) (lf 100066832859188) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986896979) (lf 81370840555540) (lf 7986896979) (lf 7986896979)) (node (lf 3490139) (lf 1062930883167944724) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 6789203541226405904404) (lf 1204359)) (node (lf 10805813393) (lf 131954482544752) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682572) (lf 981890283158061120) (lf 129757137682572) (lf 129757137682572)) (node (lf 66528306044981) (lf 108864469516324) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2885902347) (lf 864770297789153296) (lf 129749620490276) (lf 2885902347)) (node (lf 1351139265060569100) (lf 819734302790434832) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 104576584825608357357895706) (lf 1080959576134516782) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050845) (lf 115454224359472) (lf 17249050845) (lf 17249050845))) (node (node (lf 87970662170764) (lf 107214062026798) (lf 111055641018416) (lf 87970662170764)) (node (lf 93694038668630720082395158) (lf 981880382318559256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876069) (lf 981890279936835648) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 945866978798223434) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 783712105122873372) (lf 532543) (lf 532543)) (node (lf 1135039063399416036) (lf 76972189581324) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 76972793561100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 1098959680724336660) (lf 4630618117)) (node (lf 56628540137479) (lf 79172890460176) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 1135026964140097626) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 134148203995172) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946296333) (lf 107212852920344) (lf 1098969576328527910) (lf 1946296333)) (node (lf 1071961176664260750) (lf 864770299735310352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810651) (lf 113256140750900) (lf 1810651) (lf 1810651)) (node (lf 2105567) (lf 1004411580500721714) (lf 2105567) (lf 2105567))) (node (node (lf 14161207443) (lf 131954482937968) (lf 1062970465587003440) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 100062001020952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 1080983764853276758) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1099000919389798492) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 107214866939962) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 8855301932278463594524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8855513644349823500462) (lf 1004413776973873164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 909804095509233676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 1062942977795899428) (lf 4764917767)) (node (lf 101716168335497) (lf 819747500822282256) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618214931) (lf 7600878309163263246382) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 105014769352746) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 119859854393368) (lf 8707664936990316838954) (lf 5301723143)) (node (lf 63225610018867) (lf 79172891050000) (lf 63225610018867) (lf 63225610018867)) (node (lf 1827023) (lf 138546787582004) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1062972119954849848) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182836931263069331460) (lf 95668451147822) (lf 1062950674377605176) (lf 10182836931263069331460)) (node (lf 12416630952) (lf 6443155480) (lf 12416630952) (lf 12416630952)) (node (lf 1621361844068098150) (lf 14965792804) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375405) (lf 74770012209160) (lf 3375405) (lf 3375405))) (node (node (lf 778273) (lf 1135014321366990912) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 9298239962830412316700) (lf 47834057990151) (lf 47834057990151)) (node (lf 111225898279995991730552880) (lf 81368088707092) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260753) (lf 1062926485121990668) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1188963496839159812) (lf 92368640696336) (lf 990889780730806308) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 783705506442493968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2007189) (lf 864786794020339758) (lf 2007189) (lf 2007189)) (node (lf 68727732019293) (lf 1098983323848310826) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 26939175854089) (lf 837759151358033948) (lf 97861098684464) (lf 26939175854089)) (node (lf 64325255864371) (lf 95668786282520) (lf 64325255864371) (lf 64325255864371)) (node (lf 106994141370981130044981282) (lf 864793391090106426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 14966128708) (lf 3285391) (lf 3285391))) (node (node (lf 10330320810210796666888) (lf 119857706909748) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856939) (lf 927833892684677148) (lf 16845856939) (lf 16845856939)) (node (lf 16846250155) (lf 122604673859592) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 74773770403848) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 119854821228579) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 11274993716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 1098983322371915796) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 8707610881700160389140) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p35657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139a92dc21d24b546ae26e91aaa47f08bc91f52478462491a90ac21b242947be37591eea51b088c90d520f8c22483a8e2c3c32389470e11991c2a3db0e848f651e1878a47828f9c4dd23e546c61d691b0a33313248cc42bd875a0af2161c3ad0585111e26f844684f708c413d427f846209fa13ec23104f9128e26e84a2881f0f34207518f8466463a220c4df088110fe26f843e888b137c222433987560ce219ec3ab06790cfe1d5833e870f0ea41c3425b845e096a12bc22f04ad0976117825c850308c41405189815a4622178c23305e10bd611982f488df0f3c2374255845e095219bc3ab066d0cee1d5833a85f308cc17c42f384660bca17bc23305ed0a0e118828287db0f2c1f651938b62464a255c4dd0955129e26e84a6894b137425244a989ba12a292fc3cb24bd48d61189234a3d308cc8f4528b809249040b252898b6617aa943c0cf24351c8609482e30e420572942c121250701ac12c528189aa13a440088550e6e0e840c691bf037e035405c8118a4ff060493ec8030e5b211c396527b841a02fc8c681e303750afe12a825b0a9e0afa93cc2bb01de039c04747438e8607aa93bc04307b149d60ae922107b149ce09583d6a4e31434318526f8f221fbe40487ee8f1b211c3c6526d80d6081a935c62724d30f64933c7b91075499609483d6a4c71c9441d52618daa0ae4103525f80e615541f6525d81de03ac017525b89aa1bac2745259875a039c8d852578422202c0de873f8f5e1cfa925c21d249513b626a84eca4ab16bc2d6851ca4a7200c422c847108949469288b0506962c0a928c355069a302a927c0670092023a926c6bb0d861a9a1ebc3c30086056c91083d6a48b491458751eb8dda47ac91e851ca497135437584e9249347c41db5247879a160428e5245984a0d246075243a47a48fa920c01f011d48fe033825aa47b154c2a786d485c708b417151eb8dda47aa91dc81f0e1f1ff438751a9a26244d4213913c8ed346a43b4523981b20aba91bc5490bf20c7427f82430e0a205291ac581016a0a02919c6d90c3a1a2a160c3ad058148c6292855ca45f0af4916c5bb0b6e1472915cadf017e2f62914c52507ad2ca659d8b29245232941aa8caca4530d241a68cba96532cec59b8b2906962cb2913c3a90c06181c1c343d5807e0f523dcc7fd0f711c963fe8724a44b14d43508630a4470f0c0dc91c523ca48863dd87278f421c9a8cac5552329487e2d383a5059e0364156521d90a62154415521b81ce047a90cc5a70b16177290bc6df0769485626a86e7089e13aa909c3c307ab14ac1ea472182461c823bdc3cb09be0fb2091c84d0ef5047609181f102394846074811aa2e74844298852d22e5484684a8529212d483e0a2846e86470e8c19147098e121eca8f7c39f23dd483601c83d4a4170f2c03680f307d94826017919b05da0cea903c7a3240b21843b452039002480642a8736a3ff46a43e751fd8446039c09051fb8af216fa12cc22f04b146561179194877f0e9c1df51f983c604428fbc3cb0446048403680e907d947d60c7849e8887137c0798442a3e719cc23484a6a3e31eac403c809100d47be10e83b8a3db19b40ca8372a3d716b436a51e98c22051417a51e781ce088c08c51e5860a04a40ae51e38a4e08e28f0c54b00c20f9a8efc07b23bb1d34384c84f0e11476e2d985e8a3b316741cd51d78fd2218439451d58dee1ec21e8c3c307a1474e343862887b30f0c1ec51d18b9e156a8e7c06500c6004c8e491cd86fa081a8e5c7b5104720fc41151c9839a045c06951c7838e081a37fc6ff107218a23e4c7c9109a1ec28e2c52f00860f628e1c60f0cf20bda8e0c12b02b946fe10881eb09d21d0443087fea37b05748ddc7510e47209c39151b982da18e40c2865b236f1cc44048848a36b16c42f451b383e207bc16086cb067946c62d982c0a35f0e8c0b5863b064a196c3c48861108146ae33784a69ea346ac14982911ea146ae7a682951ed117b605480d28bcf469c0b240078bce1af42f64005800e00148d551a7826e04d41034757a34e1d5a221c5bd088546b61d682bea30708cc8c151ab8bea0b8a3aec4df08851c16382875c8f8b1ff43e251a990c220a23dec84d0f911bde37b87bc8003001c00085410481469e4268816a34b1efc3e547e58dfe1f92004c0090002468e29f83e49033157437dc6fb10311df637f877c8f7f1bec3df4759909e1d6215dc3ad057546864268756a33f15042ae519d900a1c6e418871aa33705cc0b8802ea33319bc0cf84a6a32f03641658112a32b01cc12d519389ba100c22141e783ce078c33383750d1a46463ca886110a10ede1cf83b6a31f04e417a40878102021c017518d817e043a677ccef06a20d0c6074cef984a0d1c6054b3ba31a33bc1a98347167533be8c68cef068a2d428c6c35106860d3c5a150d39f663eac14b90d29f670a4c14882851f65462e7c99075051e413a8c4c22f056609ea8c3d0ab20ee0a547d15185852e0a4c7e451658baa174c8b251838272181c17a5181864e0d728bfc22f0a1a0bac12e517ba2f6275c45082cf12a945ee8bd8965059622d28aad17f220e17548aa517f8ba61734882517d869e0d44475517b859a0b5c444517980d601bc10343d387860f4a7a5d1791e9600cc01b8f869e9745e47a9803d1e9545e601a803b00823d328bbc21d0769) (ReplayFast.packedGroup 6 0x4c9e66d92b38b36001a665ccd7152a4bdc9938cdb0dda4acc54a92f7264e336c376859b236a330c06d8ccb058e476c62d4ccba5ee13545d580bf041a044438a871b0f524af465d838b19662cdc1d0818d0e0605b4665532785aa113c992d12120da4c8e2999321808a0f4411c931f8eaa1eea98ed19d09d94c6e16a80d904da044490f9319a40a1c52969d2f70dce1af437792d2883f132c20f5317876a4a8c0c2530fa3360cf295ac4b525694bde66f8bab19ae0e6c1cc930f19b61bc460392f7152a1bc411189951322023400385eb024247f408e85990b2616bc07180e5019a147413f9305005d4c5633c84aaa5ef12d436e931508964bda98ac0bf042213ac400880524021c6c8fc9313858e4a2462d530f896a301c95a8a9504464c3c2248cc32623023497a530f896a4ad454a858b0dba084460384eb1002201441c882f0d1a1ac42ee82c918b64c3604691fca56b084422782d5017e485495a880503c61c6c088530b889e0b5c95652ab8b4a4aaa984cf9b1f5e0a147e05307876e4b0408853058cea06841778386a603169c1669300a60747a41c35301a59e20d42ee52ff8e721cb40c052fd88064bee0d484a890bb1a3439fc73f10b94be6046811ca5ef488c66152f581d20482979c2971f5d4bc60ca866d06e94bbe0ca849ea5db0fa428e52eb80ce0962974ccd10cf24b62856c28d21594b9e94984eaa3f347e40df52e582da061296dc19f09514b4e5d58cbb259e1eac403821109da2eac2278449152a330c96d80e90eba100c96952e38b0a108a970c1f902354b7e3d0885aa5bb2eac2248cc309964b6c2588cd10cde100c25481a907214b6e9258cbaa5b3100c25452d798b609f496ac26d219d4ad610892b4a5a712c466852a799be1b6c1c9858b0cf2177425485a5254d4b26067821f259102de20380b6a5a3100c22152a18cce45dc2d3826d105248143ca92a10559079e333868d03ce214490282ac8d57100c2f0c1a90cf212a22edc5e10d56176a967c20f259b1ba41db52cb8d1a1ac42ee52c981d2047a963c58508414b162d082aca58703540738c5b0b4e09b415652c18e3a1eaa95fc0e723590a7e1db829f0eca1ea295ec6eb076d4aee0888435257302e41f98420a56f167431786a6a56b485490181bea567112c2278cdb19864ac62cd91b4a55f039c94d52ad8dd60edc8f884eaa557036c21a52a9831a06fa953c403198520d63d68834a54b4804395529da53a13b2951c7310f554a860f18374a53f13ac94ec80710654a6e2d991aca53316f48d652978b520aba39dc71b0e754a563f287b6a43b487434652938d1a4a4641c88008e8b1ee43a2528f901e1ffa943c7030ffd4a0611083be80cb018c0328206a4c31c043a2524583d6204a921c1110bba1c7c41a52398b62111291bc01d011d48be297926aa453209c27f52238b6217aa90cd0670a5e41da90bc4b509d1483641785dca41316cc15e51f58f3e202a8f5c26b06e947960a2861105ed478e34585290d19474e1089280a39f08bc8f551c9875a49828dfc3ab241146ce26a91bea35f00748e742bf845e0afa8d1c229246d465e1d6922ea31b08bc92151778db64862435c52923a521a61a691ae90cf08348c6486584424a1a431c039245121861d2923890bf49449224855873e485a429c3c32419213e0219222909b135c8fa41f383e646ca423c3c5234520fe11391e29063011c8e44809808647921dcc39f07710ab61d282ac88030f1c20047fd8432465a275c4d509d50f8e1e283e287cf0f141f3432587460c92121c229048509061148240848b08a412242af874a0aba155c3a505550ff61e383fc86430e8c190431f87460c7a1b8c3a106e10ac61d282b08473089c11c42e7845a0b9a172c22d05c91fde1cf9176876b0e7c1da43b3873e0eca1d8c39f07611ebe02183d288cb0f2423243e5878a0f92230c3c908c1118e1e48462893f135c24f443589b610d23a0c7af0e811eb63d787ac8f3f1ebc3cf47938f5e1e4a3b9c7af0ee51d9e3d787668e3f1ebc38f41eb901207aa39ec8090e791f5640487d48f4320243fb471d90121c72398c8090e6100463d080108ef31e843bc47558f421d52389c7a10e251c463d087108f031e843c047018ffa1c023f0c7fd0fc11f9e3fe87e6905f20c441747d390621f4a3b7c8310edd1d9641887648f0f211c3c347ed908e1fb241cc85510a51fce42a87f28f2f21543cb478590aa1e123b0c8550ec1203e430880e8e07218438147e990c21fa23e7c8610f9d1e5643087948f1321843c44827904e20e23fdc8270ff5065e41f81968fbb20fc3ee45ab909e16aa3edc84f0fb51d2642687488deb213437a47e3909a1f8a35bc8670d6d209643586b6902b218c35b481390d21ada408c8650d6d203e42f86b68b5720942d544ff902213fa406c80f09fd1d2640684fe8e8f205427f4745902613fa0f5c74703d51d063a481ea8e671d140f547038e8207aa0cbc733032d004638180108e031c0400846fd8dfa004237cc6f900211bd637a80108e6f084426a84eb1002215439b818d037a214c333868b0ffe21843ca830506e50dbe1d0836e86e70e841b9437587420dd224ec4d70939122626c848889171364245443389b610ca21bc4db086d0fee1e383fa87ff0f1c1ff43f9878e0fe2233c3c908cd13a626a84e889cb135427244e789aa)) (q (ReplayFast.packedGroup 6 0x4a4e33d8398a41b1cf43ce51ff8f2e1daa42ec18d0cce21740df4fdb8e6e35525e5c72d0e651cde36e87371fb62f7452b844f043647fc5cf80d9059e20a484d84ad095e2f5433c81a90d5612a45e583f3262547fe22786dd05aa162c84d84ad095e2f5433c81a925a247fa84dc58b05aa113c36e921525262014358920c9fb71cdc10892b515c63f6c541909b197647e6402882f22ef0b248bb509b896a08442248acb0b16426c8fc52df8a4a0f628fcc6dd26ca1a3284dc66526ea2b627edcae3096a084436e858b25be2b2c2248cbb1002201490088390e3620bc34691f90cbe199456c81a9097e12a48ba84151fb60a4484d52dfa5a2110c56c83f30cca213496f868ca56b4ad425a82110e6e02f49a08cbb1002480405f81c302a62dca9bdc04b0bd94d0622593411a714de605f81bea68312d436e9341031e353c9bac4bf0d554dc602580d2a68302fc67fc211176f4dfc0df47378dba02f45db8ac31a4a33fc5e0844f096a1cda5dbc6dd26f62f7452b8bb70cce4e0c25684af17aa4d045cf8bb7059e113c95053418436113c5db80bd25a22f2c06d85a526820d049b88bb105ba4dd40f0937909d94dd61b98cb30f394d069688bcb0b4a036c5db821b089e02f41df86b9270a2ec416e937526814e161df86bd0d764dcc5c453838cce162c949537b8dba02f425a937b156a06341088a3f02a606f49bfd201100213a29bdc4b504221b7405e92b51a1606343338737089634e49bd8c9f01b24dfc9c08cfb05ba0dcc3ce880709d14e061ab8c46a6ff342c333818d096a084436e84d5017a0efc35d937d0ffe13a29bec79526fa0dcc16e8cfaa6fb0e843ca870306e6059c16d833aa6f70634221929907e6100c1358d4f06ea21343d0879ca6f3200c3ff878d0f2a4dd418f83710d8a08ec13582bca6ef07e425453758f2a1f3c1b9843503120fcc2545373848e0b040ff833ca3ff2f2c25480db0b4a0fcc8ff537186ae2e22965c2f305e205048f9419183220dca94cc0f3253147e68fc8ae30b164b2a8fcc0bf23f14dbe2ae936d8df61eca99dc07526754dae0248065005d4da6024936780ca023a9b2d29109d14d8e0fc8120a6c31cb43d383b8a6bf16043ae535d8d8a178a96cc66f25b14d6e1f58440a6b30fac0175357a40206fa99bd33723f94ab610e92aca5f709fc13d858125f54d568cd835ea6a748d420c47f38fe620029a8c3b7037e1cf43d5534f81b604429a6c5b326971bb42f55349a63e0f629a3c0db24854d1603a83f0a6871fa49a0c7ff09d94cfe12882e9005d4cf60cc819b005d4cee11d8266a6730684103533784be0b02198c33105e947fe2ee91ff08694cd635985dca66713b493e8186a5870f6c21b48298b4e03643eb87cf0e3e1dcc41492c2a663169c06c87ff100a481438d882f2587487c9618110a62716a421a52e98c161b5296bc5a905594b1e05c92c6a5870a3c2ee4faf8df61d3266fc0d90b4e490a66bc6df076d330e06c82cb022132ee25a86dd09d5264e0c6866706e910ce2bb827c817b10cc4c980bc98b7033c97c4a9585223eba05ec0bd19ad168e36f92a6817b168c54a80bd0896330c2d892b119760b449618c5b19bd4b0e05e85b1256210cc33d8393033a4b0c97480bd0b624ac465d84af24954b0e2668432a5631bc42f552a7876e1a348c9c8390f49168e54a8cd70b46464c1688cbaa3d7091c19e81ff2361464e2d180bd0de24c4a2d1c21b0b4632ec66dc6eb257a33463d58cb3900e13b262dc0bd180f1bb4958499584da0dd24c7d1930806176e07880ed094a11ac01745a3817a10cc3788389196617ac2d985ad25ad02f666d8cd7132a10cc4c7838f1976087416992cd0f4648141c68cb3180e02f410f80cf2586023408d40bd952a336c66b8433132a263c1c78cbb043a0b4c96687a30f2a1eac38e92ad095a0e3465980bd01724c6c0888c5b01aa078c06d8cc3253a16f466891ad0cda47aa05eca9519b6335c37389950866263c1c78cbb043a0b4c96687a9105e4ab42568fc12242108c05e83d30b0a1ecc2ee85db0df6168c918529d8cde32b60cf92d8932b10cc603844f08922a54661821f019e0234908498f931e10cc4c9c0cf25f2301a4c8d29d0bb9263e66f8cdb19ae10cc54a821b131e32ec98582d7095a12bc9668cd10f52067c41792a6931f10cc60389951322264c4c78389044232cc2c582d50cce4a8462d9293095a12bc668819f25ee4bf41df8b3706ae32b499792d119854cbe0b583a105aa086c37384d50b4a036c92185dd017a02ec41988290e3a1f540f5880f022610dc0c886410c7e01dc00887c707cd4cae2769327a4fa061297ec6b90d7a12a4253923508d649748d652f781a2058c0eb52938dce4a4c90a52dd87e610d2219c43319ad4b4e03a8ccb84760992219d2f7264e10cc66592f7180e1124661808d01d204841118cbb05a64b72219d2f7264e301c21982d319764b4c6658223077e4bdc1c582c918b6039c090928d04be031c5d5c2bb058216dc14044339756084466592f7180e26544c8932b19760e4496792ad0ce21eac25684b10faa33440d492fd095246ac66183f3081211ac2d28433010e4cb61ed83f0a6572eac97b92d30422332c603838b044632cc59b83bf06820d5c656816b0dce13b440187ff0e5a48140c292c3265301d409052d3a5ee1bbc65d82d325a5) (q (ReplayFast.packedGroup 6 0x4af41ba93a18f2e1e929cfc0a927314e7664d844f15054dbe9b783d8a737023409053998aee09fa903d20705594e5e13f80ad0152047a9cac21d25794bbe33692eea53b131494e53939a12326c50ec66d143948360c6866d09620dd490681bea5db132c337840325b24adc251841903f211a42ca92ed08814e4606d820d089632ec8ced19d02211ce60b7864103d61e4419140ff808e034a07dc18d0742083407f81bb01f60414399872d02f903fe39c87350e5a1c0c07f817ca71f14d4318538d80aa090a9c0c5bd27014e2e15d938983fe0cfa9c3c57f05014df60de81e102f94cd6332868ca5ff0b3c2ee4f83a5fe070a38fc3031f05064e38f8193266a34929acc2bb04ee466a99acac3099a478c0ce8b51266a348a9a0c2e924b94cd610986db089e426c2578d1f0d5619e42548d1507e613b406d85a5265f10d43e9c7d310094b9e0cc816103ad478e33d83929fb70b748f647d782de1f5a682c13905e1340e2278d02943313a44dfd2910d151f5e26c83a10c820b74191863f8f2620920c9c19315be2b8c1c4863f117222dc26683a7156a28642c58d05095e2b640cf92f70fae2a0c95084491596100c656841b094a1b14064846b26b210fa3ebc4cd033e4bdc45c88b70fae26fc9be8fdb06bd34162c58ab50dba341454185a703cf09b40f34d058dba2ad4333858b0d1a216441788510f2a1f5c4ff85dd03b216941ba8acb04d64a6250ccab50cce18fc45c88b7099a0e9c05e858b05922a0c5378357147e2a9c10b82dd0fae27fc2578ad92596067c26692f71fb6058423581d7094a10548a849ff8dba4b9a3ebc4490e6e2b2a3cdc2c1049209441af463f917222dc26680bd077e0e2435c8ab50b1618fc3cd84af15b232b45658449033e4a8497b92fd15051e6e55a86670dba1a3442d8807147e085c274463f87122ad4333858b077e1b7445c88b7099a0b245418a6f256a2a9c16e863f0f2a214434684af23c62b6231fcab5117222dc26691ed06e62b640c48a188327064c31f87d713fe0e243cd4c95a4ba0b023cdc7d70db63424333858b18860b546848341099a0e9c05e835716de33e416e816b0f36352c96591071a0a067c64a4d059a12326c1368433218d325626692f705aa284c5088d03137e3f6a3cdc2d51a1206548f68a1d0f321e6c64d878d105e340c99a832293ff12bc1c489ff033e13348f9844f05aa162c4df82f725ee0e9c05e8c9506be34145f992a118313416500894126f93256500858b05aa113c10d86db074e19ec1ab8c951fb63414639933109d9341616a844f2542319c16e9100992b145c28489a9137a167c16e910694030f3c1e684a4937f067c266816108d6075c4df84a493ff162c16a844f268234149508c951a0a27fc500844f16d230f41ab8cf5265e1cdc698537da4ba1374103919b065a4e0c36282c09fb7137492e82071fb61b142db9383005e0a0403782ba9fb70b0412481748faf18fc26683bf07121f5c68482d50cce4df49508c9b1fb62dba9c0c0f305813f6e1c48c43256a3f6a9becd09089a340c69a8c9b254a28740ca8d4a9fb7342405e8fdb19f1340e22687371a692876136921f105347fc1ba47d7877e0e2436d821b089e12bc16a88290fae28724dfc41522751f5e16a92a107120efc26687d7187a2fcc4a0894323c520a616a86b9099a26f44df8d05033e32b425492f71a060fcc97e80db0b4a10d44148c728faf0e241df84cd017a4a843eb8fdb19ea319c4d589a923c7067c50c4fdb899a0d1416e90fd05e20bcc8f481610c0e120a3ebc3bf0d721aec1c484cd256a259c4b48c95033e47cc9c184a725ee466c23587d6943b133447488eb168e2da4950819f164a286697b92fc8c7f133484d863f0db60e2468482d50b16199c34688510f2a28641ab8c429433342405e8cf905ba47b488192cb1a9518fe36d80bd0712342416a858b0cce44543468851240a2dbc1a28cf918864ad464d826d243d176e303922483272dcc6aa86dd099a02f49be83bf07120d046858193095e353c0cf8fdb25ee1b142ed863f270233ea31fc21b09da200c3c6816b05ba0c8c3208d468bb7287c50d844b1a72100c2ed875c8327199c1a0821b0dba286450e80bd09d2311c40187ff10020d5c396878d0f2a20e467d868d23c61a2c0b582dd0646162430c8181030a0dcc31f8035029a01dc0c99260a6fb086c36e84d50d761ae47ed8d4f095e199427488030ffe200439688390d164df41c48d0aa6fb1e540ca91ed05fe0b741828cfb030207949c0937ca70b19041914fdb833e086c2668cad0952129c69c83f308b6112c06d8d4702da13b440187ff0fda1f3c24486b308691cde221923525311c7e39b8bd90e6e2b7c39b871f1fb54e0e20481a709514dfe00f8164a54b100c9ba5293a54a06ea915c6db041a162c05f92428faf0bdc19d47678346081a38fc767096612b41068d4b25261aac16a8679035234d4254844d01b616941f984350fae48ac38f8110a6eb1ae435e84a9226f07e43ae47678ece0b5489b922b1f82162c20b913aa683199c3328d04a56b0d5c1df86bb0d7a4dca3b3c7672525218639f81be8ecf113469a87670cca4dd46a5476785aa113469a86db0ece326c06c85a70b161a3442d88510e3a4814433886100ea08ec1328c428ecf4a6422192d1245609ac1f98d4b0b16213414d87670ff1) (ReplayFast.packedGroup 6 0x160c7244da58a7e36462e6855a9b1314fc6c04d8580f648ec2ad4d6f801239246b794271b0a36941428da69b0b3924a13800905220a2c72f4d818baa156a6b7cea70012388c2938e4907560eb47198d6f00ce3b8412e850b2896360473282fb269136060048e230a4e39247578d95269135be7538e331c92509c0048e230a4e50b41ec87b10f7a37346c08d6f051a364420a8d851b12028c2b7842707f937363dd87551c92509c75380091c46149ca169449107e39bc6ca828d1b993a9e0048e79808a38cea3180089c4739247538009050a388a714c2c52579388ea138e78801351a470c8e491c16002471985cf0a420eac1d6806704ba14e42ad8e1f903e1ee41e840099e8a3924a168e331c3e38e429f946d1c3210542928e231c52109c70580090baa1bdc40b855aa8db3d146ce803f1c3151ae16382d118f9516e29f855a9e8b3d1470c51a5a34a0ff27a2ce4928b638cc1ec87b30df63d12a34ce49285a0fc2a31ce8d28c63922a33c12b02b551960e89370a8c70a14a138e68a8c30c2411c545f80720f64384807a9ccb0a14a138e64a8bb00e43dd87b30e221bec03e834d2461504ea09881ea84f0ea41d583ad04fa509c13d545ba8b6149c2928e18a8b73bec2998e32a8b31e34399545582da4ef4a21d1b703013d16a168e1f0a7e382c2ad85d51c513c6e02b807c9d07194405e4e158a2618c26cac3a9074e51446ca945528063c1a6cad45107560e9c6ca8e111d060d7470a4e8387520e9c17f94031c7936561d483a71d06516417d94031b293b8612f93fa9b2b0114a168f1b1e8a3b8429f943304be365402b944307b15166a288ecf28af0ea41d394029d0751441818e83050a507473154559c320c0c75d545380ae05ec03e545187520eac1d682f305e2143400f825ca89f0ea41d58f0728323aeaa26c0a90505160e36483a90da20eac1d6944b0a16160c12e801d04f5512e1d483ad05260a3413e8e5ea89300dc29f805707560e9c3dd87b30e221d5437d807b107e156c17d82d506ba3a1a921c2d5248537361d483a7107e0a2c1808dcd283637eaa23c3a9075a51162c080b50505510e1d583a70f761ecc38887550df601f441f855d06a60d747705441806e0c0c41f543f9f5e156aa1ec5690e9150ee180883ea87315bc1fe4cb399661e42a1bc12b0be611923e1c7e50f8550d62988303047150ce1d583a706b150c626d80e103d550be517834b146546ee094830123751c063808752a85b0eac1d6942b8aaa01cc12e542980820c1c0bd91baa84f142ca12c01d04b9508e29f83e2a8431e4439881808c471d44413862285f30ea41d581450c220be2a0fcac3058e31faa08c3a9075a5042a0ec3a9075a10caa0dc1d10721506630382f2a82f17d43145415808a4d269a4883ea8271ee41ec5411815209ea8ddc15b237620faa07c53f00ae0f9aa03c041280d503629f9230a8172ccc59884af167139261d583a706ba2ca47245409904e1d421cac67b035a0e52a03c15b0e461d4411c54058bea189aa01c6a1072550064138626a7ff19040b793df27fb49bc24553fb87560eb49fcc06704a94bfe2d392fea7ef0e84333880ea7eb1e243d153f38dd2086416b9306a5d308c411782bc8c1f183c97453f18cce1a328b0d161061a42229f7c62d0c5e48b29f6c5850bd14c4e0709312937f12bc33286dd042226fc65d532f8436036c99784eca3bb00dc298830900fa477411c53eb80aa00e403e870907a54cb631c816d042e060439487e9265a122a9f4c1a90cf2129a50cc6dd14314f9e07180e5005d4b0696083b8a7cb06343338372a7c7191419f53e18dba12bc275534f8436112c9a753df8c8205bc19253dd87122eaa9edc26d13254f6625a81bea7af05b431c8488a7ab1e343cc53d38f2e205235bc5d7105e1ada9e8d2910d1d2ede108818f09622eda906c2112419050e1a68142a79f0d340b5863b06494f369e68297052a41ca9e6cfc505263e7a9e5d3cb1f720a4c7cb53cb852e0a5483253c99faa0a448474fdfa14e450c1488fdea78f18e49de8849100e1fbc27681db09114f162c5868ea78712bc57e53c18cca27fa9dfc21703094ef631c8656828705ac9dc413f828604fc10353bb82da4ee2851c29521454ee6371932b842e4caa9dbc6f123b54ece10a86df069e0ed29d6c3a9033a081a011c01f0042008c00e821f019e021c072811aa7531ae42f553a59a62112c56c539d96ee12bc5b44331a2fe0cc29c9c4cd25ee4b9c0174d098dce162c681c665095e1a32414d3a51a06113c9d992b3276220a41c6929d15b202f4684838f1585342655a86e705a608741db92bd0f462a0c3ca85bd08863f6c91a8aa7048e0b0a681c38d27664e9456f8d0325664ecc9d8929d1a9634240ca93a527262b7a414d3a525664ecc9d8929d01e64e7416485a710520e349d6482981aa2b649d4826d0cda065441482aca74b4acc9d993b115c64a746a793a51aaa086c64f82c7071a342c95e838f1a494ece96493b2a6bf09fc2da935ea76b033c08e53b3a566316c9d8d3b11aaa2b8c2258d38a7634ec4227844d1a694ec656f844915954ebe2de80f308894eb62278d091a9606549c953ab8516382a05bc19b01da02da9d4c38d15694e160b79384a5e309b497853a78192101c20d53a5871a1cda9d1c1cb234d4e861ba93a1076d4af6136866d032a)))) (q (q (ReplayFast.packedGroup 6 0x18e4315464b96a637e479d84dd0c963d1c1868b33166212c4576464b96a637e402082270c960d0479d8b551aca134c26e84df0c2a1a847aa8f43060214b47648f611e6a0f240958b391e2e121c77f83d90f621eec3938159036a06c45798b6516ae2da41ef86e30cba1bd442480dd03d52bce5a98df91eaa0c047648f611e6a3cec5798f449ec313746de4af39e762bcc5a98df91eaa0c0476486a11e8614b4020822716aa13741e6920f1e6a04ac22e8f611e2e2ce626f925f1cb23bfc1f78b389ec30f2426e84df07be0f7477f83d90f621d2437a85630122103a579c4df15e612c45ac4b5388fe2d4a7a2c48f1e492d4e7a28e371e761b1c35f84dd1e8e1a9c5a98dcb009610540b28f25027604e479a8ec9091e0c0c5984f4583a23b766e58b5396a638da5b5c3d91dfd2d4e1488eaa96734fac6c74b37802a103a595d2630c51192e5b586c70d7e2ce43538f471dba3cec6b28ef1166e192c59986e30d6f161426984dd09be2cc459784b115da0e342cd8b2b166a19b42d284490d6d2ce65b58f471e7613747a2939d167212bc30e8b3096733b7435f81f516720d441df8b529e8b2dc4599861d16dd2dae7a28f5495eb2bd47b08b65096a2daa7b0c4b109662dc27aacf3b09ba2ccc59884af167211fc2398df91dfe3cd4350812b07ae3d0c2968e369e8b3b7471b830708fe37e2783c52f06160f5a77dc0e125ad3bc61848e369dd303842d492069a7f19b49e98fda96bf137426f8d3d1a7e112469443b38dd20eca5aac6cf0d7e17ac26f8b5516be2d842248f2a9dc3464c3454ecb8f761c4477d8f1a9d7704ec2374dc18b82167a6cdcd9b1b9536f61e7920e9b373b2c29283d90f621eec3d987e30eaa1bec75d8d9b1b7a374c6d08dbf861a08e26cec55b1b3a01ea6dec4dd09be489423d850d0a2618143038dc71b8a36bc6e6848f1b7e103c00e8dc10ef63ba46de4ebb9d9614941ec87b30df63aec23f8dd30c9e137c2c28ee11de2359c77d8dbd24be368c6e085410ab617546d54efb8f661bec3dd87110f621bdc29f8e331b86015c2ad807b0b4a0b5410993469dc314941ec87b30df61eec3888ee11ace3bc61f78dbd1b823ba66c48daa9dc3137c78d93eb1d9f36f492f8da29d9701146d04ebb8a4a137ca068dbd24be467c6d14eb38dba1a3a753c6df0cca4a9a73fc5fd0cce0b9273cc22f04c52bd657a93c315ed398e9b6855a9c9307b49704e3d86ca0a0271cc0610481388e7118303060a3d4a711cf55061a3d82708c4fb08cd38161bb92349bf70c1417247e78fce1dfa6f4c377064e0bc26edc66f0945025604a86f49ba3150402a82409b6302646d84dc38a7e015c1f24db18ace0ff23e1c4670f86211a6ccc32704b51d662a0938c8e0b1c143a346f98eb21be21cec32705e90e5694a83d885070e541ce82831bd236646e893229b3314cc02283a9074e3664a0893232806376a6d6c533008a08e26ccc0091b5a36646d8812906020c6411c874b02460b8c2ff84731b8537963c086569ba337446f2830d1d9d376e6ed8dfb06023b2a6edce05051a376a702c301051a398a6f4c3ab074e0d721cac39d05063aec6da8de9282239a41ca828d1e010e56094830128ae3c1c2fa83949bff14c42fa823905c6048c3a54395808214c41ca82389bc3083c9a8439587520e9c3a987510e4a209c0ae83950c51375629994149ba30c0c1808dfe9b9b04cc2ff84669b3b0b3c1204d958a66357602283d899c31b9432b83b90f031eb4425473585ca1e043a3439d8506384470c8d9d07520e9c1ce941b1ba90e766ce81290e6a20ec6708e3d0bea0c141ce4ce187520e9ca0883931c0a1a8471c82891c151cd602183a9074e1c943dc87351c7a0e4c35092131c711cd61d483a7101206b41c8439d8a5e010c1d483a70c5219ec1ce83968e1349a431440598452026c02c80108be30f64384807c85f31c143dd428385060be46ce439d835a49d217cc2f907520eac68282f30c0e0ea41d3839103aa120a141c2db050614cc298944e850737347118735050639246e842839c46373414187351b320be46e1812b1aba011418685f304720e743a987510e4a209c0ad815d0c4e082c2f847358e6a33847248eb3050a504473f4ce1861a4c8239ac3a907560bcc6f085131b2a0a146ed45f18c2a0be416d83a907560e9c1a6835519c2063424184ad037e1cd43ca837327ca17c43144e6f8f7247121cec30d0739399602a945e9c930ea41d594189c470a0c77d439d847217cc09583c9001208a41ce874b0ea61d443f18725104e119423391c102b6189c314863902da1994259818f04161b6432d91b9109201543d081eb0dea027424f4dcd87520eac6824d9587520eb4a26428387520eac68282829adf194431342839ade0ea41d583ad05e20bcc01285130506376c1428de09adf35bca0a83a907560eb418682f105e600942898607050639fc1428eb29adf0b6c1d483ab1ade3414a27830d1bd135be17c8ef1079236d4004854104520ea41d583ad05e2341417980251bd217bc2898041050620fc734874b0e9215a42b78f01082a3ba22c1c099091e0ffa004c0091cf23924a138d6f1b9a160c00482851d5e002414280091c46149c7248d95107e1d4c3dc83d91d1938ce29f80570ab601ec22683e48b07160ca238d6f001239241468dcda8a2398a2c1c5850012) (ReplayFast.packedGroup 6 0x119c27d83f880b73bfc007847f1bf2010c23d8f3b07a601643d987db0f621f8c3dd815f00b605b42398f3502560f0c6b284d315e639f4115809f00be13d41f083dd08ce0044249809b0e82085c109845280bf027c77f84dd082a3d0c2958af31cfa15a411586cf0d7e178c00784731e6a016c23f8df9008611ec79d83d300b212143db87fb0f62057c0b6812b078618546b284d309be017c3a485fb02620f8c25c8d2d041606c406e874087c7134c26e84df09c2203c42086551a9e1124698413189ba137c21583e4813f3bfc26e84151e8614ac5798e7d0ad208ac36786bf0bc6003c2398f3500b611fc6fc804308f63cec1e98059090a1ecc3ed87b70ff61ec43f1812b0786359426984df013e017c3a485fb07c61384098882507cb171469743e389a6137425b8d490d0a1714412409f890a13d42a183dd08ce124441284e10ba2114202cc7bb0f62057c02d816d001e11ec79d84731e6a137c78b925f1cb208a404f848f00be3c9431e80590fe2122a04fc4df1e2e497c72c82290f6e1fec3d887e30f7a1eec0af805b02da3bfc007847f1bf2010c23d8f3b08e63cd409583c31aca134c23384fb0bf617dc24587f10fde016479283f907fe037421480a110261d04270820b0971016626f925f1cb208a40af805b02da3bfc007847f1bf2010c2398f3502560f0c6b284d315e639f41f780591b1e05e402a8741013e004202fc05b001e11ec79d84731e6a3bfc1e1848f08ba3c9457984151cfa3d0c2b4852b0e91016e77f800f08fe37e4021847b1e7611cc79a812b078618540af8d650d9e1afc26984dd09be0f947928af3082a02ac73e8f43081e3cac2f192130a16140c2898b5f0f621eec24984910dee1f8c23284f50bee17fc764805b1e2e497c3bd8e59003e01a402c8d8f02f605e40bb8741109618c417b8659071a02f40a98bd080b7134c1f383e300be016c215842f1a8635042e884638caa2114408442f842e1d0409843e59dfe003c23f8df9008611ec79d84731e6a04ac24784630fca10ba153c1d102c904c621584e1104904b6030854b07c9003e0078efe813b137426f8427091e2f12007c00f008a38da007cf470a5e0f643db88270fea17cc096800f0c96189a007c15f1e8e1fd42f9852f07b21ec43f1812d025611940b6814908b6003c1e18d650906027430e8153054e3c9424c81308863494c32d4131895a134c26f84cb099a2f6c5e68917042e1b8c27480dd250d0276256815f0be614bc1ec87b10fc604ac232863902da1edc41387bb0e4e1ef41e18d6509a64704314820b031e199436c81310cb605ec6c783ef1e563c5c04e8f25054f2bcc20884131cfa2cb47a1409d89be109c04e91b3197d027604e805b07fa13f40084131831e212442087a103d6203c426809d086215ac1fe412d9e8e1fd42f9800f0a5e0f643db88271bf204b40988628825b121c6fc8f470fea17cc007852f07b21edc3fd87b10fc6468437b83c302be359436386bf09a6137426f83530c3a11f479d848f09263c945798e7d025a12f40d6820b054e11946a281250d4e165459b8164854f08ac0b6863908be060439487e90e06122c04d805b0de904b60af82170dc63aac0af86e3042e359426984df08ca002c09681810e521cc438188490cb618dc31d83e71e2e497c72c82a70489121e6fc8f470fea17cc007852f07b21edc4138621026304c424786871e4a3d0c57984151cfa121c6e547f5801e3d1c29783d90f6e209c3d881230f76057c6b284d309ba3cd41e7920f1d922cc424ec5f50e4e14bc1e18305101204a431486270416063c73f82e505c612cc24e816b0fea1fe43c6879f0e824f3c02c8992801f3d1c29783d90f6e209c3dd87270f62048c1e1815f1aca13740078f35079e483c764822d0bea11c479d84751bf20c1440481290c4e082c0d882e316aa12d43144b5589a6137426f8d3d1a5a05bc9eb80dd0d071fb4399400f9e8e14bc1ec87b10fc617cc233812b1bf2003c098c47d1e7503f60b682170dba49fc274400f82be3d1c29783d90f6e17cc3d887e308c2119c0958df902620494007816d0ff61eec3aa87131aca134c7a2807500922d547788165030606b439484bb09721a0c10b932b0e0607446e580fd01853d1629783d90f761d545aa852f07b21ec43f185f308ce04ac6fc8131001e057c230816d0f6e1eec3898d6509a6137426f8ef11e8a18746a58d31042e12d40c08bd50e5207443818dcb01b6030a7a2c7fb104e14bc25b932d0c413aae8dc807526592dae034877a96cb1c9c0ac4b578dfe1eda5aac2391c6d2d4e25a8ccc967314bc1eb4b3188ea37e2596c28f1b952bce26e84df15db02d42c0840e907704e430382f6890f0a2c71b442f8f6e0f4a216c487090a10bc216924482bf057c23e8df908f63d1c2388f3502563bfc02191c50f761c9c0ad864b861a38da06fc01d01a5037606e80df0de9057e79d84dd02be2bd441d864b1c6e3aac14882851b9639f40e883771bf20c04764483b9d562bb47a1883b1cfa0a1471b4aed852638da41dc577050202a46e582911c6d1ade1bb83928c971374a05415f9c6e2d4c6fc80410c9606b41c6815f0d423d547a183010a5a3b2430382f7024a056439187b716d5057e325838f035a2d4c6fc80410cf63cec5aa8d650d8e1afc7a386a70a620c34599815f165a1c94375883b0d6e)) (q (ReplayFast.packedGroup 6 0x13741e7920f09ee150c03f8d6d28821d444138303006e0a9c6ff874d0df61d2c09185f50a4e358c02984d309be189c31491bb029a193c32493cf1cfe497c3c68e95102217242ad454388ea378a27cc5630ace37e4728442b89be10aa24cc5ff05c611949ef864127f90a9e0958129054e360c30884f6829b01fc6b680370a4e08e43a987b907b2393206bce4f052e0a347678e4301520ddc14082f70a16007c3bd407f829a3a5406b8e7d029a388477385271c9e01fc2869321060e0c0440684f7050a0c9c17983771ce110be17983e386ee0afa153c4dd024a04ac2378d82829b137c92f8e53029a1754722414d89be497c726814d1bc6149402183d90f661bec029855a829b035c0a48e7c81af01fc28783e5029a0fbc06b414d89ba17cc2fa8d83241e13da06bce21044e393c03383e50a4601fc288850f0a1a142c029814d054e016c6f18ecf00920f8c06b8df91b063c3c1e487490ade39c4054802f024a04e42e584f6854f38841f2830d008212620a6c5230f62053402083d91dcd05363a58e4f0a4601fc2868de301ae08e40228ee681af0c0c18484f7101a0c9c8c7407f96d6388406b84f7029a20345b58e4f085e01fc18482a71bc510be5b5842e81af2dac727806700a61b3c10282010d9a0b6c06b880d0676096c12e8e211d2a46b429382fb0a860f9427c8129008208e43a584731b0617fc2e582911d9d172e5798f0f078e02a42b5c123045a1d2417285631c7913e602d8de31d9e02a427c45439d06203227cc1d1011a03fa06bcb6b01ae388224cce9500a6057c78840d781ae0c04217c52726423b9a0afc5271b023ebc11c40d780b63b3c7108e950e8e0a4c78c40538a72150429f8ebf00a635b45b580d71bc6192c0af84f706060a9e23f83e482bf14e42a0853f00a635b45b580d70c96378c0a6880d1e860f94303883b244a0ddc59b828d1ce105365b58f2a81af150429f80531ada3afc29c8e4f0c9601fe180830709ee3c9440640539d7e14fc2a0807f07ca014c02d8de31d9e192c0258303054e13da029c53f0a8201fc1f2842f00723afc6b1853d09de13d4269830507b21ec43dd87e30e4e1c4427b8f611b06035c095846502b2119c0c7805281af150429f807f07ca3afc18284f71ec2360c217803909de0f643d887e309ea053423381790a7e1504217807f07ca3afc0a680d71ac605dc269853d09ea00e427783d90f621f8c18284f71ec2360c232848b0fe21d043f687b30df614ec24984990936057c2a188110822193c59b85cb0ac113de26f8e4a81af00e427783d90f6213dc27c80510dea035ca2f407f8a7e150421780391ac614f427784f509ee13e426984df08fe15ac23d847307b2057c6c187b102561f8c2328467091e124c2a18af300fe05e40bb848b0fe21d0402886f501362f2a03fc5410a7e11cc6c1847b02be13d423f856b025610bc01c84ef07b21ec43f18467092611943dd87110e4e358c29e84d302b2014e03f807d041a014c028868309153d0e75f83090c953cee02183d90f62048c09482e3279e0f5a6b1c4df1ac6497c6b04f35a81208e2795ce4f1e4b097c0338d989e2f01040ad4f138f6a208c2c74ebf8c9613bc990842e9c973afc92f8e469b07137c72a925f1e2535b626f8d8324be35b2406c4df1daa497c7254747882a3c5c7558e7d001e1b3c10284df07ca148c3a38577015209fc406925f058120367108f111dce011474a83d926da36023a3c00f07ca148c26f874724be38847878ebf1ce2089c1e385f50ade203437d8e951b023c423a3c00f07ca148c7018e511c9e391c7218227078e17d42b787470eaa51041f78d6c9e2f3aac73e8de300b6003c29c84ef0a8214fc32583e51d9e3c5c7278e470ef601a46b6803728821d4c3dc83d9085d3c5e025800f0a7e1b3c10286bf03ea137c92f8ebf06063c5c74a81d10bda04842f58f1104be17546024f178a7e39c429f82851d293b3e26f8ece9dff3b246f14ef1a3421c1a755cde31d923aaa76ec0a906ee0a02325c4df0c953b2602582a782720a9a75dc0a904fd3aae02d8bd09cfb11fc6f147c78e221f1a6f1c00f0ad6375c2938ded008a0f643d986fb1bc637ca71bc32705e5378e6f18d818a4e36026fcc4dd09be02ac2074dd9871e034a6e5c5cf0b9a3a726cdc5670e91363e1158521287935961a78d31830234b695183b4922f245c5ef4b2d965a2f7a5e8cd9b1b7121362f5859e80b7016c579884d1c0e0a1c7074bcda6da48c25e5ce7124be390a5e2c5f30c4d2d7e23e8422966f137c2a0853f0d092cc622e9260965b354448bc4b11aad2136148805b15e60a2c73047f98b360e6a2e2c13902c9016e02d847d0b8904ce09982e48feb109c09646859e32497c72d46558aee0a02325c5410a7e18f6701925f1c4117de10e86eb077247c492d45c59bda00fc007852507b21ecc37d856b1be6156c2ea8de28ad7137c2a0853f1bb2497c6f7454389be150429f8e5124be3c3a270c7c907b105fe5e5817e890f112c06d821b263a044a217c4df0a8214fc215ce4d24be3b9a1f2c4df1cba497c78e43e389ba3aea1f0c2911d49057e26f85410a7e395c92f8f14826315dc2cf409f891e373202fc13905ed016e05c841a80b34a546e6400f9dba3cac77f800f08fe37e4021847b1e760f4c3d887e30f7a11cc79a812b00b2016c792848f084e) (q (ReplayFast.packedGroup 6 0xad413e51bb80e60fc28d7c2d514c5467e292936e8e73136439c519d842e4cca8ccc6c527511e6e077879aa32708cc99f4cdf859e337a8c6c2d52661455e10c9306a2a714648df4d6f8a4635ba6c8c5211b2137fe1818dfea29f12bc9e0503f808246ea81dc44b265d0cc603783309fbf4f347ef50358db64f12813c21127b1408e37493009f5f4fec8c64f55858e220246ec21111b9358e10d8d628fe312c43f844f9808213e27a6c52524ed3d1e01f83d89b4b14846d24f45874a50c27a1c4cd25ed3cae26592b6998708646614f2584364c2a78cc6e310d13c4637883be9c8705cc7214cd7841e335a65dc21119753c3e26292d8995b131c65643d587860f523fbc6eb0fed396626e9198801b003472c4ecf83da07e408f4ecd8212042c7a64ecb858a24aa75fc23304623aae1c98ea387363a560ce83869d13006400d92549cff14944294e718a5e0f6272ec0a900c6019c8d78e5b975609ea72bc40701da110272ac63b0645394e05480a52359394627587d3086d393e0cf84a69c9b1b2c362861324a9392e0fb81ef03ad391e2bc840e9c8b01b41034e43849a0cf271ec21f01ca081a708c129036937ee2a082409bf337e4180830d22a537e681d83032049372e6e58303060240d26e5d023061a453a6e2cdc522ae0c348134dc586060c0481f4dc38c1e0bda6d7c4df01d2081a6d1c2150301237625884e891b7236c46e851c9b27087410a8b6e9a1f084c10b8ade9773343c2588bbf08922ee2687cd0f089234726c7c2dd0625360e2f582650b5e09726b6c5b50a39358e16780d9089e467490a4d6184221bac9a84bcb8b161b6c2ee4b5585a64b3a59bc0db089a169421b4ac781520a02431c6bd0d8a1a9a41dc18d0dc6084425884e910061ffc40088450f2a480432e91ed060a06f23b3c4dd0ecd1fc60c781be8e8f2b1c2248ad0837f08440df46d386960d245b746858dc64ef2341c80b0f5a47ba325cf2715e63a02324c5f505c518f6371821726864f5a313c30d060a384a302c1d126f5176e09581291d851726094830107ad134e26e860508dd0e76303839c82ef05dc73e449b8c0e18c20dac041237a08e20bbc1771c3a010403f80531dde12646bf81b502be3a4224cc3db268905de73e81770b9212642928053008604ac1ec87bb0f661c9c3aa86fb09f2157424d84d28a87120421144d382b20d4c0ae449b88f636840dc8e30890b0ddc19d4177893205dc2428db305223a22242c177008a1264292800d08fe378c1ec87bb0eaa08e4180848509360a5c14885431aee176c6c9449b9b5e0a9c6b3448582ee0114292807f08fe378c1ec80530f661bec2ad87b10b9204ac1138499078a015ca2f86f505aa02ec6d541778932368470b807f00a6149402d803b07b21ecc37d855d0ab61b843dd87110f621f8c37b85c90256126430a800d09a6357c3138d6b00ae370c78d83e728be16940bb8179090a4ef406d884110961d04407849b0bf6119a313c14903ea07f426f825f08f638ac71881d703722dfc2248b848b9312642398dc50b9238ba2e5d3bd0fd221022e4c2911d4513e61838238893339f424c84f88a870a9c74244f9808614941ec87b30df602e4029855b0b8213dc03f80530a4a010c1ec87b30df615742ad86e10f761d540068e3b04720c1c1808ecb1dbe3b341538d9289ef14d491286a10a26167a24cc47f1bc6010c29283d90f661bec0298dcb0ab50f8e3a485631bf105363718bb6801b00346f1805b1b46380c23a8e550a4e089c03f83c500a6053472e85f31c9a0f8c1ec87b108fa1f8c3a48e570ac613e46fc8e5b1ca23aac04f8e46829b39f4006c00d1cb601fc72683e30a4a0f643d884f71cae053472a847b1cba17cc2e48e510f7a048c3678205082e368c7298099084e0ff42b1856f1c861264160827c893312641b283771bf6391a006c14d1caa01fc72683e30a4a0f643d884f71cae11ec72e85f30b92394437b83c500a6159c3a4800d0a86211a2e4c07f078a014c57984111c86363c72d44f7829a0524256848300fe39341f1852507b21ec43f187bd029a395424c84f71ca2123c23384fb07f2150e2138e5289ef053472a8e4d07c614941ec87b10f7a1f8c27b87b5104610546fc8e531cb6158c28185130b9a163c33d863089ef12646d1849d1ca22bcc721828b1c0512762478e110b050536726807f078a14941f183d90f6e209c3dd87270f62048c26e83cf241e391c116845b09323584269847108e6395c72e83050bea053224cc4dd025604a472a8dbd1c8d10be012801701a50f8e0228e02854f019c12f83271b32143417983270da608141f141b58da608141868307060206d472e8ee31da2019c12f83271b32143421741b586020c1c7268ed31d7a097c30386cf040a019c193825505e60ddc8d641b1806a514a03fc07f01ad0536404926b07ae18a417181b1036a127425a8b5481af137c31e407f81ae0f94153807f1ada00dc29382930932053411c9441061a3aac27b414d829a360c1e4807f1ada1d4c3dc88630855126626f868481af035c73e42a789be3a5492f8e4481af0a9c0a68d8300fe35b401b85272852035c27b8301237608e40bb874b02461f8c24c40d780fe35b40a68d830792149c02984df0c0e10ac43187b30df6489406b925f1d2a474478c40d78c0e489406b8e5a829b053423983e4829b) (ReplayFast.packedGroup 6 0x427407385070d9604840f7821f1ec60cec0f980c7019a464c1c84f63854203dc1f8919510be42147b1908d254e411aa14cb0d06aa308a9bdcc2318822e1c8dd8c489f232c34611834918193da67c88f689ecf0eec36886cf290a023c0cb806488773d9ca20808d08754c5e2818501251a4dec08f5099842a4c5a83dc3051fc93fbe84c8fef060a41ea9a1cca1058e2b9237ec0a7285110eea448f670dfa51041ab808b2816097c2829343268e522ca3885030a0216fc21d8536a91b03fca13c1d5083110ee30a834107de11eca13843b0831509e36285a1088202ac07f838f071232b4a1382c715ba2b8c5528ae515662b4456b86e30cca1f5aa13cc9f191a32646508c7109b218e434286e3284d522e28192a30a0e16f40cb82bb03fe03ac92e80ff028e075420c846b081d4a8e56383890bd91bf67b394412816097c28f945705421bf4951547595c60b4469246fd9ece5104a0594570116097c9ec85070a6e18bc37e41a5a8ea42520cdc19b034a0e62a3ac2951f313e3e82582951f1d4b667ef85cf25b14c2ea3a82d50592296a8d7d30b05a646baa20cf670a0e140c280948b06c60eec93c85bf25d603a408f804701060d7c0639440a4f30eec28386d10d9e039c946804706be49e4103832d291a4d5293cc5bd24f152360549306a9173d9ca0594751cba522629b948788f6108a72ec0471cba5216033808ea9070e2407f52a39fbe4a8c14a8f99250e3e3aa40d09f052a3e6a8ddc4b526dd427684e82d305922f9a7b3cf672376099428185010d8a0474a4085bf281b3aec0748121043e088c0f6940ca9031b1407382b523fa04840f6821f281b0e448c08386a66706a41c351bba8163d9c2818501237616fc84e80e9077604828ddd1fd06c5427661182c517e1417e0398258a09301bca064f5da54e4252766c10b1d9a0ad47ae4fa18a0a14dc31793329ed3417c1438fa09ecf52042808f6906ae09947b391bb04b93da67b49481281651d41dd85010f8a0fc27b4d40b28ea3d9e2de947a8eaf140c28f8f67213a520c82485411ba21d5c2ad4ecd9d9a042c75d8f5d9ed20a247ae4f91852a0a247c84f6b9c463daaa41d09f27ca0a5415a8ebb1f355206a05930b28ae51fe2de947d84ca51ee92f83f0a7eb1b9410a93f4a8f30b44689cd13089634829f2d09f0512415a37ec19706ba4d041c9456d868216844c58cb9017a261c66a8cc106ae135410d86e301b62cd4655903b09da1bf41d1816b0c76200c3ff878d0e06203c9e78e55025e15b49f2540398823014623821b0dc613b440188450d8a1af47958c35189218749de46fd817a335466086e30436112c37e47d385a234846898d250436036c22586e30dfb10dc3e984ec832f07e4a0182ba8327064c6ad40a18c3a1b6406d84db0426195c42488410e621f540f593f7101e06040c28435024e0284332815302aa01dc0cb86fca8ef06a40cf8398a8eb29b41638bf0a8e728f41638b22a8e32a4c1638c58a6b30de417b5341a68207fc9ac53418da21b3c365820726820cfaa37ccb928db0b44549546b9a420b1464c546999720b1462c5463954a514610b9450a8a70b1c64f8c6518b22c8ca298c98a8af51ac56082c51501514e10d94518c7605ac3719450a6174c2c536545189da200ca26c72d0f1a2114a26544f950e28b454880bd02d618ec0a186e7042e13b4401872d0f1a21140c093cf0cb63bc601a8ef08f8b16f436886cf07da482c00e87c4a89b39540c083050cad512e2e7916aa0732e4c9a48c76a06f40e481b544985ba395281cc5d50ba640f281bd0390b9e40daa23c6d90c3a195aa20c6d10d964d54017833f028236ba93cc0830112141c281928d0a6e029c23d8419005e068c2074e5d8da21b3c023808f1cba49e2a1ec63b02d64912a18c6e3042e13b206fc01301bd50b63178536a08b0c148224f1b8e223c6aa14c1c701a54d1e0259346a84f4fdc42047c580e22eac8e682ba8eb71d6c3e291e0a81b0cb412d540ba5b2174ca054cd1843a334296cd2d9214d502e2e7909ca7eb4f3c9fa83b49ecb00d47b2540981ba20daa01c37d01622eaa9fec6d10d9e0bd41798379027a081a9f2c5fd0a960dac39a53d983e207342f682baa78b054c93fd27f09d94f0e1c582f6a78306040f081baa7531b4436781d10bcd4d0e17982f507124d0a9cec5010d8a46fc6cc8386a6f703a42df536fa4b647c43fb4cd18dd633443fb523ba47601ea9b6c223077d4d4630e9166a6670ad436286cf0d7a1b2c1c9839b033a073499991c8a51f19b4947534982a64cb297ac5030a0247f497a85bea68f07449a2c16526870094069533f89961a9a7c1c15304163e0a999d2b7070d4cc6067839a88df04fc2374431886213b2997c63b0cb54c7631d863ea6170b446115253a4a613b2983c0e705754c0640285d7905e175a737c36505ca39bc3bf52f7a5ee0d441a78b72a5ef02f41aa8b34a5c3349c692861d19714b662ea909ea5af0b4c1648c7ea59f311c1698c24a57b0ad42df52b7827a0bd2953c0391de301546e88ef100f54a8e8259095250f15042ad8817103e46843dc800107b149ae2fa812905c949a601f8e639cc60f62931c54123a1485673f82f91ba1483e2a0855aa37f140c28091bea40f04a432451d1807239fc6cec0550f621eec3d991a10e221bec6ce51bf856a096400e827ea37b))))) (q (q (q (ReplayFast.packedGroup 6 0x510413e827f28e60eec1c480ed28e2179c52a81531f190006148829300020f647ec4f6f8a0614041328269056a510413f8357284938e63718185236e195a430c1ad07350c66027843b0a0638e44308f6f05260a147b98ebb21f2147c18c87b30df6516c1f790ee9ee7147c7d0825f048e0ad487390f9063243b43dd87b3008a1d5437d8239291615827b7c5050a0209a4132835704763dcc12e82b505720a4c1428f6f07764d1c9fe900921be0c04549810b21e52186027843b1c72140c430804705260a147fe92a321e53ff62ea92a321f12186280826904ca0d5c7b9825d05260a144304f738da21b3c009801d00d601bc0698221238d3dbe7b982b51edd218613282b510c138e67fe804f1c72510421d82850526430c7d0c2a10a3e3e8485790f9250e43b2861c51f04be0ad487390f9063243b43dd87b3008a1d5437d82390ac20d449534ffda882013c7e5c2651f23091c7c2c35d04d138e6a20843b009e3e1416a82d314660a1414985bd1572147c71c80451b2a1eec3aa82391f222afc22490f31f430adc96c4f9184be091c8ae834515353e16a208265048e3e8271cd16b0baa45ba18ccd9521d9061e2a58e38809f061c027831904464c5a766cffd0606400272ec14126b10c6684e804f0876140c2de8fb3083a108c05a84bf081d013e027818708760a141498e5d0631076e06281c703b50c6607b85030a020c642df8ebb084a43cc22a90ed0fb61ecc6ca4e5d830e013c21d82850526140c18c8ebb10c343cc2ea90f886333b3472e41c3831e218499a404f8876061c84e81c306320a145c3804f1846310437580e70a0e1b4436780c7019a3e140cb8bab2682081c0b38b0d1f224ca484c4f85819a031c05c85070da21b1436786bd02423ebc033919b005e081c3b381a11876483460b404f961a045c0f781ed1882427461180e7050a0a4c07b851f0d96031c027930717560ddc19f8c0d1f2205ac3fb87a70e5a3e149df805528be0d648ad4f859f220d64861404f9846147c8df8f73006e43b46ca945f0f76013c3aa8239069e0e449ce90e6863316f4142829305a63d6c6108b7d0dce0c6410880e70172141c36886c50d9e031c0668f850476065c5d59341040e302c0b38c1d0c822edc2768c1f10061fb4244845b0956104c9f44f85a1e646fc86243198a061b2c0f790f3237e2b1c1bb90c5067e4544605831906b2457a7adc2d32325388e7118f5b06023e12766c6bd24f24db272ec22325e91206a3b84a883b7088c35e936d01ce3ffc9ee41c3819e061a0e0c1c103b2070a0ccc6d10d9e466c9d6820717560664128802e830f10ec72e84808307061c0ed818289034c2c8d786bd0a6e3f2c93182931f660a448df8197206212041df8fd503e63b32240c2b70da21b3c1dd820702ce0d042de8c2d09b62e1c53686c5161a054c07d8f8d182e11e413b8481094e391c210526385260a447ef85d51fb9472610684b5197652844018801020a1cb4900937ca07b07840de4fcba35e1414281838920620a4c7d98291050248d401282f71f960c047c681d3084140c6a468c049cbb397421d4fff8d8a1b3c35e86cb2092472272ed1af268e14dca528c0505260a14a548e5d170d3d6625a93d119753976985851f1cba2c340a9903d20623d648049263237e3ffaa54c6150a060e3c1c48c49158e305c804866706020dc462387950db2529e4288688a94b14dc30a91af268e140ca468293050a0b54a5282d5291a529c5145035896a32ec9489034a94f1f140a99036a94b0e3c1c48a71158e298436d90090cce0c04344919106e1528e3c68e54a94312d465d92030385523616a8a5c8f8b0b545214757a4be482c15d443b8d7a10ec3ab87c5291a0efc0f794a11ed2098c242c5030a021b2c03382b5237a121412e54a18d7a0efc29b8831015611ec20c549f99822a4c2258cd4a93b3d8c16a948ea9371334210548d8f8a1d5c046843b291a1f12a4cd47529270b4c16a8ac2a91b510413182b5291a091ca05948ea91b423c9ecc28920a54b6636886cf032e011c9ec80650b7a141c28186c5057602a42f6948d005e0754207813f094d1f1621d86bd0f8a524c9b6930b0b7a4b646168a6d1882112ca405493a13a46bc7b49493237e039ca05811f03e63e423e2c75708761af43e28047077e4db491b88308f8b10ec3ab91af213a045ca0587c52816411e6118b0d069e30123e2c2a10a3e1404847908d0512414c8df90470a821f14843855b00c2205c8d08dfa9ebb1b9484c475788761d5c1348f5c9f1f327c1638ae29ec73d8c7c78a2d068e28ba7c7c34d06a62a1a7b1caa7017a0d1451f4f5d8d7a3d8c9b6930b0542147c7a88f691fbe46fc7c78dd10a82468440b855b05aa173c7ae549794de0b546235495988e0d4c6025493a796423a7b1c11d235e510413382b51ed11d5e21d8f6304d21d5aa48ca451456054c539548fa91202f4655834d16695226a44948b86a60d1c5a0548999f60d145b9548594da2994a2bc44914d53b366068c05068a2c323abc5010d7a0efc9b6930b0b7a0a84a0583f10eae3b349ec801307d93b362818ecd14d93d8e21d82691ec55106a2b82d305aa0b2453c5165a2ca5104a34516585a60b248b25441a54e0b141a88c9ea54f2d3c1a98d24a2cb4b5c58c835318a145768b2915f0b9e45728c9cc1b089230827b1c43b235e) (ReplayFast.packedGroup 6 0x4394085844b19e22f240b581530b3a05f49808d3aa1cb1b8ca288105175d08262de82a1090a420410490e505aa2a42872c2d5293a2a34224944e90d301d4132420980023d742de84852102161443482d515922b7c55184db0dc218ec10490618b420e241c78ab115c2199c9fb861d294d0826434908100023d7416a8adf090a2a8c35e8209077e0d04529820b27392a6633393f7294d21a67ae86bd04120efc1a09061090a420437382d5153217549d88449153a43b4969886895331af400085851eba4204242820905aa1b9c1df83410b421f1c5538a9907120e3c55a8ae70cce2b4e3eb8ad29533121484080011eba1af42c2820905aa0efc1a0821721c91f1e10b86e70b4251443e384ed07120e3c4008a991552495e41c861d0cce1a22082c21709da2004900815324fe46740f08105037508260008f5d090a4204104822124ae0b54a4e8adf273a2a8a69fc3a31a7d4e760b58a5302a616140c093010b3a2b8292bcf5d0442082400084852102161416a949d21ca4ec4224859d153a293c566816b02a64c040c050e58dce16843e38a57154e054c0b5927e9ee7495c27547c78dce51445248a9d09da3dcc0a987ff100249fc8ce87cf240207940f0816d086e06ec01987c6a0c312147ae86bd20c23d9e1af83be890b42047ae80010a06140435e8f670b7e4c2c1ab826904c60efc0f781f1090a43947c7947106a60fbc22084151f59439694991d721ca458616482d514e5439637080750a6a0d4c8b085d521ca0a148465161a2c246727b3cf5d210216f47b3820903da088495a9061258740c436285a114da31046238c2d170e02fc371844b02a62edc276903b187620041f984a9240212b40e052b586ae49be1238262a0c33d7484080010b0a147ca4b948d26fa299422486e704421f140a982090b420d4c2768f73233a200c3ff880100ea1cb43e79201265a06040f281e1086e503c37b87b110a608241dd81bb052242127b3c5bd21023d7400085350a0a1af41df92b506823d9c5368c41185a112ca014fa3a0c20a1c7d14f678d7a0efc1a092b50b7a1684a4b86e124de4df4532844909da200c3ff872d0f9e52347b38df9029246740c0807503ca4b0c1f84f678d7a0efc1a092b50da21b3c2d083270652065c10380d5086e0f6c1f880751ece060c00b815305ee0e243e24a6585aa29929bec2d514d549be10b821314d542863718c46a1033d7483ec22326fa331e04692f4995332a40b58ca9198e18ec9e7926f09113fc69fe8223262e3ff47f7cdf90baa37166e28fef210242a26fccdf921423fc4182907ca6fb1af47ae936d00020d7c2ce9338a6f70b245f15349a40606fa7b5cc0327762ffa3e3c057281e1f1c03d4e239c463daa99cc2230a12141c36886cf25ea4c5c0418089022a031c067919b005e4ce41cc5329a6560b1c632932918e14cae5528ab3265305aca2453018c3a1b6439587311072212497bc6890d5e195a870cae504da0b7430e90e0a5b351c4954945328c515b62b68a92a0a72b5c1638c929f5b414c7cb82851f59414e148828720a54aa656e82c719314a9e52a82c7173901a60348440a1030c141869080a5270b2416a8a82a4c70b2416a8a74a3af0b541648a7e8eb71d6c0c350ed82d61b840a193bf0baa40e63988849265d3d7687691d7161a4a4c8eb903921da01d496792631eba05b461a5293a072475c87680011a42085c03a92cf285234640b686391c72167497051d7a1da40e404691d7250f28f41688b4ea3af40e404690ed28ea475c97b82d1011a01d47ae816d15a1475e8769039011a01d456094410b7a51d48eb8d2128f21b8c995816d1a3149e61aa834919f5475e1a0834d04c6091c6764371a7a60dc28b6d1d7030943b616990ed213a16f481c8001160a16142d08c211eb63dcc03a8c25160a308429a851f183a05b49dc83530ca24284a0a916c9ee7085c7b952298292120a876d03921da524c16a82d3157e51042de8ab900ea28cc224944105aa0b4c0a18a9b048e098c1a093b902da2aea876c08d207348a481c90ed235e039c0008121043e498c2ce937aa4c750a4967522985a648a291dc16b1ca948a681c90ed235e16f40008f5b184216f460d80e70b42047409083f10172082410f83db1fea2df43ff88010f9e480421b81e30b3a409c61351c784224aa28dfc59d15c946de55282d119d9464e6928b4f1a421b8c8a8516b82d643be0a990eea2b718e42455151842e32ca7fac6e709d93fbe6e28ff49b97372c7f750ef84164a4c0c04ff9a0160a147fc50eda8fe40e286fd2290c5132ce65993cea0734274a2085030a0216fc074826906824314090821f207251aca3490df058a327c5ce93491919437e6928d1926922efa81cc2c905a64b5c63d903918a1431686282c905a62c62862cb4f058a2c8a027c197040d00062848001009e023486291fd0a12013c000808d04ca3e44862c509009e0004046826504d2140c28086c50b7e503408e50c380ae48eca2d50afa34e05d27fec04b27513ea6066919a9f4318ec1a6865a9ee71b9c98084ec9a5b08540a98d2d03053dbe0a08206887746dc0c243198892050a000c04f08761af418c8fb31ede00041318485056a07bc1df944080030a4c14892631fbe3ecc7b7808b0a06147c28086d10d9e097c7d485410ab6205c40f91a10f72000415082c70b7e)) (q (ReplayFast.packedGroup 6 0x5426118822f057607c4a85950d077e0d04a84550daa1a22cc16889d4aa1b0b4c16a889caa17286c16a88b6aa1354244f488b313122694a6c88e4aa130b5444688a3112621dca83c44928a1500e2d986cb256a4e2c916940313ae0b4445a540385a60b5445049318b66000435e9507291648b449f936d068224c44a1493f927e0b4c49649318b66230c498893e926b12b424149318dc6085c2dd85bd124624c449a844902da49fc9dc815300ea500c4795507800216cca8495070b6646bc35e8231045e0aec0f88f66aa1316cc365938b2a0f48b444282d5127d4e2e118822f04664e2a3e2c7c5170d541662482d514e1540e117826484c308bc13055018436112c27654ff86a24dba9cec18f0e0516fe28685130b7d40f60a9903c8317195c291818aa07b082c1da87a70f561cb439e903c831718ec0b583a50db2082c3c48703101e4f3c72a818b27391cfe0de873f246540061519000a9fb05ac31d92d2a9f70d3c05e54f989a2166c43154f7a9de4952a7ac4ad295553ce1759254a9e30cec19c817304b153be316933f8d8a1af499f54ed8dba054c25a94baa9d707fc09054e9811a3ecaa73c0cf099a047408f8ecf25ce075c02493e6a9cb07fc08f533f8b364cfaa71c6c50d960baca67d4cf067d538639480b90e06035408f54df8b0a001a6f2c355276618746f254a188b65282a6ec4890eb519063718640a9b700a492a54d988965142a6ac6d929a9535e8fd8418a9ab0844a5c54d3a9724deaa68c189236549f693e84e8a99f07dc1c354cd81d2532e067811ea99311a420184a2a98f082ca62c15325a540e610b816b0dc251440a985d5207206023bfc21709aa18ec0b583a30dc252e425a84e910061ffc396878d27ee203c0c08e55279e19840a5803505ca015403d870f0efd530e2b8859ea983116c914c615245152fe1178233067152f62bd8ebaa37305b4996927f00ea17548dc54bb841613a440188010e5a480481ed03d030152e625a861d2893512427454b7811a09a2a5ac35726d952ce1a6945122c135b62dc8d6ca9630bac19d54af8912200aa56c75b086d52ae2348e4e9a6308546984489908a122430a93bca78b05ac10b8345278934c60a98d30a95311a430954a78b7a4ff2a52c247067e4c1c1758ac6a9431854309548d82d643b4242d151090a4cba99dc4cf0905184611983cf0c221472320d1512676050a244c64102de1b1436587ed0f1a1222a45c231045e4c1aa3fc21720fa200c3f6872d0c7205b424593b903020f7c01a807a891312249c2845b05b6184aa01c1db23cd1aa68ce865d80ea47f232cc65d0d5219629f2d40327c94c5e98b82c718f551f607a8206a8a718743719452898b1314254546b85ba0dc2a31cbf3058e29baa29c4e52893200c40088451072195c3579232a6934d242735443815a09faa12cbf5058a309aa01c2932805505664e8ca318ba5144634468b8cca063c345940f8e7e06f2a06c16d2131500e8798285213d4ff6046947ca7774eec5f753dd817a31449e9c35510a94d969b293f09b0704840728d82a7a3211441c92f78c3a4bda9e3caff058a2c129ddc2c518414ea65f982c518494e763318735847a1cd2942d2eb25093ece8fb83f09ed33ecc7b4533987de09a298bcabf25eb0b1453f52d994560b1451944c989924b6a969d4430cad46fe1bb827ca1c3318c16e8c6ea103054ca50410586a61b8c082507d8dc613b27f8c599000d3d767ae8a5b058a298a7aec2d1058e2f9a000c001000e16640004f5994ba0b1c5f14ef197ea0b1c5384eb384161b6425a8cc7a6ca3aca54cc63b15310826046826480033d7483e8209198e2cd47ae80010d8a51cc2de8b0d256a2dcca448b5b147a2db410d844b0b3a1b8c2c28b750c3a453c7ac8b6715f21334727845b278e2d82671c2c915fd331e7ae8ce31de2088c6634f1982de1222778c2d5059200047ae8ce3041228fc51585bd256a28bc31d8a3509b628b42c28a3b08923bc437085a10c3a28345138389153228c2778c59d1481338e67180010b3a3d741118209000214d4282933925ea4c5c08a8ff11601338e1048ccb85aa28a2506c61d206928261a68c0c890b3bc493f4209a1023d74000848504124c2c504947126162824a478f8f255214d42828503141a332c5408aa502d6338c9538389071e0bcc559827d21c1338e10b858502a6060498091be9997085c163810b18ca05ac31d859d1c7218746504a0da91e4b647c74a09a4c64a4c8eb9161068a514487685d500ea332c78c4209890a42047ae83af0a3e16f41048a09293e33548188cab02d6523c05e93b90ada01d41344a09841216f424290811eba00042c28ce315ba34cc67b821309b605ac1a28d550c7e2f5c5048153021605f42ce93011aad18fe31d83a30b420e241c78d071aae0b7433386d90c7e3952504c4850412338c67b80012102355431d834502d60e8c56e85bd1a66283450485a10b3a02846ab5257889630b2671c0011eba420424285bd04120a841d7948f19c6495c0c9c38f0442064a92bd3b115c62f740a991c90b3a356a671c217075e14d428f86e319c60b6455287750eee05ac31d91a10f721674572861d0cae38e41e8884122e21e246e893ce99c716149698389071e338c085844b19e234ec0b59301277d338e371821728a213b46718cfd24ae2002969c2170b0a) (q (ReplayFast.packedGroup 6 0x200c42286e71836302c928831902d612123e3c3dd02021af49b68747a61a0d7a1eec2d3020224c42db86cb07ba1d1c3548b048e8f16f436286bd296a4db45838b01068211243e3874716211f1e35e82230b7a52d4583844916024db4073838b251a031c7fe862d17560c9c6fc4747a9aa514c57484ad095e52ac58443dd820224c42db86cb07ba1aa6046856d81ce048408e81ef29490f761ee86e705a60404498851b0a3216f47ad8bfb06a615b45be865d843e539a2b6c21702a649fc0b68c1c87bb04042dd86bd296a0f740edc1db25190f7635e810104464db41a094b5042e1b9c07b89310bde13542de86c50b421b2c1ee8bfd16f6112483e87ff100220e42b6838b17f20e847b58bff00ea18e40b6863d28fe474c407927f0256124423387e30e0d15b65bd839918120bac81a8d090c2a52a460043dd8d7a04049b68341044652d407389310a3614642de86d107ba0e2c2b685d5089247f49468b7f1826020c04480c71076466c0178767185115b635e936d068252d410b86e720fa2004900856d0d5219749dc46a982da2e022b6c21702a649fc8ce81e100ea06ec05c91e687bb1af49b68341000252d42d985bd29860e6417583dd0892174c8aa940b16fe30c41818eb287bb085c373907d10062004422883907ba2e2c1efc58b25ed0f76373819382a61aa2080c5b30b7a1af4080819307ba51d462393b1077e4ad41108bdd15c602fc5b98cfb02d6086ca3a84d5293a02f40a9908101f61f4a1eec193020216cc2de86c50d7a168437183dd07be28f45a08b5b05a218ec5a783bf03da088457c80bf2a0240ec0a6880307e62d9c3f684ab08b63c645b043df87ba064c49885b307be46dc1a687d1158251bc24ac34d042e1b8c1fb87a70fed0f7e10b83dd0dc6064c08089310b661af41df822107be29545498437954a0d340a9856d29f90f7e35e83bf044207b410b86e30b6616f4362949d086e1254320949f089604245e4814d297234bc1ef8d3a892b33c422587c6886f16cc2de887f18590f760c981010b660f7451e82d1161a4ad45a743dd8b66085c1ee946f06a6220a1eec5b30b7a1af41df92b503da08849614193926216cc2de86c505aa064ca49949727624ad451f8aa7092a02f20c9c2d505a6040449885bd0d8a1af42d0819307ba28cc5178a35077e11240f68221144e28b431d86e709aa2834520838b146234fc51c83df88d2130425343dd83260b5416981010b6616f41ee91af15722a6c224864087bb064c2d9949d0e8e064e16a82d30326332c95a8a3283270b5416989310b7a16840c983dd06a62a2a0c9c5b3256a40c41a983de820313542d985bd0682269c21b810128ea4ec45718cfb16e605ac05e819317ba054c07d91c90fa7342c1c58d5a83270ebc0c94101934e04041ae47d18dc616cc2de82a10b420b4410d9479232641f440194dd0fa504063718437134e0d042d982a1075e040451e8aa515260b6410b863b02d61ddc3878ad10ada53f43428e3902aa212403d87ef00ae122a2b6caa502d61874572838f07162954995815328410fde0b5863b289904061fb8437134e0d0449885b30b7a04045a08b5b0dc65404401848916c1040610d86e3068213542d985bd0b4215b4a4f844b0216040467883a30c7605ac71c93bf0c3a1ca469d8789101e1c0c1c5832306d634022b6c21b075e1b8c1a085b30b7a41f440188450f8e18eca28932f0cae148c2b647c7843641f44018845195643941c78cfd0c3a1a146794437934e0d0449885b30b7a0a8436282d5086e524c9d88a3f154e513c24ac2170dce4f142768a5710020e3c1c4883915ce2ad42c58d0927e253d456c44378dce0b5416989a7068224c42de82a10b4212545198a9b11362ae444f821702d60c64224907d196649fc02a88030ffe00d43c684890f9e01ec72a875b086e1c1c09480dc892b1b9c16a89a7068224c42de8747146a1124517863b074616f451a834109aa1b142d08a3709121f44401881109da13940ee8211095a10d451383f3092a0e3c2408a388e8f1b9c16a85b30b7a1f1c2ea84490e8e2a74546816d265e40e44208a4f0f120e2472a82dd15591f1e10b86e705aa16f4150944f20fa51444018a9f108a18e432d85cf0f8d269e1fb85b3256a52641fb8931256a0d042d985bd0b420f7494388838b6651bc371821711062b043fb936f0f4e12b439687ed108a2b440b693d7277a53040c04883842e1b8c2d985bd05a251e483e810510062efc4228d1902da18f49de927f08b61854970814926750f7637185ef05a60b54519889b15722a2c44f8217089241f440187ff0fda21143e783dd157521fe37185b30b7a0a842d0950110fe52bc606487f8dc6495ca8080db181a1ffc8a887cf29590fde2d9834107be2c342de85b306820f7c6169031292e29b437191af24ae54040828c3510062e1c31c8845071e195c30e950487bf16cc81894970dc624c42f785bd0b420b545328ccb10fe220c224821720fa200c3ff87ed108a1f3c53383dd8c7205b431e947f09164ef49dc927f02561c1c1ee83df0c3e00d43f180dd0e921bd423383f7086924c649894a70b6616f400086bd28065424916950713d6542c16a89a7069a239aa85c895069a21e24f5c5b30b7a27aaa83ca1f05aa22e24f5d507134e22d447389eb29b22632a83c2d5112a229443c95071121) (ReplayFast.packedGroup 6 0x31ec64085c1213a023416482d30b16085c370811d0172033c5c984b5029a217463c8c6b097e1aac8ba844918e9066635e810126da0d0437082c903322fbc64e94b518c6315c31d816b0c3a195c4208789064643841c494c71735066635e810126da0664a5a834104460b5416485a107ba313462e8949129643b43bf83dfa9ce2e321eec6bd02024db40cc94b50682088c16483dd18d225b44b5903929ce2e821eec2170d7a088c9b683410dc20b242c594ed0c3a0f7c83e84e90baa112425684af0cb2210c41c86890cce0f741c494cd18d90f765ca83990d562e620ccc6bd04464db4164891f123a2fd40cc94e716f1066610b83410dc2534a080d29323ae15b416a82c90b825104080838f148a221c44486bd033217542248a7b071629dc8b0883b25da29f20ccc2d505921704a208101071e291410b930b0d7a1b2ca598ff524c6200c1ab8787077e07bc1c5833b14ee458416d815303320a141874101842e0b541648a8502020f742b6c35322c10f7637082d505921b141ee8a45195a29f48b084af07be13a21eec6e129724582080c2c905aa2a142e094410d7a168453d810108920d041ee83bf04422912080c2c905aa2a1410b86e114f611247fa83df22c103ee2d981010ada2db42b680fb02020b4c5a6456d8b6e15b431f80fb020216cc6aa8d2118821b9410a8355076a1eac39e948b0b66283c9f7808d01ce1b1426588630242047420a81ed043e02e42548bd71a92063c0dd815319a916de31f80fb020216cc69082d115b915b631f80fb020216cc0008d55141e282c6ab8d210db248b41cf82d106aa085456e8c41076a1e8c07385b30b7a34cc26d86d90b6e1684365808d024215b40f68cf70c76203c33282ef1a9118fe00086a929160b4c07d810113a648b46918c210c7e132c07385b70d9602342b6811d024233ac05c80cf03da2ef48f98d1b031e05ac1a690ef196d18fe16980fb020218fc3548c21043e039c9cd46a981f60b4c16a8101157d18fe1cd80fb8c7e03ec080930d161518fe2d9863f01f604045b6463f81f6040416a8a3a81f704042d980fb1aaa040407d8c43261a0b5407d810115bd076e0a9816b041606048b5872b05221e1418740fb8202076c07d85b30b7a34cc26d85bb19ee4ad462045bb8d7a335411083bf068205ac31f40fb81f6076c08085b317ae33542dd838b1a0e06346a086bd26da0d0435445bb820203ec2d981db19aa2f5c0a9820b0d7a4db41a08d570db21874a2a8d4081f703ec0ed81010b66335207dc1db020216ec95a80fb0fa521fe14982911f1903ee1a985b30b7a2f5c6998add19ee054c26d816b01f60e2c68347d38b76076c08085b3256a0d4c5eb8d5719ee1d1e10585d782a61b6430e94fc8b77076c08085b3188107ce23493e883b71af40f9936d0bae1d1c2dd86bd296a076a2ebc6bd03e64db43a381f302021af4a5a936d0682300c5c285d7071630540c68c330d5305b487780b92519175e5c2820b1806054c3708c450c3a0946a2a8c3283e707cc95a82d5020216f4128838f0dc22b245518a9115c2136c31d858b20c109462d981f3256a527408086e105aa2a8c5488a530416054c12842ef897e47ca128c16b0c760604a7e87290c3a1e24570832307160b7455841f382024df20ccc211031a3fd48fa836e8327130423492cb0c2504062d985b70d9624c408080e7032607cc5b986e303322d3c586808d0ada048408e8b4103da087c05c834b15f22edc9b78b67095a47ca0f9c1930202039c49885b30b6e1b14365819903e63494967808d0d5249e4090811d03da087c05c8bdd0fee1eac39e87f11a9e11a48f98413095507ce0cc8193020224c42d986c50d9e1af4128808d01060224a14836303e63ebc98380e70a3614642db86d10d8a1b3c36585d70fa6045c0638ac7005e0bbc09f862d0c251f4e073851b0a321b14365811f0632087c1c883770d4209dc3e3c61308da00ba2ebc5b30002530c998831883e7146c3659153018e039c08f8fad056a07ca18cd3cb279109460cc8101126216dc36582510ada3e12128c1990326040407389310a3616cc3658363180a308c24a8c0d024204740f980cd018e09448a941998d7a0404111936d01ce24c428d85190b7616f436886c50d9e1b2c0cc838b063202340418089251a031c9aa8bab005e36643b3813f1c8e184c35186a108310c668fe810083331af49b6822301ce146c28c85b70b7647f4046808301120d7c0cc8fff260e4d04563928c8333146c28c819703360ad40cc802f260a0e620c9c10105a60c640c98b0f261a2d420c9c19306321b2c2db8931020216cc96786a906ba52dc9674193863204042de8193089247f40468c2e83271af4080936d063224c40c98746890b0a4c142900883271af49b68341017a1b9ca5a8485071e064c5c44485842e1b14625858b229e30f42349477097e129a1eec58b0dce32ec81a88050ca2175a18cc10107ba0c643e3835d05a652dc582431987ba1b9c169810101ce24c42d985bd042e1f1c18c85d508923d6c672808d069a4cbc090884903da087c40384e9095a47cc5dc43198f8e0f745948101054216f407b82d307ba1f1c18c80e709091f4610b907d10062114373948c8c83130ca5544858dce0d74320939b043e329410b8bad02a649fc0b68ce687bf200441c8803108a0f7a18cc21720fa)))) (q (q (ReplayFast.packedGroup 6 0x1dde25f93e88e6b12d4371814d052a4cd2331c6c50b6219842d6866324a919861d28231046625bc4cb866112f5198e1d28029005a26644b8897d04fe0bd4330c4b502d60384a68838683e70d0437182170d8a1b2c1ab89231812248425a925509d20bac40187ed108a2ffc34294a127ad076e2d781ad0d7a0e649b683410dc6085c0a994b9297612b425894e9128e251461f81f324a9062e0d686bd07320d949b683410dc6085c26a83a50b42062c4c5898719ba301425a94b509d252ec65588030ffe052c31d816b0f1a21144078657279e395433086630c361cd20c5c1ad0d7a0e649b683410dc6085c3628153297252ec62484ad122e52d46a8938303524fa497d930282ab06b4163810101f60004365815503160d041a98f63297e3d64448839907be49520c5c5b10dc6085c26a82c7000216840ed8a971eb222344488a8d1116223c25a925501c213a42f788030ffe21143ca93db15120f7c543863b03164cba1efc6bd0d960d5c17583bf03de0cea0edc6e3042e054ca5c94bb117622f425684b124aa2b6ca3b91f282ab1b8c10b8ae528e20d4ca5c410581f604140808c9902aa00044b085af0b5a257c2eb410582aa0e3c07d810502022e7400088f70b5e16b447a85d6820b055408080fb020a076c1a9834d1899076e1ef85af0b5a03ec0808155020a00041c581db1292252c2ebd4ef0a39076e37186c502a652ec25684b105ca53bc92a8951129a06340ed43df81f604040aa8105042e3164a478c6502a605ac0c087290f120e2c72a82dd18e1041600086bd020a4db4a5a834117e20f7c4a4894b29ed0f7e37186c502a652ec25684b129de0b9448e9254833306647f242e5879e0f34251895c83330a247fb4105820a0e3c000838b07ba166c99f8f690c5a3a24069802729b5041635e930b150231641ab80bf020a0efc0a6844b03da414c7878c8482ab03ec0cc82e502aa25844af8b9b0446539a0aac0fb0202066417286bd26da03dc1d785d706be0b643bb870f07be05543bacc5b17410f7e11183de82ab4db41a080f70c3a316c3718217171e18ec0b594fd0cae38e40aa884100f61e2402a93ce8baf03ec080819905ca175c000877487bf25244a583de8eeb1af4a5a82230d961dd43e994e7107708bc119833f019e53923e9c3cd0fa313343bfc0cf08351dd62d785ad11ee23d41cc86a98a3a4e5c94294e28baf00045ce94c307120f74244c0cf1ed10b9635e819926da0ebc08080fb09121aa410581ad068203dc08080fb00020e6416c87750246175c1b2820b0dc61dfc62e89491296313425a925502d613a4a5d85ef1006052c17294a28eff1b8c1058153297252ec4b6896b095a12c43e892548d53082c35e936d068252d43bf81ad0732000437186a912da25ac62e925502a652ec25684b10fa307cc64b46a9a9aa2f8a244c34119323284a768c588333040407d819906820d4c1a686bd077e08840f7800128e2313436594bf0676252ca7983988333040407d80010d8a16840cc84890fa216c4354895f12c232745cd8c8318c6495436c838909b618ec3208c6f18ae34fc64846a98b621f4c3548a848fa71b8c10b86c50fa622244438a73148a29d492a83f7071219043cc8a771fb629f23e9c6e309aa16c42d087d3071220ec31d885d18a6313ca8093f70ffd21760b5863b042e1874a28810b1c7120ee2d886c5129a253c62f8c4d24aa112c3209453095e31823e9cb8f172a53645c647d199322e746508c6509aa085c3718389074618ec638866728e218fe1fb881089130664000863f041612242ebcc9d18c6175c62b475b8c7605aca62448989122a14a6a8a72891316c424486a99912112ca0a44898dc616c410585a129aa12d462689491296314c27492550896036c401848922a21d6c72841998d7a1aa40cc87d104420efc1ab8bef042e000435e87d104420e241df83571eb22fd4362861d0fa622244438a7724aa199c3208a19095e29f23e9c5b10d8a247c48e8be924aa112c3209453095e2fb23e8c0010d7a1b2c47b88f516f249541ab83bf03de52c41cc46a9841618fc354877f993a315c36c861d02a6515464546a9841606b400086bd0d961aa41ab83bf297e07bc1cc833b06ee0bac74492550052034c7d646a98dc63d64a5c8bf48c7f326465094d528e106665ce930b04420d5c1df410181f606642e0916501f6066416482d30c7e2e4c080821f05a60b244aa895329cd18fe16982c901f6066463f8c7b18a20b4c16486e1042e054c8dc8c768333066407d810105921af49b6838f06820e2c31f8bf3017a2e7c63994b5031a319c0edc2dd03b518fe0cc80fb020218fc35e94b526da0d041c7822305921aa45cd8b8d171e43b4a288075089204840748b948d531af4a5a82c90dc20e2c9b6834104460b543548c4d18ae313c0b590ed00ea474c2588c55129625249b683410fa24bb42248c528d531af4a5a82c907164db41a086a918de318c870818d03b51aa60a986bd296a1b849b68341059240e4a5d84b118c2253c4a692ed27f918fe35e80fb059204040cc838f0dc24db41a08bef26f62de410b815323722faa0ccc0fb02020b2435e85a103322fcc96b8c9b26da02f4a5a8c670682328c31f94ed173d18fe36d838918e6199c2dbc7d7191d15b687d828521550f762bd827c833300042e094c301f6040416482d30332) (ReplayFast.packedGroup 6 0x49543208abd0cca12bc50c861d15150ac610b86d9058a0b1c25a84e90ffe20043ca883927b61cd455582ef15790a96a20823d00021b14152888914f2221c542925514fe0d548dd936f148a12bc3208a7c854b0b4463d823d05a2320436c94410b6231d4109950110062004405884510721eb49ee835329be4bda0edc0fb03b64acca2042518a4a517a11ec23d15060b4463f423d858e0b1456141db820203ec0c98f8f03b607ce000896712d253da0edc00103260b1c45b80fb02023e3c45c94f68327076c07d811903261af49b6822302aa18fc00086bd296a24e449d94f683b704640c986bd0446055407d800103b607cca5a85ba83e7248c49094f683b703ec08c81930d7a4db41118155020a18fc1c583dd0d7a4db41a0838f000252d40ed88f111e653da0edc6e30d8a054ca5d84ad0962076c13694ef03e60f3c1e684a3126d07ce7449255005605947f2859b052640220edc927125253da0c9c1550b62046408282c701f6064c56484db01c22a441c782c714a6082c53583a506a6054c1c583dd156209b40c681db06ae2a8c0b582dd03d61e741b741dba00e4d1c7d6419382aa16c408c838f0cf6041416380fb0b42135410b86e30326076c1c58a471ec6222c4478a8d15122a1c136818d02d607ca0edc5b1071e0b1c35e85a10d960e2c0ed83bf03de0cec19e8a8d148e2a2416d823b01c209b40c682b123fe0dba0edc3571eb1064e0aa8119071e041416380010326076c43d887d29ed076e1a982c704a2224c44a94f6832716bc2d6838f058e000436886c50d9e1af4365819306ae0efc0f681ef06760cf430881db10fa473c303933e83b70d4c37186d10d8a1b3c3658153297612b425884a7115a53bc8e741938b5e16b444088850bad055608c838f020a0b1c08080fb00021af40aa936d06820e2c0c98c4117ae335468394b504da063467b82dd24764f541b7419387161af49b68341071e19ec1d286c50b421b2c26a82170dc6076c5d4898b180a26344c48987196252d4136818d195618ec0b581f3198235b4316823d0326333a11ec4d5251e23720f9c63b074a03847a287711092204c158932f0cae19a4335823d0a46437a0edc6e3042e13541c586bd26da0d041c783a50b42076c1af81f30c760fdc3cc880309d212b41288bb504da0b7469f923b06de2f4c3c881890fde46ac22d93d7179d094610b86e307ee200c27484ad0ec605ac31d84d5074a054c12881810c2a1ca443187890b0a4f3c91d82a3054a0c0c39981b3053907ce5d78153011a4cb467941db842e135435e936d0682088ca5a8b87182e054c0c68c3502da0604a7090ee82ab4aa4371838f14aa082c98586bd0d9651c41a98153297612b4258843715ae0d5c1df81ed03de0e2c8d591e5067504660aa80fb020a04640ed86bd26da088c0f9863f86be16ee0468d8286231994259818f0e7d09460a9820b0cae4b4c424884303c21cf43c281bb05220c520f9c6bd26da0d0411194b5127224eca738c450db2300c30e8b850416054c12841db858e29ac2d88ac909b6000445888af24aa2b8436c85a115220d4c30e818b154618ec0ed906107120a4c55882dd27ee1e0c18841db952218741a986d914a6082c0a99455159d062e35e835707be07ca0aac119020203ec35e92a91882088c9b694b5068233dc66a81550b76136ca668d3282ab04046ab861d0db22f5c105875a82330464082810101f61af40aa85ad0b6216bc0c5936d03b60e6431f8c5b06bd18fe07d8101020a04640aa85ad0b6216bc0c581db0732088c35e94b50c7e25144a394e68c7f1af4a5a82230c7e248c49094e68c7f1af49b68341296a088c10b86c50d96122425684af1076539c1e78e4f126d076e07d810102aa16b42d885af03161af49b6800103b653a41af44898c3a1b8ca2441db8d7a0e2411185af0b5a52d447888f30d51062e37184d5058e000436286bd0b42062c0f9834103b60d5c2448a59117622f454b8ab71552147431d8d3f0c822b6a244c6e3042e135416383a50912291c5448a87151a223444886670c7605ac070851d102607ac3208195151d1226371821709aa0b1c1d2861d09125124371821709aa12b425786630c760fdc4088667112e226431f8aae8cc7224c44a8aa10c7f52ac28e448994962924333863b0c7d076e10b82c71de23d6430e81da83e70efc110839883b7290c440888514c214743338641143212bc534418b8dc6085c26a82c7074a16841c4887b14b2291c521887d149e14741a980e107be292431d816b07ee200c408873309d219940c484ad23e629420aac6e309aa1af42d0815503160e241ee8001298612220c5d36d06821b8c10b84d5074a2f7c5d48b870c3a52d45d7863b02d60fdca7e86571c721d8c4018811108201d4274867f0f1204749e7923b01720a8c180829c82ab0b1c1d286bd0b4251c452a8ae526160d4c1108389077e2acc1ab866726524c745524119835a1b8c08283a5020203ec00086bd02aa088c9b683410732062c2d685b103b607cc1af86630a3204646628caf01c205ac3308cd305df06a417746618962063c8d941198d8a1b8c0d683990cc2085c25a84e910062004396878d240220e439a81190312066c0d09027010e02e47244119842e1b1408c87d3070d046636886cf04fe02a407182070232059c03a81848fa70b6c8f4923b194e)) (q (ReplayFast.packedGroup 6 0xde417841198af609fa082c0b1040d03ee91e825c804703ec0118105023205566718b0c8233008c07d81050d7a062c862936d0682088c0aa94b502320e2c0c9838f15d62c845898b17031a2c5416e83a10422023409080d50e722c720c9d0c5071e0b245a08b3515f22d1416e826d031a0dbc3cc878d270a2d820aacb7305922c9208cc6bd0316008c07d8105218a52d42d08119071205545918b13164e2c8458b8b150dc218742c584d5153105561d282c916822cd45b68b75168a18ec16e84d50dc609b433383708233000408294c30d7a062c01180fb218a4db41a081190326144c2bd863102aa174c164856d16261874593411982322c8c5898b27164228345754119859204620c9c001020a530c0c5802301f64314111939727ca05541648b212622112458d41558d7a062c01180fb020a43149b6834102332cd45b68b7529aa2be2082c0230b762c2c0c5802301f616ec9e382230b5e4a1458786bd26da0d041af81192566041208cc2230d960e240678611099a047c97381ff05ee0cfa082cae916025354588410183da4d8a011c023020203ec08281932139041608c8023020a0b14080818b02aa0e3c4eb89d50cb905560118105058a040407d81551a4a51a48b28bbf1a42082c0a986e3297612b42588d1d1a3205b40c087290fd20e449eb845b27d1055608c8023020a04040c586bd044652d40aa838b17ba33ec68580bd041605ac136818d05ba0dbc3ce93111e8a34e208cc11901f6008c84e81010327064c6234119804604141628101031603ec08c89d513ae51a48b2865d1a4e34945df94d51a410466011810103161af42d0936d296a0d042eb8389023235546ad8cfb1a1602f436e86670fae351a2ebc6bd03164db41a080230202064c6ad8bdd017a53b46aa40238316008c2eb821f0c7e250c4a094e68c7f175c62d818a8c23087c28c851b29cd175e011818b01f6000435e85bb2752250c4a0936d24aa0d04a778b89017a054c6258c43096a03f461b45bb8b624ff40c541f3805a00ac98292548047062c0118193020a0b1400081f30b624ff20f9cecb125a53da043c35317f5008e08282c5031607cc0c9802313be277432e8bc28047062c0008105058a07cc0c980870b76008c10f82c51d9624b4a7340238316064c362821f019e008c767811f01c63afc9c983cd083516ee0c58001020a0b140f98193099a021a1efc47b08e23932043c6c516fa24044819255177a2e8c10b890312020d4c24484ad095e021c5dd42e583f20e1a0f9c11910c1021e8f99383010d076e1188233139a4ccc4d741058316076c07d810103e62e7464f810518b642720f9c1db020203ec0f98ca1041625944b18c9f03161b142658105193231f484e86e306aa0ed49b787a709621fb4649938305ca46ac043c1ed03f2068c043812085cb116c9eb8c8c83e7040407d81db193e041464c8c7d06aa46ea0edc0fb05ca07cc172818b03b603ec651896712d2088c1ef94e7173d0f7e35e936d193612d41a080bd02a603f464742e58326076e959818b01f6076c9d482e518b62e7a172cca318fe326ca7d91ba856307bca7241db8316076c07d82e505621dd4a1242e5831603ec5cd8c5b27750ac60ed818b01f60004362821705620d549e9936f0f4612b425782e50b7649541ef82ef0cba2e622ddc8f50b6f316c48e43df8d8a4dbc25784ad05ca146c32e84d50db216845c893f70c722e5a158c95312aa19745c941db81f6076c1058c7b193a0d549e987a70f461e1c3ca800112be258492a820b18ae054c30e8311062a324414282ef132631ba0edc18b01f6000436281db284a25b4640896b24aa0d549b784ad0962023464b8007023a11a420a84a283b71b8c10581ad000212d42748801101620e43d6873527a631e44a9895524aa0bbc1cb418b8002076c15882c7059221dc43c8a3d24aa53bc15881db058e0b2451e800110ee21e492a8a29147e03ec1528a410316289c1ef8a3a8317290436c85b1146a136c1d285a1071228c4516818b0cce09b4517863b28d50f7e0ed82b1058e28fc36c82c9147a000443b887924aa28a407d82a50b5a28c41ef8a2d1ec653522d6c4b527b616b43ce82950e7a471a158c0fb03b62c945908001118a231c51582d51646495457f82a529de1b8c46288c724aa168459382b115d608841c48f11162e2c4c0c583410cce2c543eb8b1c856316c458d844b01b6231446392550d8a168405f8cbb0ffe20043e79201086a1fc481383f3163e062423484aa854b4b6416382d1163108f69ce872883b700040ed80fb047a064c15282c7116e04047c788b924aa2b9ca3185a115be1b741588a5704420e247888ab5017a062c1a0866715a62a9a158c1db01f608f40c982a5058e2b9c0808f8f058e2b7c25a80010dba343c45b88b924aa16c456580e109b60e94a3182b1000e16142d68ab507be0bbc55393a502d6063c99a88390e8516b69ed8437a3224fc2158c001058e2b7c68788b71172495465d87ff0f2a4f6c55a82ef017a2b648408295229d0a9607d810103b608f40c98f8f28c62a0c07d800112ce25a492a8ca30b42326c36e82a5173e08841c48f1118e602f40c583410cce16dc63342a58b62321c2258213017e420405e423d847a0a9416382c5157e000416382c5113a51044509255158a085c1588a4d0d8a000444e94411142) (q (ReplayFast.packedGroup 6 0xa042508ddc9867135c26c84d51a79307626d84d50a3e0f443d987db08a2175470648678fca219a5cfc30d15a5219e7128b9f0baa3a5a3f2c4d709b2135435a84031a791ad626d84d909aa34aa356cc1b0a3e1ab435a803f18ae11c471646b59836147c35a84610fca1edc1e846b58d5a367c20b8c1b0176136c26a86b5238a1ecc3ed84510b9a11c479b46b58a3e136c26a83d10f661f6c22885cd1e6e11d46fe46ad817614dc3568b9f0baa105c6d446ad8a3e01141ec8c1d0f6204243de81e908223a5a0f4c4db09ae30ca05dc0bb03d11286186932283d3147c6c68c5502163aa20efc4db09ae128479188530f621ef462683fb1e82026420b8dc88177306c28f80bb09b613541e887b30fb611442e98ea8817738d460e8b9f1c6a36543d887bb0e4e1ef403a80bb1bee147c0228c5708ea3cca05dc6b509b6135c0ef81e90d5a0b542ec88330e3a043c433828b0176202473d83fb1d8e0ddc91a8f2298af0f6494a846189ae13642f9846098ab136c26a845318a7180c1e84c4f815600ba626c4db09ae159c1fc4c3789b61364a114c3381320fea60dcc1b1e1130c62e68450985304ec0174c1d89b613546ca860308a5306e75a8e3f09b613546ca8b9f0f661f6c16a8452973f136c26a8b9e87ff159c1ff4c138a8201543d8945d23424e32604c44f089a32fa5f5c3dd288a1d725f4c6330d960c9411d82c0979f0b4459f4bc39f460a441428fb4977f45e412e4bbb97760c341819020977b0dfc9c34bbb9fda0c1483c4ba38b6646c45d182bc9773183c1794bb18a0a191a306c2bd235a03bc12d46098c1a182436a4ba381d60a025cfcd9508a2180e3ee87b48c03180c30086d4973b08349bc47c38ce6532232dc671070d17ee0b0816324b9171e070929689231bac10e83b90f4e211431c865b0f56201c276816d173a0d5431c86eb043a13541cf84490baa171c2fb83b90f4e1e8c39687ed101e368c5ca93d70bf6124409580570f852e761aa86eb043a4ee49df85d526c12e6e2d2844d0bb92e6610c92c102252e5e16b895c972b05b48ad4b938dce086c22784ec972341ec8284b8f869e34b252dca5b17e229b41658c22970315d42074b7f8aa21b5252dcb7f05ae0b3452d4b7f97ce0b3c5314b7da5d200bc92e806705812dee11782c296c3086441a4b45879a108259fc219076d2c9e2cf842096472c8c65c82d515152c8e169946c96431404285859e963f11349f94b1d841a02fc0e14b1b8dbe3b849d94b178ae6167a156c3630671078e162826d0dd2169c58b82ad03ba078c9d04b178ed648143cb87a306ea07649664b159df64c4c3ea877082ef05dc0074ac387962b0a583c2b514e52bfe62284b317092bbe7e2828b21a10cc609e833095d708747144ae985924a82555cf6915552a9e2bd8aa694f314cc53c4a0d8b0a2832441c2131105198e370866295c70d3491d4ad98af646f256bc0391ce12b4e01b883e899319bc2644acb8aaa417a564ca0125f910b626d842c931f28044c74ac38a9a147255dd1191f720a5c8324ab78dc613a255ac58f23960f42557d1171baa4192555d18b1532434c1458fc6953f2a7c5558fdd0516427a556d235083529ce0338a7295572a7c8794aa98dce4a7c2ee4aa78a9e4af254fca9f051a4bca54fcf9b051e415a54ed08f1faa0a2c8734a99a3160a348694835a59a20d44a24a89814650e2541cf931fce06e48384a8180c2498253ec52f215129ee298914694f314ac29290a694eb149c296853322dd29ce2a7825894d3486429885332255299e2f9862894cb1f241fe4a579f023d7c1468f7094a344ec14690ce949b01545224119856a0462522c03723be08e251bc43923f51cfe119873e8df304ac37c4a31808648ba517c0411ead2836295917293d700e473f931f107d269ea4082931fba0a44a40498ba0da0a5c7e04987a1aa0a3483b4979a0e64344146914292cb432c146906692c341a414690cc922f481477d4783922e0d543c148c7843a085447046d38da6231c1aa8b3e92bb1ba41dc43218c760c824a7c1291bfd251637485dc92631b9c4c8492d843a336a494c0c71f51247ea07868c922f2ec41a48afa91e304ec30948c78da633e244fc53509351e7e37192530d090e861d0863b068e0b7441287930f3e226e72a81e106e502861a9863902da0282121c061048510ee0b6843b2779223e2588ada91171b6490b478f86a6535221bc43713251dbe3b7878e911309a419682648f03187436c821906a221543c093bc910708541058a4c90bb0874276473f8e7e00ba32ec6d10d9e1974936825c88631b8c31c84309087210c42e8ac306a628ca42ec34f06a228fa421c0bd15160d54516483b907650bc1aa834d153520ee5618a3f06922a9a3f7c6dd1ca11f4e105815327811f1e1df81ef067904ce2fa81328f072bc41a58aee8eeb06349a447638da21b3c365833f040e1cfc9ac475b896a4d9239fc6d10d9e04f47b747398676097c19f4735842e38e2399c15329751aa62a683ec8cd703a422046638dc61b94690465d80de03ea320ce4322a518fe31f917d017a0d54465463f92f2276c1a988d48c2307bca7545d782da34c22ddc52b28bd0dc636286cb0a321f1a07dc6d10d8a1b3c35e80fa814f1b4436780a5814e0294103404f8da21b3c15a82b7009d064e36886cf07ba510c8e6418b8282) (ReplayFast.packedGroup 6 0x12a20eec0e727362c3a0e0cb77037a0eb447588e903ba28fc0738223058246b40e086670cca2d1c5b4827709ba06a4103806f023e0484023802f027e1dda0e0c0bd04462ddc5b78435105606f407391ad04d60b0411d86dd075a23ac47484b50d1a215c42d8859023e04843c6873d0eca02e4729804700ce409c3f881c1053a00bc0f08b6906020c1c18f876723362d0a415c86515f510d62c2858b276e2dca0eec2d516e61bc42f581bd96de06f45bb80230b662dcc2de8b5d08921b9c36285a1189e2d445e5858b106620ac40387d5107232ec6848afb16d20e245a393f1095a4b6c1f9843503ba2642629c58b155106f60de8afb00460e3c6278b50837b008c2d98b730b7a2d7422486e70d8a1af42d088eb11d208440de84ad27de1a9c2c28990837b084401185b316e616f45ae84490dce168447588e9155213ac3ff880110161e5490087ad16aa2d441c58b47017a471c0c6828f052e06f41b7830509964fbc8524c4f96de16f45ae85b316e611246c993950f5631364038ff4986f091c1b14c29809230a23a0c3a302d61d02619c6df031e12cc6f04b1f81b62c7a3f9c3630679127e27587f3093d307616380d90221306e1829076972f1bc49b64b6b84f609f40128b6a84a30154128410584f602b40824b7b8dce2e4c227918c96d7142c28982f729e12d2e0c1821526c12cf63658a7306792a06857820694fb106c5c0842294cb2eec8a683012065226e2928a7c8f9b109c3e6486784622dea3f2ce8d0fca3c044339411052a36d2433c7e51e023a341448e6890ab009400a81648fcb3a34a0e8e69050a38623eec215043228ea3ecc3d124ce35ba1f0c3e11c6108ae11580970de91f2e1148a8087c30f843ee87d90f96362c77c85330d9e081426f939f1d4a0b0492f8f1500ae517c0858f288f971f2c3f28f15001e3ca45b585390a1a3be4299804525be1ecc37d855b0b9a489479e47e58f9605dc00780531df214cc6ca87b10f66468437d81870ab60b2475247cb8f961f6673b82851d491f365328d948f971f2c1f0c3e11b8d1f2e0548ef90f963b141bb86550fb91f2e3ec8f3f0f961f343ee830d1cde19523eccf3f0fb2003a3efc5311e6a299a3ecc05b1b8e1f643eecf3d05263a923ecc0a900a619541bb8ef91e523b14022830302be3a923e5c12b02521f2a3e6c5f50be61f2e7628f611e611f0636f835110aa1e9c9e887a48f7f1b7466346b58be6119a356cb0d170e054c602461b8cce0b741a3861b0c762104a2346738de2179230dc7890f2a226a270c4b50422286225ccb9323e22e5a25bc1ef077d08f611e8180881b49542f541a3834e068a001c4d909aa136c0018d2a87f3011c627434b87f20d541a58b3c87f32d2c1a68ce8800712dc26a84d913e227cc26b8d3d00060fe43e18403083214d46b6913708190fe626b84d509b234f420184d709aa136469e83e907f1103622b851d081a12a225bc4d909aa135c25f8d3c88d3100c20c4461879a11820d1c1a3005d1186202851c87f310fc22086c526ed077e0d493148007136c26c84d5000634aa05dc4c11bb5000e61980030fca136426a89f313e23514260937525d9000e3f280bb0006306c26d84d709b213544f98d3d1a5627c46a1861b03be1b146b6846907f212ac0fc844083bf136426a89f109b634ac26b8d3d13e61f9405d800318361d7421f81f907d20fe40ef86b508d212a42b9851c83bf02ec60d83ef07f23bf40ef8d8c88af19cc33b851c88a716c43ae44018dda46d21fdc0e908890fe61f78d8d1dfa3ccc01c852f18ad07a637685e88177306c0f480bb0a460fea0f4cc1b03d2148c78183d10f621f8c2308f37186611c435a41e983d2114c20a841700060fe477b8eeb09b6135c26a8c4d1cd610043e687cb0ff61f6c25b84510cf637021fcc4151dd6136c26b84d50ac60fe460e87ca88a7105420b8c1b0a46000c26d84d709aa0f443d887bb0f6e1ecc37b87e30eaa1fec3ed8c3708c211442e084531e423c3425b867b0b3e1f041f78d87173e3892229c4db09aa306c29183d10f661f6c22885c10f6e1fec3d887bd0006135c1fc84010ac631342cf8e750cf612da0f4c457097236dc77581e90f961efc3ed84531afa0fbc35644b988ae306c29183d10f621bdc61b84b90fba0f443d987db0f621ef41f78c52897336ec2708f0c88af306c29184db09aa115c1e887b10f661bdc3ed8c3708a2175474984db09aa306c29183d10f661f6c22885d51b52136c26a852307a21ecc3ed84510baa315408383ef1ae5115e60d841109ae13546db8ef708ae3b941f78d7d08a61f643ef87e30ff6118425c88671de5314e22981e91b0d114e26d84d508a5313626d84d709b22b1c75d85e1088634a2229c10708a51f7626d84d50f661f6c22885d51b51138601f84e103d11f062ba8f1f08ea37c222bcc370f821f7474784db09aa175408484568803136c26b80a30ade1002618c4f30b1d000e0018efd000602ea60ec7db08a2175474740bb8fca02ea433c1b908ea37aa05dce1b1dd602ec74746ad986e3b9205dc4db09ae13542ea84510fb21f843de881f07f213cc6c04003983602ec356800287f7314c1fd46b58832100c35a43fb89b6135461840038a3e136c26b84d507a21ec43d987bd0fb6114443385d507e60fec00180910146307428f8c571d42140c23a8c330bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c3338c8c912b222c4ed86d9095601dc4aa83a5079a0f3c26a8211096a13a43ff880710264fdc646488b80ee25541e583cd0b4216a421f89c688bf0f2c1e68c88841308444458801107212d436e83cd029a02e420e8585266901de03b845f11620e6c44a94b7112a039c1049336912b00b400d81650732082495f928d0172111c95885070a2a167c28c8631079e0f340ef8c99117a225447988d911fa284c5db8a0291fb23f41e583cd13ce285c30e91a891fb053449b48bd944626345078a1f11ce1e3c489489598be502c99183771fdd082694680e70446006c36783ad073222542f38377009e0ad42d983cf079a077c22382090d7a4db428394c30172059c1a085070a320f3431888f3083212b464c88bd11b326045db8984917b37e47c188e711b21124471489584461af49b683410b66141ca6186cf079a039c1d6850f057623f405c88bd2092081c0c488f3083212b464c8cff130a238c44a90ee917b088c35e936d01ce22f247ec5b30a0e530c55548b188be01dc45880bb071600a428a8281257e1b3c0738bab0dde4db411183ad005a143c0d58207209222f612f81209163323c22f890313a612c41088885088e271c03b88ad8b0a0f2c2cd89d70b4a1124554893f113302341f84885879a01e222fc43500ef01dc22f8899115a13344428b511226111c483844d11f612b40148515003622c448d838b0d4a0a040698aaa9163243c48a834728a522b644c807708be22b445848b5865e096a458c8cf256a230a456c8ad11624ad41c788f291630e3c47e48ad910a111c28c8507115a22d431888b10c3a22f495a88fd133e00a428a83cb079a07541c48281178646a245ec353042612b4244893a916b250c95a89aa915b25c495a8922913301dc44c88ac916326b495a8946915b2d440d680290036034c28385150b3e0f3420e48a59332260436d858b03851cee39d87f09133132c22f489582da27ca442c8b1110a2d4445a4885910a21f41088447114a12b4373844909d6200441c88bd11320f3c1e681df115a342444a48bd8dce12b444a858b27e1225626588bc910b221445c838f071222f444a88990c362242442d2b51109117e03b845f071e2c9a64ccc9914261b9c50f4c998dc21b8c5074b27879e1464283863109062d442838515079a2c9a64bc21b12612c9e0e88b269927429483f82ff2115322e8819141060641c259bc3cd079e376a598d0c71f6e0a2c83149cb899a240a2efc4cb13bd12ae31c89ca80ef01dc4508447138e0f344e9844b0bbe12ac20c48d583a2120a255c21b0b0a166c4ef86dd11aa200441c84ab1206280468189ce895712d425548d599764f8464548739402273a2efc447138e228403b89d30896086c25685df0b0a166c4ef86dd09d6200441c84ab1206131c99a89ce8957086c36e84eb100248041e683cf173a2c744ff8189139e197c25545df899a00a400d83cd01a6107222fc02900360f34069841a80ef275c45082d500ed01e6265841880ef275c22389c71142324c4ed89d30dce086c2d2844d079a2354a18807700f21ffc402899120761f3c38d882f0b0a159c59b934f0bbe02e404c853f0a42108446a89db13a621cc1e089cb0c7a12fc4e7845f1661324e45089d7088e271c4e9844d01b6086c089871b100a2e4a647c9cf01770f341e780ba888f16f42234c8d936219940ef89ce9917273c5008902888f0f2c1e680f3088d32161368c84991316c421f4a01833e2802643c8a1058e2552642d34f26323bea610cc2114d531be29a8c6e8c07180c22a4c83842212c47b949ff896a08444ff4c818166103a3b3cbbb0ecd31f629a859e8ae715c42b986d498eb31d484e4c7b82d60d349df4c2185a2308263cc92b11020b2c48e4c77814a51f263ad1af00462992639c4cd083531be916851d0aee46b2062d33d043e081c08f80c5233510de36e84b5086d31b6256841a98d7140c70a4c69977a0ef436a4c67871248d4a134c63985a112c6204c618d46108a5a0d40b2646317a1a1cb4106860d241a28cb894f30c1c9914a7594ea29e484a85212125317e62f85d52895317e8b485d322dd3176844829322bd316e72980fe86872cd41a18b4e98b310141f64b4199562d041a78cec98af160420c4c55850a43e2627c3ed0a16103a5f5c2c123622f2e00094c296c715dc5b14b9b807e2dde29285411cc52dce35d86cb0bd52d8e32a827d015a0b025aec04324e92d463789288968f1bc45a1c0230bd52bee0b6916d17292a7e2d886a894cb039c1604a3f81d2114a432c577158d216e37691da90574424180901c8eef2f3473f476794ca425a3b2c7e308cd1a360b5945915c5070e25981c2853b034c54f40ed84f603b45f5423f85060ea41d3941a83bb048c11485f502521d2437a823f0c9107063d587d5089a169406d92dd01b611343d587a90e3a20bc08892c7173506f60ee8b730d1a1d940de80e7235a09ac160823b03822c3c1238b43053a0e3c9b6838b15f602f41a08b47031a0b741b787990f1a4f7c5b1429d83ba0a745b9476583ba2dcc0e086ef05391a3616a8a3e83bb06f49a581c183822d440ee82d1147d07760ee8afb086b039c18fc21f2995077618f81dd16e50c7e0e0829d85a62d420eec1dd16ee07045a88b6f096a364c36e8b0f011a047405c829d16d2537c0e1429d83da001c8cc8417082a) (ReplayFast.packedGroup 6 0x59445f84830c2a238c59b88df0dc62374258880329fe211403c86850dde0d1c46188cf296a22620c0c4cb005105a6014816900f21b941a985d70c7205b410a86e506a60f3c1da8d650f4e1eac0a48845100e195c30a8483095a133c92d890e82d300a41c7816d06a618e4014802d003605940b483f70302082c487418186a605b400d802d02ca0f3c0c087290e561cc43f4878510924f5c5ca84cb09061854a2a86590dc2117c18a8237046a0c4c1e6945b102e207c3f187b9013e0f64816445f8a7e40bc7f98525008a398a1fbc3cf0dc6085c96981810c2a1cb42418803095a2ada0b4c01b005a05940148153121e085c371815307ee05a443e43f7875e01dc47b867b07ee13ac48943f78efe241c2d483cd059211244c88585115a10620b4c15302d218f4227844b127e244a0b4c3af00ee054c47b80d9074a05b41a984d9079e05a42418b370c2a242c3428849100e07ac2498ab682d3054c33d88ac805305a44cc8a2511de0d4c46c85190a0e18c41e7802900f21b9410a83b51aca1eac0a48807090612b492d8a168053141c0b48999144a23bc1a985190c6200b41e7845f0ada0d5c4d682f50052120c25684e1142e1b8c55b83f7100513fe7f290050606402a014c0290a2a0ebc03b827f12da006c4cc802d02ca24dc50381d309fe09b41c489c289ff0f341e784ff0bd218d424785d88c6b43d418190da8bd343c418190d68bb3437418190f689ff0f341e7905920aa11f427f456d82d2251a27fc48f20b5138610b8a1688bf00a428a83af00ee09fc00d816913322894477835308be1bc4788936d0442034c255cfad133d117e0148515075e01dc13f896d0a0e288c2cf82c905cf4324832828d2231082610d8b7a83c3117c50f4169841201e431f8169017a232c10a93d30f56201c4c2925b095e46ec4c0893711f505a610480790dbe18fc28385190c6205a447593b30f56201c0f08915126e284c50184af24b50786016801b079e06b481e8165126905a60b481e1288e212c3d687f711c5078628c85070a2a143c31c88da82d3187436f83c1079e4ecc10a8de50f4e1e8c3e086af0c6a18dc31d872d0f0e1e542c48a0d163612b424181491b460c5418981e102d2089c14684ff06ea1df4173420991aa12ac1a085d90412284c05e94ed1229082628c85070c620f3c00d802d11aa059424184bf09c223ec4c082091309138636c84ab068214642838631079e006c01688d502ca120c256861d0ada16143478857108a511c35784e1123515b628388d50956146431880290a2a0ebc03b827f077a15b432685e90046261a2b6c56d228d176646a88eb119622fca6a88e2895714642838631079e006c01688d502ca120c25680290a2a0ebc03b827f079a0e640ef84ab0b3e19342ec88eb119618748b39041060e42aa2ecc9030a32141c31885d911e519362c588bc8bb3247c1cf894b131a23ec4c082c90b4e082c26b8665266a229442888590172203c4178a9d0c9a176248fc35326a123ce48180bd122a280c50f820b02a619940c7858b123d12ae46a802900361bc49b680d3079e0f341cc81df0a32141c318802d02ca120c2568515075e01dc13f88f3124612ac45f88df11c6226643c80bf029912ae25583530c3a2262491c9151406284c45c80bf09cf1b745db44ab930a23ec27384aa91e7248c479894312761e3c461499fa19241941458fb892eb0f34a4d49718b3e2aaa46ac5190a0e18c446a83cd18e523561e781d511a9255625a924a927f117c48349378986280248dc63913e5240e36d86d9143d23f6266848291b305b44fc44e189c2286410b88be91630e3c03c48ad899a132c48d48a180ee256244cd09121d20a2c7eb439f873e0e9403b894a912b07f436a4395808a14cc1ca488b8eaa36b21cac395013d22168d082428f93109c7a387c91b6121ce5ab83d09027036c409897d088e252a409c0d901c222443bf897c8eeb47541ec42438a96090a273c45f079625f42258899112112ae4cc820b09ce200490083af00ee00a428a83cd079e12ac0ef898104fe1fc48a785df852a02e4272c585153112ae4ba86dd0416139c40088390ffe1e543ba93f1051e264a03cc9d30bbe12ac4ef83cd0efe271c27287d11206084403c47d1817600a426880cf14f9139625589df0052177c3bf80bb139e274c25684b109ca29f203cc8ad00f11dfe1e583cd0cd5177e4e984ab13be204c59b89cf0bbe02e403b877f22f6275c4aa88a101b2086c3e88d63022212c438a8903240a487c13688729027177c05c877f13ae228403b8955095a358c4e945df93a6177c4094873871a26c2409c8a10fa2086c03b89550efe275c2d3917b168a161449845df8956177a3bfc4ab13be13ae2cd8884895712ac27589d3112a240c25684af10e512ae255858513a60f343e888a10efe10723e8c44f0896275c22f89c689d7225448184cd095616144e986dd00ee25545a280b90efe228406c821b09d6201438d8c8702211dfe44a84e5819e240a255c9d3112a240c458807712aa0e94445877f11b228044e784af09ca12ac4ed44e58dba1354409880709c91dfe3bf89d713a6225448183cd08be271c22587d111411dfe3bf88d9912a272a3bfc9d3112a240c50089cf095e236444a8903079a1dfa46cc07712aa169c2e088a122f6086c2278aa8912b22544e948b1879a)) (q (ReplayFast.packedGroup 6 0x8c444e821d05a6433c836828d1069050e0148233045e08c4974920905761b2c36281f927160e1c0a1893d124e24941728920828700a418e81c125d21b2c9c58231045e0aec0f886bd2412050c4d2899b0dce0efc1a088cd135225bc16b89a12862200c422868502da0c1401642d784660b5a0a1c029063a070411992e90d8a08c411782bb03f20e1c904814313aa26bc1728976828708cc97486c5046208bc15d81f9070e07c435e9209077e0d0418d88c9017a21a40a1431b84660c6c50d82e513790c6e119945111ca2344172c2dd05af0b5488041c1863a086c07b84d500520ec411782310dd60b941b382d7079e4e540e092e905761b2c2d080d527160c6c4ce4367896e4ba4365938b134a33441a488e485cb00a418e8367046608bc11892e924120aec36282e513750da61d8822f046248244f443678dd6086c1d882d7255a4e540e089b3047a278c25884af120a0e344f741c1895a0b5c0e0431d80520ec44f284b71416169426d8233045e08c4a4592e9057622bc20086cb0d8a03540fc938b070e268c4dc83a311c228444c182130dc20e8416e90d906da1a3218dc3a3046608bc11882d70dd2086488090cf21720d9c1b4831b063a491225bc22f046248221dad3f11d4e0ed2249c65b0721117e36f8bce880300a41d88401079b0f34457440180520ec41fbc44f089a27921e7cf25255a0f3622488a2879708cc1188e94876b22ac11e8896876303cc2de8866841f16145554029876223d41e78029041e124c1e5895312be492c66d84ad0962256c20d84230806166c4ab844912c50ec64af83f712c600a44a483cd0796254c24983cf07621ea441787a30f2a0e344a8820f076a161434a840112ae32b4964895b110e19b40ca844f06ea111e7e0828b20d910062d2844912890fde01484d1041e166c21143cf8052083c1e5895304620b4c7b4859b12c500a61e5895300520f3c16885b7110d0f3e1e583cf12b608f41c943cf92d60fdc4b583cb12a6124c75385850b16258c1e7935d1d7d0f3e1e586b91d7d00a64af83cb12a623d44b58397047a256c25983b50b0a00a21dac20f04622aaa107c4930796254c4af86eb041e48043d283cf0769083e107895f11ea02e41e58446841f257c1e58953019e221c168849308be25241e683b10f561c74403820f01724d3c4ab84011726258a22fc3cb12a6033c44382d103aa083c05c849312d6117c36f8bcf0f561c744af934f08d2255a249c3cb12a60854462445f92d6256c107845f0b16001c4b1445f8796254c36f80b9038623d4067888705a23a9c1fbc4af12bd083e05c83cb12a616141fb896b0dbe117c47a8397041e08f40e1895a88bf0f2c4a983f70b0a033c443895f04320b444b583cb12a60e4c75f823d0cbe256c25785a287ef08cc350859b12c6117c47a81d107ee37e44a4445f8796254c2cd8963017206b45aa87ab0e7a257c223c7f112b608f41c84431860206ea1fbc0cf110e113c4af43cf92920f361e58953069e23121e5c949079e25344628967069a0f341e5895105ba186c571896b0f160e3c3c288f502a6363a1e7c3f7046608bc19c83370d7612da1e6c949079a25ac30e8966879b0f341c788f4879b25244628967035a0f2c4a88233005600641a9815302ca0f341e78fe905ba25341fbc35712390f3e11882330c2a13fc181828520190f36119901f06063faa1e5c949071223d411e895b071625ac462820b02a60c444b3423d835208f21e0c2e9070d0e7e2798f12862b149403094130ab611243ba8846853b14cc2929072847b08cc1188679070d08de107820d113908d62278cde82a31bac0a841e18b360a720c0c2cb0b8d05a636e84e8817700e42f8407985a24d3a03bc44f05aa1772014c6dd24b64a4499a401b8036284c014807709d6326203bc01b00f222e403b9501172607844f64077803605a44f6801b017601dc4b48079117208240f04169900a1c6c00d80bb00ee25a447580791172084c014844b0412307405f8a1f017224542cd89748177006c5098079003605a44f688b90176113c0f04169803601e445c8a13089602ee1d7863f19a101e600d8a1302d201e44b4807719a20c54014407982d2006c4758217017601e4375885d058a49220b4c01b00520f2c1e6866b13da11242758a1e8177006c4758217074a1dfc4f680e1128600a4377801b11d602ec50184d7296a26ac1c78315017a05ac48a815304790546341885c805b085c93f401b805a006c01485190a0e145428788db042e05444fb83cd099610642c2816913c211242d2893105a60b24450416987960f34223866b12b20824454415189d600a20a5c5251e9a14fc3a2402d93e6006e0b488cb02da08d40b4802901760e7c47d801b130222444c286e31026198200dc169046a006c016816511f618e40b6820b046e261431e86e310e20e7c014867b07821dfc4be831507ee06043cf843102a2052c26085f30a46260431494090cc10c561a0863f06271bbc9b64237805226141e583cd079e2244335897d08920c5211ac1690052232c11b8235130a0c4c44883cf889e0c56275898c86270f2c1e6866b0fa108d601484cf130a06060b683cf0dc6085c3cf922924fd05a60148169030208d44718237062633444584313879a13ac20d88e7019e113c43c4237871e18fa11ac16900520604016801b079e) (q (ReplayFast.packedGroup 6 0x221a0dfc0e1037e0e3c48641bf915e028401480d9059e169c11889d116c2177c9f9411180520e2444840e1915e0284070820d0052036416780bf02221c54902921f005209b44dc41898466054c0abd01d201a0c0c7f3414f82ca20aa070c0a101c2050c106802901b20b3c05f8c1d27e61c5c9008a15004e06b400c80d3046608c41c5865b031210c44bb4143835a170401480270462006445d838b01a6543444e84e520450386050823d0052169c07082cf01b248aa070c6db005222ac33284b30b1648748bb40a1805203840a180a11136009c118801902ae06fc0a7890111fe0b1c956823d06ce078448c414f843600a40a782c7017e307438d88050f5232ec9ca89dd135e19c40ed41bf8052036448689d110e21b94508415781c2050c050802902ae26e448680bf047a0e2c1068c1d13f6285438b818f06ce48045ce4157804e028400c80d3005203840a1889b0462086c0ab88ff058e08f41c58909123213948a74157843600a40a780bf183a1c5438b871b0f9e48044028cbb02ae26cc4e089b726260fcc0df84ad0b3610820dfc66f037e06242624157847a0e2c502414f843600a405f873b183903860a180a100520e9443d88a310da22bc44b821109b603842d4823d1156063c25883cf071622ec4468cbb0dba453c33287ef137e1ffc24f8c830b1a162440786190d1a0fd40ab814f0a8e1f2a1e7c2c5255a22720a1c0a111360d941cc80270032034c1e740a1805208c40a185e907120e3c05092d5138102862f48389028600a41d282250cce12044f28875130616a44f888e101422842240c3890ed626d41c4838f0ed626cc36e87fd09aa197c33289b7005216a4263848107e640ea3fec6391379135601485a90dba13541d2880f0ffe54023b5c02904624b52333c029114622bc44b86dd0cce09b477d87710ed6201c3cb899503b213b22f4c1430bd222bc496889c899300a41c684c9112e2bac45545e9805217a43fe892d142a27941c689b904da2c5477d83f30ed613243cb92f113f51ff601489c513ba0e344d7826d162a3bec1f9876b09921e5c97889cc8bd300a42f489d10dbe2cfc3d5871d0ffa01d4a8189388bd324b410d8029138a17a44d7823d139a4f848a787ff100a481438d8efb051e4d3a2f4c36523c5050e162889b005208841c4838f0de217a41df834106ae0b1c45188bb115e21dc45b889301c216a436e82170285226e01488b311362444163802913d2282c4508a210dba22944ea8389137609b477d8771100e5402452c92d14152286014838f071a27544dd939504da3ba244dc0291166036450589e91136228451088a513aa1bac43848a580520e2c4dd80bf1909228605f9390913722cc44cc2c7005110c67c984311f6d225601482a118f1111e22390ce87ef48141478efa879b0fdc1e6489195d2225a443cae91371102e20d84230816167a43ec0711c8921e62598b1c90e302fc16891568eeb1dd40eb4869a70600ba433c7f703ad09fe05a858104fd2176952877c90b30e1c10382b32505127e0c78211093d158622694568abf04ac233438588ae0e140d541dfa7d2104c0ef411b818e046a277c56109de157a2a6c54d16fd14662368607028d0316266819f0a32100c068841a8037006c0624857803631ba428c01b192920d600d8c2887f3006c1fc44578036115a0d1c01b0345103600d840c9027006c5be45fb803617ea3fbc01b26791fa600d930e8e7f006c39f47dd803624a23e8c01b1ad90f7e00d83de8f93006ca7347c380364fba3c3c01b27cd1e0e00d93928eff006c916477d80364bb23bac01b26d51da600d92548eb7006c8cb47578036466a017c01b005d147600d851c864706340a9820b0c7605ac16e83230f221e2c39e87850f2e06ec187828b06dd1d1e9498f8e8e8b1d141428a948e8b415c1438f9a8e031c048c3472985220a4c7ec470185220a4c7f046af9836418a347c233045e1a34826830121811a36119822f061a4112345c233045e3b347f146859346224c225899c8d0700a41508233045e1444118833729e207dc36183868cc30d8442f84aa8cbb129c53e4659930612bc4bf464d83f622522d6c2110b59190629587c88973087425c41938a4e5182027c04f0325143e28d850e89c3146c27043c183420f0231fc52f1e8d18f6299889a8c6f149c27c4635843a1f722f8c4bf0f8517a67aa80288bbb3b2c01445d981522ef22ebc0031d35171e00d82a1005249722dbc3a3287916b636e875a86e3146c1b8456d89661a2a28cc4bf131d14561d78782832715ec0c9450f8c861902283c3470e8d13ae36e85ac89c3190c8a944d98a9e197226bc34927e9133e94c875689830d4ca2844b784621006528906c879f08c42cd8aaa876300a413689728743065450e437381d21d721b6c16d12650dae2d386e7243e1da403b436993a2227422589c4858b00a416282c711390d9e1b484b506cd0da648484af12190d9e25989fa863b1c04569431b8dbe2cfc66b887a84e70dcc139837485cb231c4e8821711a509ce13991a285af1af40f883be83830d0473c4143a862200c3c6880b0ffe13541d194510c762b8c3a0897306d6203a014c029063a050ca45840106d2112c25b88b282870c740148143045e08c4a4592e924120aec36585a10d7a22cc0f8938b112607041df834110ee22dca28888c8383) (ReplayFast.packedGroup 6 0x12da087c527036900864c4844f1305000e08780a1004216c40018233045e17ac95886bb112a0ab40f0410f821e02840108e7901c20d72087c1c1014200842d88233045e043c911800704ca1b5c35d86ed0b0a01d439c82e502ce07fc22283db0286276484c88e88287050c4e48afb11a5050e84c87c111d9043e02e802081c31bc4911402b8de21ae43768ebe80430084440810f004222cc45b86e1045e0384015889d04ca01d41a088a7281a21da015c34106ae224c43b802b11760e2c1c78897064621ea015c003046600ac00c861b0c3a053c44b40e180420382087c0211cf22202010c0211132000c0df40219132000c119802b046200640108181031241dc83183051fce05940e88273020e0b32010c10f000622640108143068201d40ed89d513ea1b94a0641db859a1b8422789d1281a27c2087c003113200840a18341021e00a406c822f11ca234c370826500ea0da45cc414382860d441a988d2821f008444c800306c623041a981428043043c0148021134a08244d1402180520084472820911c1008608788990006076c014823300560084112823100320d4c0a18357011e06040c4893d10de41dc82790730c2e187c13885590e0a1d62087c029058e043c1a3834511d1043e18b800302860d7c157802901b2142428b822f0462099403a82cd06360e3c2cf8aab01720d9c08787190e5a0da40b5818486d3239422788e086cf086c10988e08637000c01380190636034c139431b817e2444227890c859b08cc162d101227a0c0c83642af862e000ca868b3b06ba050a139c233046f3e4c7db83031f9108d6895830321fd07861ad8cef0285076e119822f046906fe119802b0a12145c1188019031241dc8279063060a17d47f3816503a23e4c147907514d2419c1e887b7104e188433d859e8313062486a882b02ca07441458fc883130c0c18690c7201a05940e8828b1f6d060611981e0828708cc088d11b20ca0c0c87e40038052000c08882c701c300a416488b280070284070800280bb1bc491180a08007000c02e85090a2e167c25b405d8d4212dc001c0a101c20284014851b0a12009c00c80031416489431886a30832108c201818113fa26ec0698aeb071e2752001c143045e099403a86150a3608cc28492250c62455435180030312173483a830108fe406a001c0290b4e000c05083a501b2113c43a8a1111c21b841098419084629d420180b9030227ec08789b90e2a19b40ca92050f2a203c38182af00ba09ca0c4c0290b4e000c05083a5115e22dc37384190846100c4558181112e19b4453863908c506060138019071a034a0a1c111127a2204227893882230284070c5b10a36142491281e90c61028605080e10286060444c81110a36489400341118142050c0df844b03120444070818106d208cc015801903b628440038e790b360d5c50a86850c3618744dc814fa0ee0e240a741db8142076c0a141e19ebe1c7c7ba41bf83c206fa11ad0b120860c0c85f41e1828602840c4811111320da446b802b0032078411a8165120a054c1178ffb1fce008428890111b2a1ec437b812d07da404a11ac029071209b44d941e1846608c482790c7060211fc80141bf8142050c0c4811100520da4119802b046200640df8165071226cc163826d21aa413c18190c6837f08cc01085110ece08d40df868f00860f4c3d886f703c108d60148233046214bc1e887b10dee08d418683050d1e2e441519062846b08cc01085110d16078609683ed1b9506fe118823309fe00a434582a3203904460a180e1014204440c0c9e90896282a088c1430142076c0df814300520b2c0c480d9014206041c6811113ca26cc9ca826d0f464814962934a822306fc050814303120ebc0c0838d0432112c4dc81110dca20a20c0c029059608641d780d900060e9411980270a2e0e4c75f823d0cbe1ae4362840f099a078422585a9142a1b7c22f87ab0f461e942f1841b0e3a481440788390b0a02e40e881810a921a2408786150c3a2eec3bb8dc483c300a4165821913ca27bc4f184af27da3a9a0edc939089624ba0dfc0270032034c1d7839b0722009c28b823d081e166c20f4189828602844bd844b1305050e44681bf10f6050c45d80290a3608cc0158509045e08c400c88b70c6221dc0b2861d02a6062480084fe837f22040df888d0712225c11081431176038445980a11e2222dc1ab861b0d0906fe0df889d028622ec45180e11166076c10e88ae83b7227436f8111112e08f41e588ab0d721b140ed84af115d076e44e86df058a0edc3d2883927da0ed20dfc89d028622ec451802910f608dc1cb82c5047a0c6c45587a3096630cc1fb8ea68287228c07088b30142009c28b88af0b36132c2118419081e08f444b88b70dc6050c1b4821d0221050e01380191bb1044601482c504da3ba41db40e1879a02860708111014208240144111822202840708029114622ec0a1889d071e0e2c43d889704220b241368efb189a1dc20a1c1111176228c070802901420b349ca87ab0f461f5490293131df60fcc264887b028609b444b41118142038401481bf02220b34496411180522274088887b23f232ea0dfc0e10436028437380290b1608d405c867b0b82142428b823112e1038601480a10b4e22bc16781bf01c2274450a858b16c103860df80e1014200a450a890d0712)))) (q (q (ReplayFast.packedGroup 6 0x13e418394070ea6049439284d30bb6181c0a5414f801e02ac29384ad02b2056c0a48307207e120c990814e82b705640558de300b6056c18482fb1ba63b24768415b801e02ac0ac852726423a0c7854159801e02ac29380271da63b8c0228d5d0f761d540ac8db302b6378c76494351d71056e00780ab0a4e009c7698d5d0f761c9c02284ad0292056c2418f611d71056600780ab0a4e009c7698d5d0f761c9c02d802709ba06e401d815902b604ac1658eb8815738740558043001e14940fa83d082b7009c094815b05fa0c1477141b1860a4992055c00f0a4a0f640fa81490362009c70b81651ad6003c29283d90f661bec3dd87270f624684029855d0ca20fbc7208e2108e6090c1a380aa83eb009c70b87b30df6003c29280531bc61574328847f1c8106c60138e170f661bec007805302ee3904328923082cb059470e8039036105960fa81651bc600dc0d881fd00aa477423f8f0a83fb10ac0bb805723ba3c2a0d8c00f03ea014c1678e7f0eee4fac3dd8651036107d600780271da639fc01c93eb0f763c6c40641b19e360f920b2c14902ca07d47b0800f004e06c47698eb90a4a04a41eb83011c2d06c60a4816503ea3d8401a8075001e06c438687110e461eec172812905fa056a0d8c03500fa06c411e41f5804e24d476c82cf1de905960a4802708b624d40bb816527d63b4a0b2c00f029201d422d893502ee015401a807d0e0e46846e88165091e07d457982cf1cda0a8c74841f5804e3b5c1678eec82cb009c0bb823b09ba099c5844019803212d42578ba482bf47143d88123025217d4903852f238a2ce43db834d2801052e78b812505ea176a055ce2f28ce375a04fc0cf28810276024816480b306e45ae40278156009c26f947a804f02ac11d8177001e12b40a584830302097c927804900fe019c117820503ea137408f87c9018e00bc092813906be0c5c0af81fd00b2027c7858ebd1dda3bbc0138303091e2d4c04e409f87a21ec43f1809f044a3b4204fc0270d6a12bc2598271174d016670e82ad1c2601641e840278be6009c75e8eed013e0c0c3f382e2804f17cc1e880270f6209c43b241fd830238bc77a82732641057e36386bf03fa137426f8af317020e1c3538398829702ac11d800f00fe05dc033825f045e12b4367820509ba137c22d8f6108ea378c1918047011e03dc063802f024a052c20c8af3081e46b428592ea82970f140298415030208641b382270082057c75b8e911d0a3a648e285f50f62052c2b5856f1cc1057e029815f26423bba1b3ce411c3a38ac7138e0f238a109c2ea8602864712b410281f509ba137c53e8015023e023a18dc4af170502ae055800f1dde149471580531b2a1ecc37d855b0d9e08141608e9d076a173c1918f2c81570c6c25686cf0d7e02ac20c8535244a1a84289884c81570c6c00784ad0d9e1afc26e84df15e639f40a480ab08e60f3c1b385eb0a6a2e04350841508150d9e293805306ce3d343d986fb0ab636042e68eb081570c6c25683f5003a02ac3bd84230a1a48921fac31b07de137426f840f189e144c635801f04ca0804366836306be4f0c19f43d383ae0e621e7c6cf040a137426f8e031bae38747178e211c5608a402183c3025601842a583d30f621ed437b86f51046478409687f50122389c5c0840f15e638ec2b18c6b0586381c29587490cf609bc22e858f089232421e6c5770d42167a10cc4dd03c236f410c8df4879714c41819416876317cc2fa83cb1c5d0da62b385691c4e2bcc703431b801e060425686cf040a0b0418d836907620ed470e8da100b60524427848307973d8470943b585222f441498dce8763383c7488dab1aba016c3dd830d11150da610286cf05820c6c007818106d2383c7488d5d008a1eec3aa8dad286a0c3477f8e8486d3003c10286cf0582060402984ad0646106457993e50baa156c40f87b907a238741b3cf05051a39b2191c053273e0c8c2ea855b103e1ee41e88e1d050a39b2191ce2b050a39ca18dceb71c820a441428dd31d020a4c9cf8f4885cb35dc73f8ebc859f003c0bb8c131cfd0b36570838f157d0b2e6de8ed8855f036c2d2858b24850ab6713848f1c5d09c613881e108ea09cc2478f2706063b02139cf3906063b0a138ce27091e38bc7b0847503c108f602a807e844b0e5479342199e720c3471741e183c238046eb83031bcd07863138ed1060239020edc05500ae01fa0e0c6130a3906fe00c8cd88313311430e8c428303148c2938e40829f3d8475e41438b26166428e40a1808e4d9a02ec341172e217a015c12b08c9009e29980450e110086297868716ae484a00ccba709663332001c003111a008400180a1004e08c400c8899132e00ac4bb838b071e0ec447c80d3017e3eaa015c02b0dd2301c4c4402b875e2cfc3d587a30e7a1e5401588f9072202fc11e897f0fe2260a015c029071a25cc978929d12fd0086010802900560b2c1678003131201744bb402b80062232010c003111a000c014802100ba00ac1c489890762162c1b5898280570174001867b13120e6447c86db0b1608f443c897e8043000c01091e3047a1962010c021000602840a1802b047a131c9528cad0cbe053c05082190b4616148da414f805208c44d7826d20b64c8c875402b92ee25fc10c8ea70b0a00ac8da41438cf60e6a010c67b0006142428b859f0042) (ReplayFast.packedGroup 6 0x3eca248c5251cc5123e56583f089030994a1583f088f3149493444778446047a237c3272855119e02a85411b0911961a78353283d118e9cf92f92139117e1638c5088bb04e4017440988121aba034c06300d10c2e183830b20ed10c683b9185228d10b64d3898b227510ae7ce90a320e1107e0d184a688171b242544409861a20aa200c961225d0ff618c8aba87ef14c40208dbe87eb031c01743e5a3e6103a1f1d3e508010f8698480b90e8a0f5e836828b219d0f3e2be840e879b47942f08dbc878b0f1418382fb20490f16814830122910ed620484a4876306840174369882a28fa0bfc3a302d605fa1b3c37723c90c8e037806b01ad0c762248a3a85cb14cc2e442e3860a481a167c809244239c2165c04904790ab62d8875d0886510a153c3a7065e0cb410c82a38162035a006c00d10b109d6006887c814300340504273801a1532138c00d0ee909be0068bb8847b00342f3422b801a31da112c00d0ae508660068c688037003400d4207801a2a02082c00d020908160068dc2814b00340524201801a18220fec00d0c0107d60068bbe83c3003471e41db801a183a0d8c00d2745060600693ac827f003409f4165801a4da2032c00d00c9056e006923c829f00347d7414b801a469a093c00d0da9035e006820680ff087c3e44053801a18242374027801a08bc34886990b2a48f428e400f824e06bc0ae400d82b6003c3d7800c801f1ecc37d80270362003400780530a4a156c2ea8e0e80570d54248402782ca0032008c44f185500360068eef004e0fbc773801107c2109c7768af3082206047368f05051e36e2006c00f02963c2c0138075001a004426f8cbf197a00ac3288b2f042e05b49938ab68057003405e4027829e38740a78d6b00fe368400780271bae0f0c0198d5f001a00441f081db0a4a07840bc847b08e20f647208e2f0f621eec3db83b102561ef43f18727104e28c401584670c520574115864f031e19947038af31c4e026437a84fd04520ff421680d6829f05940a780271bd9053e0fa8037044e01fc006801107c2053c2088db91dda0f1c04c84711dea04ac00781db063907d603f8d67052235d203fc07f03610786006801107c2387429292731c5e11dc7b08e410122384a0d8ce2b02ca3bba0c0c01108260f8203fc01107c2003400783f107b601fc20b8a7503624c8c0c041b180a635ac70e91d11c1d0606029800d00220f846bf8ad30e9a1bec6c884171e0905de37d945a82cb003499140918a5e06c202dc31706bd003600883e108fa052c10c800d1bae04ac72083b102ca0f240f084dd09be05dc02d800f1c3a38ac70180530302010c7a6822900c21ec437a87490dee02442b187f5081e389a0bbc00d1c1e35ac0b280570296390470e852f28be042c715400d83ea052c0fe800f02ca38047a687b10f761c443d986fb0402365c8d086f70082086409582270792078402d8177001a1fd403081870c9609bc37a42018dee0594299814b1c020104719817682cb052c26f8165040a497c1f7800d001e378c100805303020c3402081fd1cfe367475b4165829608641e48e410762388406b8dd707de04ac0078d6b0302076c01a82250f620592112c2290dea0244029822923421d2437a8dfb06d209d41508e3b2732381a102c14b1bde0c3478e42018296365c1868d6883fb052c785830d1bd905de0bb8df283eb0c346f1417782963cbc1868e2a80b70a9c02d414f9b720a5c78240ab8a6a0f3202dc0ab1c2e02ac0bb8ee3001e148c02984dd03ea3ae46de8ed90be60f2400883e1044e0c3402d8db31da6053c2098edf1aba3b5c6cd87b082ef02ac0fa8eb900220f8410086cd0c0e05dc11d833d05e6385c35183771cce126c29a828d1dbd07d60ad814905b600441f0847b03c1059673f8e1c82b7009c6f1415980264dfa0a7c011082e0f820a5c01108f60f82092c0490b8902ae013801107c211ec0558e410616375a055c30706123802013c01108fa0f82008c0ab08fe02ac007818108ea004401381251c3a38bc72085f30fb104960138011015611d4007818100a64c847858ef50ca217cc092855c804f00440078181004e385c9908ed2802302ac0a4805b004e004470b8db31dc60c0c7648eb880230044007818100a60d4c2ae881f0f720f4470e83091e1504960078181103e20743dc882707a235bc78540ab824a24d422d80ab001e08640c080bd0ca239049908f0a824b00440558125069a0d1405e41258156003c0bb80111bc605ec0928e1d1afe149c27c83ef0e9622147734125824a02ac00781770022378c0bd85251e9a4c843d88d6b23420fbc1218e20824b02ac0078de30022014c18383531c3a2f347a640ab8156378c00780271da6149410086cd02ee08ec19e8e1726420c0475c860705e648941bb8edf051a399a055cde3001e009c7698f4d0f6e209c3dd87270a4a137449a8ee31ec23ae440483050bea06b400c86288023009c09280ab001e053c0bb814b207e3ae429384dd1b7a3b6409586cd040208ec19e860705e60ddc73383c9008205946bd82271da635741f787b10f763b548d08061030e09bc008414b824a009c3668201029e05dc11d833d001e02ac293822700a6378c02d8479230636cc7698ed91d720f0c6ae83950bfe1ec41f18ed6824b053c73e80270d9a08040a7817704760cf400780ab0a4e)) (q (ReplayFast.packedGroup 6 0x14c150802923fa2c8491f87dd023d0a561c9856b04ee0ddc029839b070a10d42d98c21052a161415080290bd61aec1b183c5067607bc7a18756878b217c1e28a63160a30945fd8c0b260213040858c7a878b0b4452e8a2914de125452f4385886a46ba177c15b04b50a5661382d114e1043653582d51881014e02985b32562014c0038053021a166c1c9410d80a6001c02985b3021a0a54904824b253603ac15080290116204c9828142852b014c0868f9124110436029934d021906f600984dc821b014c5a8810c828f144c140410d80a6001c22b82630566091c125823b052a014c2d9808b072609dc40983770736116c2b58585011a01d4150802902861334177928908da120c36b8b29028e18541f78167247206f4168810d211245641e29322821b04341c2844b169a345c21d8d22870b34545a4843b1a1906f6594838507a618d484c81bd0f8229021e9cabf1466085c1e94457852a014c1c9837704be46c40ff845688b70a5404283ad08b6098c12382b303620e6a22dc29500a616cc12f91b116c607fc1bb8457a512103e35d873906b90f4e5628abf157a12bc3df4385951602f454384d714590b6667585491a450a5602985b325623f2a144c3f1040f1cdc92f4201842e28ca0d5c289200d06969138398834748d4210419b875a09cc90541778d3e049a084c37d038e0e5a077c5670905034e32286430a39014e02983d301a60c6407792b50b925272069c05304d2022c13180ef256a17241e986fd04760a84014802318b6394c1108389071e07440ea83bf01a64a64564949d083231742078c6b08b5034e01180d280a70f4c2e480ef00a6097c0bb82a11fbe0ebc1f789a714ea04241e881a4821317543dd87b30ef21bec16c8d890ab604242a08fa682ef008c15e80d3808e316c95181d518ad014e13280ef00461e6c1dd83bd256a0f4c1d680d31ed20acc0bb81ad071209bc0cd858104ca3da41598f510496008c3cd8a75034a00e41ec87bb0eaa0134029847b0e020b3c1fb9083052a3e520cdc1c5040d05de1e985c901de034c1328f6905663d447ef824b00461e6c1dd92b514ea069401c817707b21eec3aa81ab0b020134029847b0e020fdc7a889a72816042c26a405387760ef495a83ad00a607f43238219024e1a4c0cd4053854200a41d684830a6e0804029924708ae068c25441ab854200a41d6847f047a11f4103814b08ea14dc00a837d03560e1491a84a281a7099412580ef00464ad472980d3071213e4242417780ae39fca2f87b305aa05da27cc3ad04322b1c289864681a703bc0118e530b920994125879b07a6034c242c4cf07e10666242819881a7034c00b824b07760ef495a83ad056608642be84f9082616961f8844324bd15f60fe864689f349342d28398859b15f409340ef8b920f4c16680ef04c60c6412384f881df177c7e5802304be0b0407580ef03e2065c16682a100521e0a2efcfcb0046097c16081ff07a60b347b482a100520d741cd839106ee09e419f93e30c8650b428e42cd9f9617242ef82630476091ca4c80750599177e2e48fcb0046316c72980471026097c15e938107a6075420c81df08d62bb22edc62f0a39172604685c8834b1ca40d245c9a3fa3f2a2d2c3ad06fa134a2c0c87f1f0e0a547fb44c996c60af225bc02502e90f4e25b83d3011a13241318247293a13f61f7858105223f347e98fd11f9e011427e4581a10a3e5c8469089210e00fc27ec5d509490b4e7eb829121210a1e82e82871f3d0b3627e84f905a616040b593cf0c761e443c48731108231ec5918185288e220c10982cc8b032a6c16a8cec8993008c1e983ad04be0b0415e8b6301d6132495a821907162c842c044c980460f4c12f82bd16c60ddc2bb82c103fe07c41508029011621440cb84b706ba4f8c19f86430a3a13240a3847103ae4762264c4c902c21a941cd44c9a5ce476225bc3d30116023420a84430dfa105c0118e531026034c41881d10b4a098c11d824b048e12dc8d681ff293a177c22d85192449116e9d8949d0b52120c1f7845b23d217245dd8dc51b96187c26445c98b92176a2efd089050a438a2edcca9166517262e48cc108962a4a2e4c2d508922a322d4d091050a43a225bc0231ca6034c0e88417054200a41d68577056612dc09f84828b4b0f4c045808d0046394c06981d104be0b0415e8b6307120e341bb8b2302622c8428f85352416168e3b38dc51b9637e4264ce1f1b110b4e16882d30991163605a858988fa106a1e9c2691f960994123824b0b11066e1dd819b04ee0f4a2c4c02307e2482c1f883ad235a497c2218737016a0e2c10c8581976204c22b9c5fb03ad06c60d881cb038a134a2b5c37d016219522b3c2a100520eb434e85950b3a080428e4559a53251ea2a6c6950d3a049a2a4c34d1699151e13f841c82bb2cac0ae44eb982e2fc45c38c4109d63122288c423097e2bb227fc5531169119637680230bc9117e232845e89fb13f4169928689fb28cc16a8b4e89f30d0c16a883a89cb068406b44df84b61fdc3ab80d689bb007c40944db84ca502c35641df8152160491a81df081d12de1d684b689ab08ec5368ad104d2091c1a093ff154912de29a8857096e167a269c17501ad132626b8aa4898f2fec1698c04898b46541f844b78d3207f2253c045094b14fc248449fa882023484e449b9642) (q (ReplayFast.packedGroup 6 0xa1c14282911f61115e00680010b360e4c8cc85930b3609a413283f108de3a8c92f827f055910ee98b82d125e90f1610b848887630474067800d000e0474006859b001a0ec4000939f03e70e641118ff1018e03340809199256204841c381f301ca08cc01743b18ff20032163c2d515660b1c63842d585aa0b2453b436f850a0dba1bed26306f90eb69a182d505922a1218cd47305aa0b245154289a2c251c2084c319021107862658422821351c4a398153254d00360848289001a00040f0437d954a0b1c632431985aa0b24a48428987e20004084930b04f350ac13241098212047212ad1e50905042612a8001001a04240f0c1e1261509de1d8839884ab0334067800d04460424308812104aa4db435d86ef297e0cec1cc82e90f0d0956084800d077a0784111812101ca03340678101074e18446d7800104aa0fc41f6850b27c609cc75d85c506f60e6434a81a5834a1ab40cc4255821200340f08001091d07861ab8268837b2f945fa8b790b5a2fba0d2c3e32816174c2ea8c5482ef000416481a5206d014e029841882130424000848126150426084800d02ee088c22d41a582a62de20cdcbe3059230120bbc0cf073204240bb819b001a0c6406680cf020200040d2800d06be4db435c83870b8a066426d86ad060e45720d2c3f11d76142c8fb419b893600320bbc109001a088c1d3800104aa0404191410980021202006c0012882427400692f881d71b0c1bd833e8197056c0fa409f878200ba006c001013e000484e944104ca09a4065800d01d60c9c1c8867102020e1a075c00109024272065c001013e0e6a006c0012882427400692f880a71a5c0bb400d8002014c2ec94bd28224274132826906ba0cbc093869f001a01be13f841880a70004a20909d00a64be4a5e85d907560994134832f0de6049a029c0012882427497c8001213a09940008ebb0a160424a08944104ba01bc0f0839a801b000423194408003014c0068001019616cc904819b034a4ac407541a58dda10ec34a814e8337001c06540eb80a6032c000929b03fe4824150802901d6094c13c40eb81d6014c000866081d7000406592af001a0eb4029929b03f207c405040cb84ee03ac011800d00a60e3c000819b18b63da422b80ca81d7008c000800d00a603ac8d681f103f2066c1d680a11ed103ae00091ad01d607c40fc800d037a014c0cd9505054200a4a4b90310c3a0a245e18783034a4e3a144c19b235a07c40fc83ad014100361be8b51004600341be828908ae0e3c0008053257e46b481887c501d60f140a98f6928ca066222bc6ef00020eb434a8023057a46b409381f1065e0efa144c0530002008c95f83c50046000415e837d235a014c95f903101d6115c7b494650332054c14487c488af2f2c000855905790df613b800704ee00341be843b8b660a8401483ad07a7164437685970d2a0e16069812686fb014c13b8001253607fc006920904a60a84014827986c60e4c13c86c306f60cea13cc10d028509de0008053235e066e01192be821b0e4c1758ea28197032c377869500d70eb415e91ad00d60bba065cb2117961832006c0530002008c26282bc8003014c08682790002032c01181bd001a008c3399497011e005402380490b02066c1c4838f20620a04a828c6b0c3a1c020cdc3c508761f12006c023037a0a8401483ad01ce088c04482c1054e4db435c86ef001a006c1cc400d84a60a8401483ad06ee09dc1be87570019032e029810d070a09e41108389019600041e9819a837b00740de43d380a609e4086838504420e2490d80cb854200a41d680a9038e2b1c05080650a1615ec07380cb05810e161e98385000209e4029819a87a70e149468278870b014c08683ef015203fc1d6883101ce09e41658001000e008c22d82c1073248fc1bb85010a1a18c453a85a306332d04602419b804619cca4e835f0631043613c810d23ce000402980071fbe3d4408589a6821b0fc41e985d904f204340ff82b303361aec1de833c821b00040038053070a525c011827905821214a8283c5021a115c144c38905110a9e1dd82a6890b0e2c14440cb8196137a085c5d5021629b21e9c053070a09e400083d3056e19cc0f8845b2a0a525c1e2810d18ce115e22b87c488b71bbc7b344578f1e40c21e9c3d300460b0221dc15320610e168fe827984f200040034279870a014c8d7800104f20e3406784d1034509e61c8837704f20dfc21d845b00a646bc1c282b108ad116e21d838506fe09e41bb8053235e0a8401487dd00a6115e150802906c60cec35d8f2b01a510ee02984c700020d6421d8cef063110ee02991af019a0e140738023058246541bf827700020eb41e993af1062204c0a7813f0d3e077c20c43d380a613121c2c053235e0a56073831f0735000600086950d3a15dc029859d052a0e2c32a801d01d6008c1508029075a049c16080d30aa6096a14ac0010b36014c8d780e7063e000402985770b36167435086a50d2a1a741508029075a008c63a812702b6034c2b382ef02b2120a000c00116a20a52000c385052a014c00040fd896a03f2000c1310a6a0004818950516420f141e98221071219544328b63003a03ac12d82a7292e18741a982d287a754143e29031078a525c3c7810c878b28a416a8b0c870b0a540738beb056a4ac40738beb0ad60eb414a822301ae) (ReplayFast.packedGroup 6 0x400c1458f88893f4c8c10f449b90be103a24ac09d026e0592152d0651f72442c88691112192443c04b82a48927005491b448981ea035a242d06722520a5c7dd447980023f9c80d82971f11118e7dc91112216443488c8641221d117e834906b208641b4051904e88b74044833830121fd0cee8959067061a4042188c20b06210cde19d94bf0ead07660ec822f066d115e6258b1117161b8c399443ba97e1fa216cc6d305b110d60a080d68817451483b90bf06fa44aa204c50f0a390f960a4840887630f9428e439586f6081212bc493073507ee11d825702b700240ad41f383f6102a02ec00700ba166c1ca92b123fa0474a5e81f2872b001c2cd933100ba04720f9c0cf03e50b4e0218f8681fb18f4439405d80ba0b4c07e83b125620c7e2d98a7282fb442c887911521fa444c1ca906481fb001c02e80c7019e045408b804716e646642cd82d324b24e7c07e92b10de24db4041873f06be533c1cc40fd800e05f402ec2b116e63fc4169808900ba03f42d98a730fe60cfc23b82330f0e0bb43b440fd80ba02241588b7323320b4c95887f306c603f214acfc920ee0a2c86a4105a6463e4c23c907281fb08bc00385930b360cec14a8253237e0e6c1c980fd063d017616980010b82017408285b314e60d7c207cfb9222e442c5cd90b2820b0b4c15880070b364ac40828660852b001c2cd82d3052a4baa1e0d06d2242405c53c9110846b08d483343a98752035a1d8c0cf25660e6a10fc0011f76419c14590ca820b0e6c003821f086a04121d6c001215a410a1bec04516ed0dbe184932286d3180c909433180022942051c56f01450c6629586871569028e0518427234a1fd216ec00105b90c3e0008da71d5e0a5c70542e796022c141a88b0e85bb0b1c89442d58002295a169c00725f20da49fe42c98a4e00dc8614289a83a0a22163c00112c90a962b787cc85274194991910a8523000417342898002397c9d58da6850b149429091288507010c7f3427d8a6206d212ec52d14f507f61098a5283b3034c19d40a1808e48dc05041bda71246c2050c831014106ae1bb82f30a262b1a0d2c0d3067d066e0a980bc83330884788418581d60f020c0c6e30db2355a0bec0cf0ff105de59684b5095e2f4a0aac835050604fa084c675070d04169cc856b283a038c06b40fd87821e1a04fc57f04f9003633c93328003027c07e80010046003498586731eb90036011809f020a07a4082800d0116027c07e8001093e0c643a3838f07160a24084835302aa0d5c1fe934702ee06ac8154105813e001c006808b013e03f4000849f06321d1c082828906a60ff40bb817d21ce0a14847417d85264f620bbc5ed01520e2413d4105801a000424f83a701fa1d1c1d6808b013e0d5c1dd837d0512186c30e82c7071204240828aab0e0216046359443059504169a385ed0331027e07e8001013e04142cd930a820b0034042809f0d2a1a7407e80030002008c0bb8105074e049c131815b050e09720bbc09f01fa0d04082838f07160d5c2cd8155801a01d400083190e8e0a24084837d02d60b1c16e8ae30f221e2c39887850f2e05f418781d906dd0416011809f0d3a03f400085eb2881028602386fd0141027e082802301fa000495881550522000407e810525623d740068263010a022c2f586c12332027c27e800c813f000c1cd87f707264e7c20a81cd013e3a8ca158331087e08aa0aac10500464ac41ae810525620e4c1cd800d000203f47ae825f054a0214045843b0bd61aec8cc80030b32164c04f8155021a0fbc2ab851c82ab164c1a082170dae01d413f91bf081e059c0c2872d100631b4274409fa73e032404f4105800203f4144810506320eb43a3815506a6187425582d30a6a04c20aac00101fa0eb414487470c3a0414006930b010a127c1d38bcb077a0d5c1dd81fd178615ac9cc8025015a134a082c00d000203f424f939f268e00041448319075a1d1c1a9861d020a16a408fc53518d6167a082c001075a0a243a3861d06320d4c1d3930b1796003403a83bd06ae0df40b5863b0c361cd40fe8ff902120e2416a8d0681fb0034000808d023e001c24f80fd071e0e2c11183a70002055455582b102090556006811505960004063827b034903f607e8001023e151c55540fd801a0454000849f04460e9c04681bd023e022404180cf018e00bc0a5827702aa066c0bb9489186a31245c386ad01fa310208fc00d011a008c08f869d03024ac4011811f001a023434e81810d2a0e9c093822308b606f4143c59d0b2a034a0dec029059224f20c0c0010bd6427208fc00d011a000408f8181074e088c5cb936d16421aec35c92eb02aa06f41588477067a038c9cc828707c212ac2ea8a09188d06f61d88585001a02340448083000204549cf80c7019e00bc0de82d18342035c09e8386837b13ac16481bc830300340468089000242742ee919926620ac41cd8393043e0604071878727320f04330411f80460b4495882d1077a088c1d38023001a0234044808300020ec41af8277023e038c9cc828707c217540cd8c47189218745e181fd83fa4e3a13bc223074e04543ee80c7019e09dc06b43b18a2e14242cf42d1801a02341b1429190860a94168845e801b0034148800686ff007425b4291801a00041d88291168e3d72188c15306210a460068b4708ad09f61bf827c850f))))) (q (q (q (ReplayFast.packedGroup 6 0x150485b4059868a303a01fd00f22360c1487e403186ee2aaa00bc00100b2005c0188fc1007e4a3413f83d6807f005c044803f2221022600b815280b30004044801720da3f0402c8017224241b47e0828b219e04141b780ab2279022600b83632221016614b913a802f00040448059051e064c1f7812d275e00c426080030926005c208813b020a059427b830a82770e9c04e8221027504b69d7812d00610a3e02c803107ca4a3413f8aab00b20a3c1f2847701c602249b686b900623b3c08284110cba0b9c23a847306150a3e02c808900620f94946812d84fe12aa02cc001010e0ac402c808907de10949d783fb14e604b202cc08700b108c65a48b4f08922d3202cc2b101ee0224018910b053a10ec1ec87b10fc612ac02c83ef051d0166576848d016a08c402c8049010600bc41a81392226373487e40598822016491a42b181120fbc1f2810505624ebc249808708ae4e642554457810e2aea096d10b20ca4434859812d1b290b36832900f060243f2158c3ef275e296a138c57905990226000808882770714138408986c6022409d819381d211da09dc10502ca0d8c1f78089027600c420193af032611ec27b84228327055c6de8483082213020b2ca5d180a113c601413b802e0e9c04e822102c902261af836300620414008847701c64a3404482b11d9e04ec23e847514fa108c8f9865d23564fa4361805f067e2c84975413b802211dc0718ecf05ce064c23d847314fa108c8f9813a832700449468157046613140a282e9090651142088aaa827746ac9c740c38276184a018c0010062030c01fd1391f82448401f852507b21eec3aa906d0c6e064c80b82d788fe44f2061c0c300620d041f782d7020a106c23d847d05ce0c2e1858fe70612407216bc44105ae10fa018c0c3006244440a9928d08ee038c216939907c1054e8908fc1007e44e429283d90f6246841f7912d264a0d7c836831702a6090c85c4153a49e0c9c80b8301220101a69919120806310742c480c3006211dc94683ef0cd6041403a841b05ce11ec20d84ad01c629a419d843b07b21ec43de86a5099a4e6425b818908ae187436e8b89161e054c2884031883a124c1f78105002201a421f93af0836023c5398539006211ec9cc8a6908be127c19d83d90f621eec37b87bd0eaa12dc1fb85468acf527c6048a8d08922a42061c001018514460c1821724f90b9e6018bfd08923012061c0c308390a962889072818704141b18087221641947dc910f087602646ca87bb0f6e1c4c41382e70cf60a9407b80c3095606b4055839122360ddc2b0c3cb21f90a961b1808720ca442c8888d950f621bdc887810507de443415287f521662c1c21f8363010e004488842e7810e0d8c2b080f70acd021e173808706aa53ea043c0871849159e88590651f72443c21d80991b2a1eec3898861018515861b1849307de1584220843f275e07fc59e885f27320a922b0c363020a106c23d80110ab34484836913d06de444209dc13b01390c7651e831d1469152680b830d2279151e80990150fea3fea29cc017099a027229bcffb060242c228bc1530ad9144680c830d22890f96082801082af0f940ab450d808a14321c2c3ab070913f637484fc88c713fc58381268877011421d428fa2323ee48859111222e118c01f85cd06d20a3c21285112191143e3228c5901a50b4e01f82d28a1b00f40208f8a898b1e1c23b412da3aa04b2260c27f1555127e24f845e893714142cf4495979229542258bd68023521463194850ac2004221dc03f1f25103e1679062857f4fec03393f901ce0afa129c2530a39102e069843a802f005c92043b195960d862aa84ce856717d483141a9a03241cc180910482cb12540e28164820b017424985c1000e2dcc0828361020a482400381a90b36017424985c10566126c95885af0b622e04a3b850c8567017400381a90822164c2cd85990926000c15992b10b5e16c45c0947707610ace0828007035210445b9859b00ba0acc3f98e4b073506a60828b73000e017424985c103520d869cc85b323624ac40ff87f306c2217c000840e835304142e0841b035200041f7845f093e0d7c23d840f0612102a24dcf5d06c2126a0d4c41b020a001c2cd859900ba000c0d486f125621034a71831f899a0e62159c49300920d8c21d41a98982106a082c00700ba124c0829399056606a41f792388353001c262841100ba0c7c249810527321954958924f170206a4286825306c2217c0008059a22a41947dc910b222e403c293837721fa04a418080588a1b10442c9859900ba000c1d844318e0210c2200c0010801009e2ce802682bf0c140af44fd86aa503227cc00112f113ae0008d6089bb000449642cf80860b3a007c03b001d046e071811a876b13543ad429b80020a6a14cc001053106063708180834f069c1da414389ae050a26dc44d2555135e02e800289ab522c00144d3811602140468003005d056e11d815a84330e9c10c4259800249ea03bc6e700ed041602e831f2562493c003859b098a104408292991596134c91c4105800e1314208805d00ce0c7c958924f0b36124c5c080012332134c94d82590a720e6c72784730952087c2e0836309560c2c08244d383f207c40eb839a898f110c56544c588360c7c95884c1800e166c266839a895312a47f344b7a26a46a454490d48953) (ReplayFast.packedGroup 6 0x43fc4a79066881f4c8c2078fe682ef05dc2b340c3824a030a24ac495099e0fc2085c10b02ad135e1ae918124be184c06944cf899e1202261d2b10b6609e2254c3f11596016203ec70f001601f2242c00109510f160008484855f1b6c157439586a60f121b6c6b90729031626b80c481e303c49ad40b7819202da187c4c306d90a3e36f828e85130a2418742b78af60ada22ec23308b9137e001805d127903f630a80fc89ab08bc26f41dd860a0772226c4d515910c562a58314855f1134157429f80020a7a0f3c00103cd0e5636283948a7330f42588c428a6f10cc1c5813085ff0bfc5ec8be1095e2f52292c3ef0a4912561f8855504c9109e5258bb5089e2eca1ebc49507ae113c24a842707ad149612f855689ef13dc20d4177880605da27ec16302c200ba0bbc1bf02ee13f227bd235016a09fc9f48b81005e0fac9d742ff85fe12d42588d52828313dc0a0431b8a2a42fa10bc21706350ade15b944287d3149405e40d381a614743e8824f07d2155a292c3a906aa2c4a28dc3e90b7210fa28bc3ab06560892085ce231b8a042c6fc448b8c7205b42e5848a8a2b3fec18690428a13072c0e2806487f70fec31e90970a46424a09ac13502c214221bdc32b06f6049a288cfe726464042230c461158114261ae85c50e71023604680168a0f0ef437945018676463c11a44fd80322a5a27bc4fd089e13da230c461157d07d61d3835703ea099227ec16518922e1ca6a8c4689ef05945218a6f29aa29c2278caf7089e2be2272cba7148e113c5d442bb8b8e0aea263c3f104ca169413c42ff85fe3562262cc4b188612d45c4427986ae09e225bcae114a6141c55144b394fe2b545518acf15ba2ac456f866d0dc2169c3eb449ba4160b02249d1e902ad12262de838488ef00e40218f5288d730dc1ae432d86460cb424442f985f21d620d2c89f18d606941ae437983ee0de419f43b5857a0ed415d86cb0d8a171c09c88f088c7171c8d6438386520cac1c1864d01ad1186224844f1571115e2268d1088ab0c745ac844d16d905de2278176886b055430e93b08313113c4474141831205020c0c1810dba1b9c6ad44278892293a1c1c0d70706073a1fdc63d0a62149c8b843f5a386393a1f2c165180a300c52e8be30b4e325a1ebc49514a611345e34105820a0bd21dcc2730a390ea66288c7f06a62c62151c01d0ca904f605682a281eb007c07a813c84cf086c0b44059875201641338086876f3df4836913913d6448202cc6f104ce0ea45b98058875b4c8c7c943a98b8200048858f772166445c832803716ed0d3628a8bad15e20d345e0439f83e215ca1b7c39f07520dbc5a643a986a60d3c691439f817a32dc1aa8b3286df0d445b7436d88d6393a1a2c3d9073e1242106c20d14750c6e10d8211144d0bfe2598d4a85ef12d418d40a18c5a176a02cc7c700b20282161c5bd01e60b0a173d3231ebd0b467c08f5f052e3d3a165c62b09e2189215fc4c724bd0ac62c586db10f10a3e00083b680b301645878347160501661a9805884ef0bfc831425381ce510a0e7c13d05ed07263e8843e8383310c2278a6e832725741dc86631aa905c6289849a822f045c5a6415582aa05c4570844d1a6d05c6224844f159904fe2de86a8825b0fa423041179466112c5a4408f839e072406b4083868a445a033c3ad2179018e2e6901a803707340e380d6802f018c00d808300ce00041af936d0d7a1ae400b8313074e045408b808f05620b2c1cc812d014202ac635813f247e299415f8ebb05a104fe2809270814302f45fb834d1601023e1af801706260e9c08a81172216033c165812d057e04f41668aae80cf000400d835f010e005c83280632222442c88b8e87022a045c04180c7019e0b2c1cd806721660df499185cd01561a8488c4067802e41948858d950f661f6c7438115022e0b2c888911701ee04fc0b8834508a9018e03183a70141018e00b8047011e018c0338193010e006c1af8e870143028400b41a185ee16fc102412d8a1208cc28d8631025905565728d57089634ea00dc155002e011c1b7808300364db418986bb297e09da00dc017022a0eac023807500361a0c147839080370eac00b8115022e011c00d8391018e1f74272802e82e3442c35080ab155d055600083ab002e0dbc08b811502aa07441654155868201d40aa82331242055c4a088c106da24cc30a86390e6a24e20aac36306de020c00b8047022a0eac08b80b9077a0ea4012817102aa035c13b81a10996120c0e0869308c6396a0e0c01706c60dbc08b811507560ea409e83bd02e2020c02380250172055413b81c109f229d402e83170996120c20c83ef0c5a18bc34982530d960cbc1fd82dd07c610041e882e70f621ecc8d086fb0486369429b904a84a70eac19f8271024e094c53941c187560a1c112854d0b3a1a54350833f0a9e07021d4c36f01060afa1b7c0170756028215fc017008e0fd2051d0b5223e432c051911c827b04f421a413f884a444408a8117008e08bc8ca82bf005e443409f842703be443a1a2c5cd22310ac60678016851f017400d8941127a230449984fd12550a2e89890bf21aa028c89a4193a35e46c47ae415397f63344601414198062c2c6208c45170a30e436d820b0a2d04ee29a82250d22167a096c157124104160a0813d07520bca055c30b20ca403c186911a8113)) (q (ReplayFast.packedGroup 6 0x5d628682d282e7097c00b4145824e0cac1374141860a49aa08ccc230bee3102080c75706b9014e029811c81970f2437c4053819e014a047c0a926bd014e04780530202099434e869502b6032c1c8835d2302196c123939e8197040411191fd03e9014e1328101011e032c1ab8327048e0cbc12b80a9023209fc02940cb8c220404132808f06ba088c1de91fd1b5e029406586970cde0f3c20c408f811e0e6c8fe848081630ca405880d6827f4f8c1f6413b8a722e2204cc09907fd02c60588381028e073a09ac4b109d504962978b56821b1b0c35c813a81d7097483a852120e5030e9f49235050219dc25140b38e5a1fb49728499172902be31a8200813b18d404e8213157d029e894932320e9028e105820c813b18d41008b4c811f0d5c1cd408b853a419c293912681132bbc8394071a0e6013e9919126804703ac895401b80e20fbc01186a1009e006c03880230116021403a834100061a54352869d000216542ce808906ba0a1c1c2808f049a028c0a48475268e04d427b83e1013a20a417386631696115418e848709722d6a051c48302ae05144348dbc811f022c0428e5701a6134c17683708113008c00d8071010a022c02780010b3a175c352869507f619ec12f80750682000c1d38357071e0e2c1dd808906f2052423a9347054e049411e841f246a0b1411a8237191603541da83d10f6e1fec0478427097a12ec0ca84e3014613c4227817f175d028e524817f144d023e05f81b3036e12cc2588aa102fe28e2044c071049a4c949d78e5709ca14dc07f821f01120a54991808f024a0aca044c0fd083648d40dc404f8b36008e011811f00462c8403883ef0036022c042825f0006141c027835d07260e6c266800101120934051934709fa16341f084350529028e1d5815709060ba41b3837b079a0aec8fd408981164ebc72b939909a61d5c0c2404f803601c404283ef00460fec0b8825f00ea16141a0800306ae0004027850107a21eec3aa8089029211f49a382a7231e10ec64582c501464ebc72b840309fa0bfc57a81830e561cbc98092010e362cb40538a5917b608245d040a784b2062425b40a3a762055421a93012262451485f8183062a1152044c15706f20bcc20b841106ee117c223848507ee0a2a027c171000609349928e57009e11f415384fd02ee03f2027c24d1cae4ebc9cc932502e6139407f81b9043e03f4991841108bd008e03883ef0036022c042825f000646645b9804f0a6a11ec23f8473083e4e3c44f8c6b00460d740d281bd03de07fc91c8eab273e029a011c5c100e20fbc00d808b010a097c00186f12562488c0118089264a0eec05384152546117c99180a2814f219c20d8a7d07322bb405981088113116c0d4829d07a21ecc37d855b28b60222027c01b00e22dcc8cc808b010a097c0018141009e0d741c9839b021a0bac26681bd0e72184c9cf81ef08ea219a027c003003601c45b9814123320fbc045808504be0e9c1ab92b10776008c02782a7018606c405784fc809f0fec2e0804f06f20cec18d82a5082e10ec5bb404f8006086407e848308da47a40178175027e029c02781b88433166400184cd082e10441ef839906ee127a0b9c1ad07120bcc09f41418b32050c3b4852480e3000c0b98141023e086434886990a6a0d741d5862d07e20a1c03842198d221a641d38595014209cc1f84207848e4e020a0c20706ba0eac10c86950d3a006c00183f10002050423a826523020cbc309859d00e105061ae83ab062e086434a869d0cf6006c001826523020cbc0ab8225028214442ce803506da133c2f7808e840f086400d838b06ae081c13243798926120a126c5672649081e1f88207090108660b9801b0a0e0eb410c835d06f2147c1f8839b035a006c001800104ca4604126925f274e13f414dc157027d0866590817106ae191c132849507e2120414d82b50432101c92f43ad88221334263839a86f305cc098859f162e0d7428b8eaa86db14740ad8264837312140dc833f875a3eea173c4611a26113c22b429b8902169413242758fd61d8414d4201843608020b9c01b04ca006c0b983f10986466423591810b3609d49cf8eaa84eb106c13f8eaa82e7006c1f884c323322dcc7f8859300060fc423d847109ad03f607e912482830b9c7bc413f827e419c8088e1121fd04fe991840f20ed03f6991907081d74c8c83b4071844a0ee200dc0710d42006c08f8071802e006c03880eb06c61a941c7838b01f9042e2a483b681fb00041f8814101fa05643548439054d03f624191e5021501c6075800306c60d7c34e8695074e01c2075c01b06c60eec1af80eb00021b2c1f881711642161407e8275067e05cc09f8a37054e042c1f242a7a68e162213ac6d1065239743b18275087a1aa20a0c165076d03f6824804f076103ae1af836300360fc459083410b0a000c07e849b01d64c2c1f2934708fa106c13f83e100220fac201840709fa0502075c36306be03f424d83bd074e00041f2810b06560ca4093836d01d6051447e839881fb2b2c1d8920b054d023e99180fd20ed01c614381268037166c00b801a80db121c662401b87e20d8c1d386f106f208845b992b1044a16c454f807100da09d4047801b033e320420d437986c60e9c1af83f107760e645b992b10b622a7c92f837904e9133e267912a8a8f02fc5f044cfa022) (q (ReplayFast.packedGroup 6 0x13241018be302ca4c6c602406b803602aa00fc00102420e3c03580eb0b0a007c05c807706b602aa03bc5a100022fec6018a5d272a1eac3d4871d105e01e403b8bfd0b62301200fc0eb0d4a01ac3628001071a19ec0d680af029e076c56c8f4b003e094c044848505e2148c0ab815d166102be000838d071e19ec0a081d7033e062c0cb80ae8283050400b885f01560832075c22700d70e3409081830bd601ac07540af82ae2fec6018bf918022bac5f1409f8d86027c05782c081d7000407581b3835a0a6a035c1830002161434a81dd02ae01ac2648c0314ba30145fc81b317c501ae0fd855304b60a8c035426fa3ca4cea01fc255007d095e090801a84a7000414a423fa2c6422c181914a847314bc738922f0f6613d440c422d8002175a115c5cf094d048604693b4805700ac090422789a2218a0dec1bd03b5084e0008c52828b0ddc0a2420d9eee419488d80370a621f7c11c91130ea247a44138560827b04f45de409b81360832102c09b0a1104f604d813c80a7026c029414581360512058c09b0161041604d81048407026c1e9410d813604320f9c09b04e1077604d854c8363026c0d841db81360bba0dec09b064506be04d84d48343026c1394183813609ba0b7c09b0455052e04d8204814b026c052413f8136076a032c09b00c904d604d814a824f026c09340d78136035a08ac18f026903de067818281eb026c0d0802501e9009e04d802681cf006c13440e582520bf45ae40e38a6a08bc303889f0a3a1a4434c815a80f74ebc13f81f280c3152c0308045045214ac1e18d9506fa467c99187b10b0e0a3437b91a10e92211c1f3818704863bec1a382df02de1dbc72a4057817e2e1a015c0570002045405c807b20da41d483985cd01ce09ac00080e900ba00ac14c82650ebe2fc448b8c2c80f70004072822701c6039c08a805704a6158c13f827b04d6175c074805d01ee01ec6b88f811efe3df47bd85cd078e0ddc0158f7504ca3db45f88c2d0a82483c77d8429102e207c40d87730e921f8441185fd0bf211642c786dd104903962968527228501ee02b8001022a06bc072807b00aa00ac85e407b8002015c0d780e500f644ea072c001022a03dc072802b2172399489040e5806e03dc2e684670592038c07380e504f609ac00080e903fe035402e83770056099485b813f161a2fc460682ab0eda1e349e78c468057026c129850b03e200aa0d7c09b022a015c129850b000207c48a181af00aa42ec015c02b037906be07b85bb224d01ee01b805704a6144c2818563000203dc03d8a450e161c4441187bb1042365489485cd0b1e13bc33d861d0c6244aa02bc11500ae039c247811505aa13e402b800101ee019c02a81af20ea16ec16e41af80aa150407b80370a4e01ec52687070e22468441087590aba0c5c1a3835f0521019e000806680af045416a800101ce07e407b80cf03ba100402b81af05b907761348265042611bc12b41af8b76517c2999074828308841ac40dd8c6e1d4441383070ca21a1c165407d861a01f204dc289017208fa049c05d1619014629485f5006a04948e28a310d0219f43d880510f65024602183c30bea04a410183d516722d74340867d0f621edc10581af0246209c1718141280a05ac4c9863b0f321e743cb878d03d6205419280930aca0772028c2cf0122082c0918141031a0b8c2fa8129045a010c1e180dd06ea15a43a4805104f214ec2db405180a2026c37a40dd8c760e8c0b58129045a010c1e187990f3a1e5c3c6884503d6205479d8fa101ba14ec2e18565055216aa145cc311b210a1e2fa872084f31d044258fa0824b049473842038a5218a493383d480fb01041fb940700fa1d4a0dec17f250902be10181bc813b02bc04e40a38422028a08dc08d023509d61d5832c84c314841a24193a3de064a109c27904d1045e109811684bf100c1b9425d90ca2ab212cd17f0a3a093c17a425184da48320f3c6db03cd0936000901c847b0bec0fa423595da02a420d423187220e641d3854c8097012c9a24225a4be0ce210cc00108563f0c14b913e832319a4170819082ff039c0bf421581d60a6a0dec0ad037907ce21f82b70881031ea13841c801300240c2402b80a609a2004c00901720234015823f00a500ae00494330d3a1a541b1808d07e209cc8fb4009811a09a400084cb00120e2c043802b01563b2423a841502f900ae02e802a805309a415f40098d3a1a5404685950b3a031c066841507e20024117821502b61694204942a801302341f883db019e105406680c70b3a165434e86950172132c2c280290816002413991f70721002607b83a700121f940f982191db609446bc40298052098449389331282230413682751729086602e82d906860d343738bb7069633d468f834916d1085692f8acb09124652015cbff1602300c6028bfb005602f2082c1db0209079e2d3858b03cd084e02e8230841b0dfc09e42018a6200dca3041f5800244220e7c3e907520d441a78b24837b2ef415b8126837314c41848623047106de28d8143083106ce136836a834b0e640cc8392820b0e0c08241a383462aaa0cad115201e3ee488590fd109e446a0aec5f5025205720c4c2150c720d5467040818102005a0c2d2f9002e04720c1c01723cd05fe00b812082ef05dc37390a082ef31043708c42828f0bc41798025028d) (ReplayFast.packedGroup 6 0x5761e0911120da4c8c18482d682a7194411c415185f239fa0a7c01b0845052e0468053011a01741f88b2123ee0d8a0a0d0750606441a09cc3410226324a093c04508ed010602180411ec9045e14b906a82270c2411e410f83f20e7a082c001201d04062aa8073035d02761a08199000a02741c940ff87da1544112409d820203fc1a080072332098c127823b0332000402e884316e647ac0e780d9033a164c04e836f02860bac1c3826b04fe0aac1568771240a1c743d18269272a01d4089844b022e32d41a98d1482030d040cc8b2881ff0d040cc808681b74d5c06d40f5827237a2076d3470905034e0009147051a435201bc037145d027e891932320dd026e0558292812f4d1c216407780020b42037c0a901fd007e350869b0d4601dc00f809701360cac199936d04c62994043806f0521025e34d86a3003e1a4c35080770c5e023430382330fa21dfc04b832704ca0fc41b181a123ed025e04686110d96017419e815b29ad007e350801e80ef50641c583770d4201da00fc01f18c1011e2b393b106a20b9a00fc62f0c0e001421782f501be1a8c34d8693046610641fc801f070a2b0c1f8401f846607cc28783f0800b00140238121071e0e341b18097003e021c888801105221cdc076401f90b607a41ee801e812f11948d740058d420012013c02704c5011e00286a1008d01e688390750602406a023c005008e01e4316862f09a20484001838f012e0b9c20c8405025a034c03d807786ba01da04bc3e3071a4d4a023c097000201e4090838f008e210c4968829089e0d541a88b34808f001404b8001008e04841c7809d0c2a027c0a84051845a0142048c22d012103be116924481d708b440840db845a1d0a065c22d03d502de1168824815f08b44074097800a0e3c03c8001024202741b781930f561c743d3878d008e185404b809b0c6633844148d5515be10b405c8cc327e6326c06a81e5040e2fa467c4097800a0e3c1b7800100f213440238121013a185404b809f90523384319809b8d361a4c0934097813a0dbc0c987ab0faa1c7404f861519c21acc04d8a3b012e2d6204fcd5515be34d426d92b9163d026e30a8ce103121acc6958acf012f036c95d407983d2011e00281210006011c2dc85b50141011e003809700f209a402382630d7a1b2c090838f154e0e341488b29039a49bc06480f5066d025e03c8263071a2b645554079871a001409080030f8601e41ee8aaa80f3001409080030f8607340e3812100f2099404b84d880f3073409081c7071e011c032816f000601e204bc2651112029413a403f807e0a0c833403f808a0104808400589a2025c2cd8005071a09bc0028121007e0e3ca208a690365025e002803f02420e3c0d68863071a07a4a20809723ca085204bc005090501de5948290800b001403b406b88ba0cda002c03f071a10cc04b806b000a048400180b709fa08141344097871a00fc2198121071e025ca20806b0ab204841c7806b000a0b9c2b381d109560d44414403f80d6001493784d101360e3403580010b7a16cc4318121071e027c59491110ace167401f825d02c60ed204fc06b013600041c78b29000a092415c84d1071a16f42d981212222159c0d8803e8137026c268806b000a4dcc123924d071a132204dc09b071a027c0e884d10242000c21092350bf646b204fc38f1652026c03580012232446c807910b0a5249dc3dd875507ee419204dc38d09a20014264824b01de00141c684c90492048400185fb0361025e2cd94f903d101ae1c6809723ca01ac99d409780d600040d68257042901e6064810080d7095c035407783a2108a002c077000a0e3c03c8097071a07440e581c503ba027c06b80af0caa2d8c19a809a813f0e34002807703a201e41c780af015a195204bc07700f20014090838f071a07440e581c5012e027c057c0870955027e00b86cb00022dac56c82a1010e445c8598f77242a442a04bc5710d8a1af40008d05037a217c255811108662e8c9c0856702a501e6090801b00ef0014035c1d3071a07440d1401f810e0a42002c38f071a001434f86ed0002048412a8157010e05940a94005800a007c000838d02420e3c03c84d11c9601ac03b86cb15b2006c19e40778caa009400e81dd16c6052c27f8087032901ae2688005002e3d2c03c801f062e000443186a7086211e404f807700d501e6002801f0002022400b848504a60c5c000838d1e9601ac0ab8077061a14548f28f93209e3d7c114854120de025c02a80cb271901ae000838d071e19ec0d68bfb18062fe49ca87a30f2a01e414380ae800b000400f838f02420e340e681d500d601dc05c83170cf606b45fd8c0317f2087437593950f461e5403c80af0002001409480eb20e209f48a04005849a3f9c80c83cb106e20f40918755000a20fa075c001025203ac8a2810f20ed03ae09485f50c920a1c0918041106e21ac14f40af83ea4034831853107ee06d43a881910dfd01e61c68bf905b647948f68e59180101de0ab8327015501ae05c800100d6218c35385e50cbe19bc2ec82bd00ee055c055830b05b6041406a807914c630446118c1f07422f9a03cc0791876310460b8aeb17e101e600083b30f461e5403c8c1514c2113c9f9407983c647b45f6407797f62fe460281e317c501ae05c8001000616140358bfb180629745fc8077043a)))) (q (q (ReplayFast.packedGroup 6 0xc00d802d0076005c02c84a9009a155403991950b661474270802508c602d4074403b805a0064014c017005100b600c801b2671006602e85c100360fc40058019082a00ec0008047005a404480984a52031011e8869117094a442a016c02d20d229e488e402d805a129453c9072805b022c893802d20cd006600c801b07e2005c131808500ba002c2c9859b0b32000c03686f1077e2d4404480ed168607b40f781a50156146402381d880db164c2cd801b000202ac239847b01c605f404e839a80330174644801b07e2002c2cd8075003200040624019817a466402e847308f6128c000829301fa01c404e8019037e0404329806c820b101c208805d0006164c2cc801b00b2155428e80730b36138408281f703de3d0c788839a820b164c2cc805d0006006c02c85550a3a0764175825d04d20ec2074c41b0b26166402e8003003601642aa851d00e6166c26683ed153e169422982ad256207e407483968053105400d802900b100be1298651005d040654b8a91095e2a3a07dc62d02e103de2468aff05ee12c45c54091860a0242079c0ab1d920192020c0411fd903c603d81de81db4ac494480fa81d345fc08440a38146085c0fe40e187f21062044c6f1081901fe1588d4a80af12bc1334045801a3014022835316190116070805718923014006861d188201fc536821b161a0e542578c3b008a1e7c61a4045988201fc0088089008903860068c2300ae312403f8a6d180a1e0461a4057961a525403f800514da015c62086ad01c2041494580e881c3310426f807f000a2e1c006814d18761ab40bb8a6d04360d8c1c586ef182e1df40c68c2d0376480ca80407f80fe038461140e9801a52549968c3481c3088c00b8093801200aa03fc00100fe2e1c620809312aa3122049cc41075e4e5492587a70f561cb439e904700fe2e1c2588c3b0dd603841d78093180a1ab41b18b8f0fa6041403a80b908ea39248d540e1875e12b40009047023101fe26f807e81af140c2898575039102fe3dd80bf16c9006e004801a819f1734034400981ae061406780090735035e04683f101ae017418980e081af052c004c0d70011038659091f681af1a8402e811e81a303b420d40cd87e2002c00d8001019302ac062c09b00463a0c03840c1802e0fc2044c01b0b0a000c25f80e125a2100c2f892a50d5606dc6248bf1182e4a041368437170d011625f8468807300e40228f5e80bf034c83b4021863213ec010404980722dda01bc045006d011e1178258805f0004044400b802e02141f7800b08ea006c001847f08fa13f40b09347005e0fd40028e57046a000403484ab013a011c0b8838900bd00be72b81a708362bb4000806900ca12ac04e85668017012423a801b002e11fc0ac88550b8a11f41f7937104c600bc0f8800b1e221fe2005c85526e20004005402f88ea1174001802f026a072c23e847f026e0304000854f06e2050c00540c18836111432e8b810d864fa4118400b80d20194272856701fa008c038833f018201ec10f81530015023e0388651004500b629f943f0c6d0036621802d018a04740628c4b005a2e24000800d188e017453780bf27220322006c0c5189600b45c486dd098a0844088858b038211241118c2f023605fc04680e92422023c5f980b9019a079c0e18c19187a097c201800d01e21cfa062c0d1018a05dc623802d1712084407984ad02761aac617844909da035c40540f381a203140bb8c47005a2e2410880d7101613a206bc7ad16aa0e2c61240d1983200040628c471282132c0688c25272a1eac3d080d701c230bc22484dc81c3132c42e40d7805a2e2461e813b022a4bbc05c83f30835034660c80c5188e00b45c489410dde042c0e08449044630bc0bf808d0efa2fcc9088c3d01720942062c05d14de00b45c480bf0002301c617934f0e361ea438b920104224e54612838b1832063408981ba805b04c40688c4700ba29bc06b844b185e00b4612821d051e1eac0628807187a12bc0b440d7805a137461240d1800204840e08068805b00b40998a6f0382112c62380c981c230ba016c02d0246311a016c13102722fcc07b8a6f0436088401680b901a203241578c2f01e64ebc2218101080a4a8c161402d961e04e45f980f714de1b9c1108941213612b42578389187a043c0cf80d703ae3d0c0b38149089a4a041a0802c82732ba41c48c18826701746238449259230ba091c05d14de1bc4000812300d104c60028c4a8247112c9118c2e823b309462184c50002492a089cb0f03362e22088c211096a162c10986b113fd00ae015811c81030e4c002839080cb0444089827720ed00ee0ba850d1f3200ec7f6401d827208fa009c01d002620c404086fd00c9002e256800b082a3b240be400ba226442c88d84ad1f7212ac31f87b12342048c3de87e3026610cc91a86550542443c0be8025093a160c02f82f1001613cc282860b062e091485982b503ba06940984133a2360d941bb90fd022204ca028c30500a1042e0008068812f14fc2e6849080d3025c89e847f00d1025e836815d0c2a025c085847d012e3df48368201222218540b182c51d9204740a74163a0da36b4890415d8ea61ee404b8f7d15ae448204bc09720da0574034d06d202e01a418091010c0e007c9128c6b085a3b74198415da24215249914097811a44840ae801b012d) (ReplayFast.packedGroup 6 0x5cc01e802124261eec3aa8041a87600a60148068805b00b45af8478805b01dc1e28001001200b40bd93cb007a00840289487086100f6555800500621adc1cc8147044202c2016c3c500020024002802d004200c418f81a2805b00140168001087604a401e82e51f2500f605f83d4807701742c58058807311f497140218002008201bc001067d00be57e858b00c100b603a858b010d008683182971f6d007e00081171f7d001600f80030002001426580bd013a038400d401f8006078200ec01d000a00f46ac844f00d10076002806a8037005400cc00d04d100560018009001a01a401d80830b9a41cc0448019060e0102006c01b001201a41f8800d1ebe419c83980390b9a0124821801520e6006c004906724261ecc37d85cd04c20074277861d005e41da00ac00d00d2006c00490671ebe41cc2e68049208600e490987b30df6382453a834104c2124427786d909ea14f429d8015004219f483880b708fa1e4c7f38f3b20c60c841938084802b1b64704801b00120d0483b8657108202bc33f847b20e1003600f9323003600240068015003e01a42e683f107b629d41a08f791d164044569874b0ea21d343f188270df600b42778d910db213d429e853b006e21ac33e807d224a03ac0bc84710166035a01bc34100e60194023806c803f006c0048069002a1734006803707e200ec132801d08b60f1416383270355007600d80090b9a0d04909826109221ec43d984f50a7a14ec3f186fb0fb613bc30e86d90cae00744248841100e11cc92f842506d2114410d8ab700ae19fc0578ddf0abe3a7a00ac00d00360024893932303520a9400f8c6b279a3b7427c4007800e0052005c007001502460038506811f001c0c0408d800e024a045c0070115021e0038086810b001c6554081800e2f5a03fc0071a9101e60038b6c80bb001c02e4073800e2cd2036c007199101960038cd480c3001c57c405b800e2d9a02ac00717bd013e0038bdc808b001c5ba4043800e354201ec0071ab500d60038cce8067001c5e9402f805e012c0e8802f8036150a013c54700d500768a280ab003a001c00d8009019e011200ec0ab20ee055c00d8009052e3f2400d80d303560ddc02a401980d200742e6804e801b0064044817307de006c0048297078a4f347de800d1f49006600d8089003211fc218401980120a5c00c8fb90612009a00cc61500124f3403b8297003208dc01340198012083c01880f51f76051c00c8fa4805701ec576402788ea11f40049323224a448c34387df007a02247dd4009a0ea44a4991800908fe451c23e81411d92108a004d143050a0024894901b1f0249dc3dd8755004e451c5cf9074804f41d414280092252406c93b87bb0eaa00cc7c08035107e01e43038027005e406c0048f81050a44a493b87b1234200cc85e826500b61d62013c02b006600247c08fc70062009c71b90bc805744a4019901b20ea12848a380a700f2181c021802b006238da021d01b225241d42509147014e01e43038033005600be71b8327073a0d741c480bc80570a1400491291f02399485e4009a0360fbc894803300d244bc021802f228e00ac0b990bd20ea450c00b87b10f761bdc8d087550fea090c0c3883f22660c5c150807909820d74303835707764adc17980a5001101561ab8080806741d4894901b14f24462017d1c50f761d541fb9074805744a480d804322860a141ec40278a8203e40818107006601541148ead050a44a41e1919f10a62ddc05d86e10f6246843ac824102d64bfc41688330f1a032c571812f01290076134803a802b01b45d48209171900462948090801b08ac030400b9ab2355403f807280070004006867b0006006c2ce85950022098c34e869502b602142f7801b04d2002c0558293007e018c01181250372419a008c015003603ec013400d8002005408f801b0192000c00580de8007000c00a811f00061a6400685950141003600a810d03420302001c0030002006c00680630b3a11d400a86a50d3a01a406880c1002210e405a813f00ca0232001c001003600540068063011e11f4044800307d6106c0348403080e0314046802b003a4454702802e811f000400a801100d1018e04d80ab011d000e066800318f9010681b901900c601a201bc127006e010206bd4372245002600494828007000c06b40a38012028a070c00301c1012e004804a81a3002406840cd80120332037c00900dd038e004860481bf002407340c5800613f205ec009085d02d6001812c8143000c050409d8012037a049c00902a902360048164811700241eb401180120042044c009268d021e0048a3c810b000c28e407580122902039c00915bd01b60048a4680d70024573405d8012295202cc00914b1014e0048ae0809b002456d40038012000a023c6e309150026046800900a6011c04682230125011e1b18009811a09a4004402b81ee30fc17b8c38801300240238223011a00aa023c00900ba0114000810b010e020a01dc007008900b62e6874f0e9a208c37d828a805341cc821907520ce00962e68b76800f00540034019862e0542005c0090015005600d80192672164c2cc805d0006006400d801700b2155428e84a90b6646540398029005a2dcc0748025002a00ec14082eb020a03fa01dc01700360d8402c402580d6009405a8462805b00642c9859900ba)) (q (ReplayFast.packedGroup 4 0x9a403780c7264638141664011800211fc23d8473007e00540078001001209a41f78069002213e416e80970801004605480c3002100560078001002e0052008c26907de00ac20c400f803a0ff40238431003a0ff40008aab002202b406a83c50876002429583c324261ec43dd87b70f7a1f8c393882716be11e4055815f004200c470282812312007c2b181a308e200dc14b800f01323824821906f045217cc533812b238250dc5e284970e921a04783820b02da18e42a280ee803b2aac00881f103fe04f415b8001078a002400280270042007403b94870862014401c8478803b3f7c0b98001001200145558011056e07c40ff813d004e00841e2843b24261eec3aa801d086211fc0208478804f02440a2401d80020f1421d9435005100461e28aab04d60004004802d086200741a0803d16be008423c815726463e4c7048010803b0ff401387b7104e00741fe80270f6e209c0008009005a10c41e2852b0d0e086423e84710156027c0248bc4804f00041e2843b2426002200ec02d086200140008057003a0b2c01383091f25015e0168431009319447ef402d805a0ff4023c47f08f200041e2843b001214ac555847b08e608649098a790f623e4c541906f0f7a1f8c072812b093a0084702801e805b3f7c23f8479005a00041e2843b0012) (q (ReplayFast.packedGroup 3 0xfbc0348019000a176403d806f083203841878aec800f00040064005801e000403480b900120014256841303aa12fc003802f0016011400f8b708017162c03c84e700b5001e00e858b000e020403f800b06220192003c0a3068205a44008839004200cc332804f2466001c221808a80431b74a768bb7006900760468443003a007c0218055011e2eda00fc5d1089e00ec5db804c803b028c5ed80531a9a32740c783a501b2036c0b68d448033000400f80088023003c00080090022022423d803f08e600740348019083205cc1f780f1003f13e416e802500cd00760088001002e003200ac00f0522038c000910b20ca) (ReplayFast.packedGroup 2 0x3001e001c0ea804b0002003c01f801b001e001c0ea801100020014079801700de005427c805f02a60b72003c00f01120044000800f000a03cc00480fd013600fc0388063004608e483380dd20210016000800f011200fc003801302e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35657 : (runProg 6 (evenMask 217) (s35657,get4 s35657 0) p35657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h94 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7067,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4703 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R (R Z5230 u20 20) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z6168,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z173,(R Z3982 u20 20),(R (R Z7224 u82 82) u116 116),Z173⟩,⟨(R Z1074 u86 86),Z4810,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),Z5463,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3188,Z6348,Z3188,Z3188⟩⟩,⟨⟨Z363,Z4146,(R (R Z7494 u88 88) u104 104),Z363⟩,⟨Z1296,(R (R (R Z4923 u20 20) u76 76) u90 90),Z1296,Z1296⟩,⟨(R u113 Z2525 113),Z5684,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z6562 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z588 u44 44),(R Z4404 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,(R (R Z5067 u20 20) u107 107),Z1490,Z1490⟩,⟨(R u113 Z2745 113),Z5994,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,(R Z6804 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,(R Z7097 u98 98),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4726,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z5264 u20 20) u112 112),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z2986 u42 42),(R Z6200 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z212 1),Z4008,(R (R Z7277 u82 82) u104 104),(R u1 Z212 1)⟩,⟨Z1129,Z4833,Z1129,Z1129⟩,⟨Z2326,Z5507,Z2326,Z2326⟩,⟨(R u94 Z3221 94),(R Z6379 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4198 u20 20) u90 90),(R (R (R Z7524 u88 88) u98 98) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1363,(R (R Z4962 u76 76) u112 112),Z1363,Z1363⟩,⟨(R u49 Z2542 49),(R Z5747 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z6615,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R Z4446 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5101,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,(R Z6036 u82 82),Z2806,Z2806⟩,⟨Z3613,(R Z6915 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7172,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4750 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z5307 u20 20) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6232 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z4054 u20 20) u76 76),Z7331,(R u22 Z264 22)⟩,⟨(R Z1180 u88 88),Z4856,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2380 106),(R Z5563 u90 90),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3252 127),Z6420,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4246 u20 20) u124 124),(R Z7563 u88 88),(R u65 Z449 65)⟩,⟨Z1394,(R Z4988 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R (R Z5857 u107 107) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z6703 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z696 u30 30),Z4510,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1659,(R Z5146 u124 124),Z1659,Z1659⟩,⟨Z2859,(R Z6076 u104 104),Z2859,Z2859⟩,⟨Z3645,(R (R Z6952 u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R Z7201 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4772 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2104 u42 42),Z5438,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3125 63),(R Z6296 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4106 u76 76) u112 112),Z7422,(R u15 Z320 15)⟩,⟨Z1254,(R Z4900 u112 112),Z1254,Z1254⟩,⟨Z2468,Z5587,Z2468,Z2468⟩,⟨(R u63 Z3269 63),Z6490,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4356 u112 112),(R Z7672 u104 104),(R u106 Z492 106)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5044 u76 76) u107 107),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5890,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3528,(R Z6751 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z4628 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1785,(R Z5192 u124 124),Z1785,Z1785⟩,⟨Z2885,(R Z6114 u88 88),Z2885,Z2885⟩,⟨Z3694,Z7036,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7080,(R u1 Z7 1)⟩,⟨Z758,(R Z4709 u112 112),Z758,Z758⟩,⟨(R u102 Z1906 102),(R (R Z5234 u20 20) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3992,(R (R Z7231 u82 82) u104 104),(R u100 Z180 100)⟩,⟨(R u22 Z1080 22),(R Z4814 u90 90),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2212 u44 44),Z5487,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3199 u30 30),(R Z6356 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z369,Z4170,(R Z7500 u88 88),Z369⟩,⟨Z1303,(R (R Z4932 u20 20) u76 76),Z1303,Z1303⟩,⟨(R u113 Z2529 113),(R (R Z5703 u112 112) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6567 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4410 u90 90),Z618,Z618⟩,⟨(R u94 Z1529 94),(R (R Z5071 u20 20) u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u22 Z2762 22),(R Z6002 u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3572,(R Z6887 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7111 u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4734 u20 20) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1980,(R Z5287 u20 20),Z1980,Z1980⟩,⟨(R Z2990 u42 42),(R (R Z6206 u82 82) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4028 u107 107),(R (R Z7291 u82 82) u116 116),(R u65 Z226 65)⟩,⟨Z1148,Z4837,Z1148,Z1148⟩,⟨Z2345,(R (R Z5517 u90 90) u112 112),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R Z6391 u88 88) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4208 u20 20),(R (R Z7529 u88 88) u98 98),(R u1 Z414 1)⟩,⟨Z1370,(R (R Z4966 u76 76) u90 90),Z1370,Z1370⟩,⟨(R u49 Z2546 49),(R Z5823 u107 107),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z6640 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R Z4462 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5112 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6047 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z6930,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R (R Z7181 u82 82) u104 104),(R u65 Z63 65)⟩,⟨Z949,Z4755,Z949,Z949⟩,⟨Z2038,(R Z5311 u20 20),Z2038,Z2038⟩,⟨Z3073,Z6246,Z3073,Z3073⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4066 u76 76) u90 90),(R Z7399 u88 88),(R u102 Z282 102)⟩,⟨(R u22 Z1186 22),(R Z4879 u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2384,(R (R Z5574 u90 90) u107 107),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6440 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,(R Z4314 u90 90),(R Z7571 u104 104),Z459⟩,⟨Z1400,(R Z5004 u76 76),Z1400,Z1400⟩,⟨(R u49 Z2609 49),(R Z5863 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z6712,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z707 94),(R Z4530 u107 107),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5169,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2866,(R Z6091 u116 116),Z2866,Z2866⟩,⟨Z3661,(R Z6958 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R (R Z7206 u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4779 u20 20),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u106 Z2115 106),Z5442,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3137 63),(R Z6310 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4114 u76 76) u124 124),Z7433,(R u79 Z335 79)⟩,⟨Z1273,(R (R Z4904 u20 20) u76 76),Z1273,Z1273⟩,⟨(R Z2477 u44 44),Z5603,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3273 63),(R Z6538 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4364 u124 124),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z5049 u76 76) u124 124),Z1465,Z1465⟩,⟨(R u49 Z2707 49),Z5960,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z6762 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z739 15),Z4638,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1797 100),(R Z5214 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6130 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3716,(R Z7040 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R (R Z7085 u88 88) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R (R Z4714 u112 112) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),(R Z5247 u20 20),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),(R Z6182 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,(R Z3996 u90 90),(R Z7237 u82 82),Z194⟩,⟨(R u22 Z1088 22),(R (R Z4822 u90 90) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2301,(R Z5499 u112 112),Z2301,Z2301⟩,⟨Z3208,(R (R Z6364 u88 88) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z377,Z4178,(R (R Z7505 u88 88) u104 104),Z377⟩,⟨(R Z1310 u30 30),(R (R Z4936 u20 20) u76 76),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u113 Z2533 113),(R Z5728 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6576 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4414 u90 90) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5090,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2781,Z6022,Z2781,Z2781⟩,⟨Z3578,(R Z6902 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7135 u98 98),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1993,(R Z5291 u20 20),Z1993,Z1993⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6220 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u112 112),(R Z7307 u88 88),(R u65 Z237 65)⟩,⟨Z1155,(R Z4845 u112 112),Z1155,Z1155⟩,⟨Z2352,(R Z5529 u90 90),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6396 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4224 u20 20),(R Z7538 u88 88),(R u1 Z424 1)⟩,⟨Z1381,(R (R Z4974 u76 76) u90 90),Z1381,Z1381⟩,⟨(R u49 Z2550 49),(R Z5830 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,Z6660,Z3437,Z3437⟩⟩,⟨⟨Z678,Z4472,Z678,Z678⟩,⟨(R Z1627 u30 30),(R Z5125 u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2840 127),Z6054,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z6943 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7189 u82 82),(R u1 Z89 1)⟩,⟨Z960,Z4763,Z960,Z960⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5420 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3086,Z6264,Z3086,Z3086⟩⟩,⟨⟨(R u102 Z291 102),(R Z4074 u76 76),(R (R Z7408 u88 88) u116 116),(R u102 Z291 102)⟩,⟨(R u22 Z1196 22),(R Z4891 u107 107),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u102 Z2394 102),(R (R Z5579 u90 90) u124 124),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z6448,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z470,Z4322,(R Z7616 u104 104),Z470⟩,⟨Z1407,(R (R Z5010 u76 76) u124 124),Z1407,Z1407⟩,⟨(R u113 Z2634 113),Z5867,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z6729,Z3493,Z3493⟩⟩,⟨⟨(R u94 Z714 94),(R Z4538 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5181 u107 107) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2873,Z6098,Z2873,Z2873⟩,⟨Z3683,(R Z6975 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3918 u90 90),(R (R Z7211 u82 82) u88 88),(R u65 Z129 65)⟩,⟨(R u22 Z1027 22),(R Z4783 u20 20),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5451,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3154 127),Z6316,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4122 u20 20),Z7467,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z4910 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2511 49),Z5629,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R Z6546 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4372 u90 90),(R (R Z7767 u98 98) u116 116),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R (R Z5053 u76 76) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2727 113),(R Z5973 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z6779 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4678 u107 107) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z5219 u20 20),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2917 49),Z6139,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3724,(R (R Z7046 u82 82) u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R Z7092 u88 88) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4721 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5256 u20 20) u124 124),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2972,(R (R Z6194 u82 82) u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z201 1),Z4004,(R Z7264 u82 82),(R u1 Z201 1)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4826,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2313,(R Z5503 u112 112),Z2313,Z2313⟩,⟨Z3214,(R Z6372 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z400 u88 88),Z4186,(R Z7510 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z4955 u76 76),Z1343,Z1343⟩,⟨(R u113 Z2537 113),(R Z5740 u107 107),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z6596,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),(R Z4420 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5097,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u102 Z2791 102),Z6030,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3593,(R (R Z6907 u82 82) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7156 u104 104),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R Z4746 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2015,(R (R Z5303 u20 20) u112 112),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z6226 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R Z4044 u124 124),(R (R Z7313 u88 88) u104 104),Z247⟩,⟨Z1174,Z4851,Z1174,Z1174⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5539 u90 90),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),Z6404,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4238 u20 20) u112 112),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z4978 u76 76) u90 90),Z1389,Z1389⟩,⟨Z2594,(R Z5835 u124 124),Z2594,Z2594⟩,⟨Z3454,Z6672,Z3454,Z3454⟩⟩,⟨⟨Z689,(R Z4498 u112 112),Z689,Z689⟩,⟨Z1631,Z5140,Z1631,Z1631⟩,⟨(R u127 Z2849 127),(R Z6064 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z6947 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R Z7196 u82 82),(R u1 Z100 1)⟩,⟨Z966,Z4767,Z966,Z966⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5428 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3095 u44 44),(R Z6284 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4092 u76 76),(R Z7416 u104 104),(R u15 Z308 15)⟩,⟨(R Z1207 u20 20),(R Z4896 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5583 u90 90) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z6472,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4348 u107 107),(R (R Z7645 u98 98) u104 104),(R Z481 u42 42)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5032 u76 76) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2652,(R (R Z5871 u112 112) u124 124),Z2652,Z2652⟩,⟨Z3500,Z6746,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z4546 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5188 u112 112) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2881,Z6108,Z2881,Z2881⟩,⟨Z3689,(R Z6999 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z152,(R Z3976 u76 76),(R (R Z7217 u82 82) u98 98),Z152⟩,⟨Z1064,Z4802,Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z5459,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),(R Z6338 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z354,(R Z4134 u90 90),(R Z7486 u116 116),Z354⟩,⟨Z1287,(R Z4918 u76 76),Z1287,Z1287⟩,⟨(R u49 Z2517 49),(R (R Z5648 u112 112) u124 124),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,(R Z6556 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z576,(R Z4380 u90 90),Z576,Z576⟩,⟨(R u94 Z1479 94),(R Z5058 u20 20),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2738 113),Z5982,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,(R (R Z6796 u88 88) u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z748 79),(R Z4692 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),(R (R Z5223 u20 20) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6160 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3741,(R Z7052 u82 82),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7068 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4704 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5231 u20 20) u90 90) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2943 113),(R Z6172 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3983 u20 20),(R Z7225 u82 82),(R u100 Z174 100)⟩,⟨Z1075,(R Z4811 u124 124),Z1075,Z1075⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5484 u112 112),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3189,(R Z6350 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z364,Z4148,(R Z7497 u88 88),Z364⟩,⟨Z1297,(R (R Z4924 u20 20) u76 76),Z1297,Z1297⟩,⟨(R u113 Z2526 113),(R Z5685 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6563 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4406 u90 90) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,(R Z5068 u20 20),Z1492,Z1492⟩,⟨Z2750,Z5996,Z2750,Z2750⟩,⟨Z3563,(R Z6805 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,Z7098,(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4728,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5265 u20 20),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2987,(R Z6202 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z213 1),Z4018,(R Z7288 u82 82),(R u1 Z213 1)⟩,⟨Z1130,(R Z4834 u112 112),Z1130,Z1130⟩,⟨Z2342,(R Z5508 u124 124),Z2342,Z2342⟩,⟨(R u94 Z3222 94),(R Z6380 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4200 u20 20) u90 90),(R (R Z7525 u88 88) u98 98),(R (R Z405 u88 88) u104 104)⟩,⟨Z1364,(R Z4963 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R (R Z5748 u112 112) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6619 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z4454 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5104 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2811 63),Z6040,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R Z6916 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R Z7174 u82 82) u88 88),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4751 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),(R (R (R Z5308 u20 20) u112 112) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),Z6236,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4056 u20 20) u76 76),Z7341,(R Z269 u38 38)⟩,⟨Z1181,(R Z4857 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2381 106),(R (R Z5564 u90 90) u124 124),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),Z6428,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4248 u20 20) u124 124),(R (R Z7564 u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z4989 u76 76) u124 124),Z1395,Z1395⟩,⟨(R u49 Z2606 49),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3462,(R Z6704 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z697 u30 30),Z4512,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5147,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2860,Z6078,Z2860,Z2860⟩,⟨Z3647,(R Z6955 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R (R Z7202 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4773 u20 20),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2105 u42 42),(R Z5439 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3126 63),Z6298,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4108 u76 76) u112 112),(R Z7427 u104 104),(R u79 Z328 79)⟩,⟨Z1259,(R Z4901 u124 124),Z1259,Z1259⟩,⟨Z2469,Z5595,Z2469,Z2469⟩,⟨(R u63 Z3270 63),Z6492,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4358,Z7684,(R u106 Z503 106)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5045 u76 76) u107 107) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2700,Z5918,Z2700,Z2700⟩,⟨Z3530,(R Z6752 u82 82),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),(R (R Z5208 u20 20) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6116 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3697,(R Z7037 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,Z7081,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4710 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1907 102),(R Z5236 u20 20),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2953 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3993 u90 90),(R Z7234 u82 82),(R u100 Z183 100)⟩,⟨(R u22 Z1082 22),(R Z4815 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2214 u44 44),(R (R Z5495 u107 107) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3200 u30 30),(R (R Z6361 u88 88) u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z372,Z4172,(R (R Z7502 u88 88) u98 98),Z372⟩,⟨Z1304,(R (R (R Z4933 u20 20) u76 76) u112 112),Z1304,Z1304⟩,⟨(R u113 Z2530 113),(R Z5705 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R Z6568 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z619 15),(R Z4411 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1530 94),(R Z5072 u20 20),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u22 Z2768 22),Z6016,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3574,(R Z6891 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7116,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4736 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,(R (R Z5288 u20 20) u112 112),Z1983,Z1983⟩,⟨(R Z2991 u42 42),(R (R Z6208 u82 82) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R Z7292 u82 82),(R u65 Z227 65)⟩,⟨Z1150,Z4838,Z1150,Z1150⟩,⟨Z2347,(R Z5518 u90 90),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z6392 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4210 u20 20),(R (R Z7530 u88 88) u98 98),(R u1 Z415 1)⟩,⟨Z1371,(R (R Z4967 u76 76) u90 90),Z1371,Z1371⟩,⟨(R u49 Z2547 49),(R (R Z5824 u107 107) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R (R Z6644 u104 104) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z669,(R Z4464 u124 124),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5113 u90 90) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2829,(R Z6048 u88 88),Z2829,Z2829⟩,⟨Z3618,(R Z6932 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7186 u82 82),(R u65 Z66 65)⟩,⟨Z950,Z4756,Z950,Z950⟩,⟨Z2039,(R (R Z5312 u20 20) u124 124),Z2039,Z2039⟩,⟨Z3075,Z6248,Z3075,Z3075⟩⟩,⟨⟨Z284,(R (R Z4068 u76 76) u90 90),(R (R Z7401 u88 88) u98 98),Z284⟩,⟨Z1190,(R Z4881 u124 124),Z1190,Z1190⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z5575 u90 90) u107 107) u124 124),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3257 127),Z6442,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,(R Z4316 u90 90),Z7574,Z460⟩,⟨Z1401,(R Z5007 u76 76),Z1401,Z1401⟩,⟨(R u49 Z2610 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6713,Z3488,Z3488⟩⟩,⟨⟨(R u94 Z709 94),(R Z4532 u107 107),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5170 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,(R Z6092 u116 116),Z2870,Z2870⟩,⟨Z3663,Z6969,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R (R Z7207 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4780 u20 20) u112 112),Z1023,Z1023⟩,⟨(R u106 Z2116 106),Z5443,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3139 63),(R Z6311 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4116 u76 76) u124 124),(R Z7449 u98 98),(R u79 Z340 79)⟩,⟨Z1274,(R Z4906 u76 76),Z1274,Z1274⟩,⟨Z2478,(R Z5604 u112 112),Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R Z6539 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R (R Z7752 u98 98) u104 104),(R u15 Z518 15)⟩,⟨Z1466,(R Z5050 u76 76),Z1466,Z1466⟩,⟨(R u49 Z2712 49),(R Z5964 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3538,(R Z6763 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1798 100),(R (R Z5216 u20 20) u107 107),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6131 u98 98),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3718,(R Z7041 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7086 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z4716 u112 112) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),(R Z5250 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,(R Z6184 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z195 1),Z3998,(R (R (R Z7254 u82 82) u98 98) u116 116),(R u1 Z195 1)⟩,⟨(R u22 Z1089 22),(R Z4823 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2302,Z5500,Z2302,Z2302⟩,⟨(R u94 Z3210 94),(R Z6367 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z378,Z4180,(R Z7506 u88 88),Z378⟩,⟨(R Z1311 u30 30),(R (R Z4952 u76 76) u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2534 113),Z5729,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6580,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4415 u90 90) u124 124),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5091,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u102 Z2782 102),Z6024,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3579,(R (R Z6903 u82 82) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7136 u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1998,(R (R (R Z5299 u20 20) u107 107) u112 112),Z1998,Z1998⟩,⟨Z3018,(R (R Z6222 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R Z7308 u88 88),(R u65 Z238 65)⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨Z2358,(R (R Z5530 u90 90) u124 124),Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R Z6398 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4230 u20 20) u107 107),(R Z7544 u88 88),(R u1 Z426 1)⟩,⟨Z1382,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2551 49),(R Z5832 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3445,(R Z6663 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z680,Z4482,Z680,Z680⟩,⟨(R Z1628 u30 30),(R Z5134 u112 112),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u127 Z2841 127),Z6056,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,Z6944,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7190 u82 82),(R u1 Z90 1)⟩,⟨Z961,(R Z4764 u112 112),Z961,Z961⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5423 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3089,(R Z6268 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z294 u86 86),(R Z4078 u76 76),(R Z7409 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1197 22),(R (R Z4892 u107 107) u124 124),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2401,(R Z5580 u90 90),Z2401,Z2401⟩,⟨(R u127 Z3262 127),(R Z6456 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z471,Z4326,(R Z7617 u104 104),Z471⟩,⟨Z1410,(R Z5011 u76 76),Z1410,Z1410⟩,⟨(R u113 Z2635 113),(R Z5868 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z6731 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z716 94),(R Z4540 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5184,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2875,Z6100,Z2875,Z2875⟩,⟨Z3684,(R Z6979 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u65 Z130 65)⟩,⟨Z1038,(R Z4799 u90 90),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5452 u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6324 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4124 u20 20),(R Z7472 u104 104),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z4913 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2514 49),(R Z5640 u107 107),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6547 u98 98),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u90 90),(R Z7768 u98 98),(R u79 Z555 79)⟩,⟨(R Z1470 u30 30),(R (R Z5054 u76 76) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2731 113),(R Z5975 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,Z6791,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4680 u107 107) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z5220 u20 20) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6144 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,(R Z7049 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R Z7093 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4722 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5260 u20 20),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2976,(R (R Z6195 u82 82) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z206 1),Z4005,(R (R Z7274 u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4827,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2314,(R (R Z5504 u112 112) u124 124),Z2314,Z2314⟩,⟨(R u94 Z3216 94),(R (R Z6375 u88 88) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z401 u104 104),Z4188,(R Z7511 u88 88),(R Z401 u104 104)⟩,⟨Z1355,(R Z4958 u76 76),Z1355,Z1355⟩,⟨(R u113 Z2538 113),(R Z5743 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z6598,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),Z4426,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5098 u112 112),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u102 Z2793 102),Z6032,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3594,(R (R Z6910 u82 82) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7157 u104 104),(R u1 Z40 1)⟩,⟨Z917,(R (R Z4747 u76 76) u112 112),Z917,Z917⟩,⟨Z2019,(R Z5304 u20 20),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6228 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u22 Z250 22),Z4046,(R (R Z7317 u88 88) u116 116),(R u22 Z250 22)⟩,⟨(R Z1176 u88 88),(R Z4853 u107 107),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5540 u90 90) u124 124),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z6410 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4240 u20 20) u112 112),(R (R Z7550 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1390,(R Z4980 u76 76),Z1390,Z1390⟩,⟨(R u49 Z2595 49),Z5836,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3455,(R Z6692 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z692 u30 30),Z4502,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1644 94),Z5143,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u127 Z2850 127),Z6067,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R (R Z6949 u88 88) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R Z7198 u82 82),(R u1 Z101 1)⟩,⟨Z967,(R Z4769 u20 20),Z967,Z967⟩,⟨Z2083,(R (R Z5429 u90 90) u124 124),Z2083,Z2083⟩,⟨(R Z3096 u44 44),Z6288,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4098 u76 76) u107 107),Z7417,(R u15 Z309 15)⟩,⟨Z1235,Z4897,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5584 u90 90) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6482 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4350,(R Z7650 u98 98),(R Z483 u42 42)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5033 u76 76),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5872 u124 124),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3505,Z6747,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z4548 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z5189 u112 112),Z1765,Z1765⟩,⟨Z2882,Z6110,Z2882,Z2882⟩,⟨Z3690,(R Z7018 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3978,(R Z7218 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),Z4805,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5460 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3177,(R Z6339 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z356,(R Z4136 u90 90),Z7488,Z356⟩,⟨Z1290,(R (R Z4919 u76 76) u124 124),Z1290,Z1290⟩,⟨(R u49 Z2518 49),(R Z5650 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R Z6558 u98 98) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4390 u90 90),Z579,Z579⟩,⟨(R u94 Z1480 94),(R (R Z5059 u20 20) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2739 113),Z5984,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z6798 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R (R Z5224 u20 20) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2929 49),Z6162,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3746,(R Z7054 u88 88),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7069,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4706,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),(R (R Z5232 u20 20) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2946 113),(R Z6174 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z177 100),(R Z3984 u20 20),(R (R Z7228 u82 82) u98 98),(R u100 Z177 100)⟩,⟨(R u22 Z1077 22),Z4812,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2203,Z5485,Z2203,Z2203⟩,⟨Z3191,(R Z6352 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z365,Z4158,(R (R Z7498 u88 88) u116 116),Z365⟩,⟨Z1298,(R (R Z4926 u20 20) u76 76),Z1298,Z1298⟩,⟨(R u113 Z2527 113),(R Z5700 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6564 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4408 u90 90) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R (R Z5069 u20 20) u112 112),Z1493,Z1493⟩,⟨Z2753,Z5998,Z2753,Z2753⟩,⟨Z3564,Z6817,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R Z7100 u104 104),(R u65 Z28 65)⟩,⟨Z811,(R Z4732 u124 124),Z811,Z811⟩,⟨Z1977,(R (R Z5266 u20 20) u124 124),Z1977,Z1977⟩,⟨(R Z2988 u42 42),(R Z6203 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4020,(R Z7289 u82 82),(R u65 Z221 65)⟩,⟨Z1135,Z4835,Z1135,Z1135⟩,⟨Z2343,(R Z5510 u90 90),Z2343,Z2343⟩,⟨(R u94 Z3223 94),(R Z6388 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z406,(R Z4202 u20 20),(R (R Z7527 u88 88) u98 98),Z406⟩,⟨Z1366,(R (R Z4964 u76 76) u124 124),Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R Z5750 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z6620 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5110 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),Z6042,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z6918 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7175 u82 82),(R u1 Z45 1)⟩,⟨Z943,Z4753,Z943,Z943⟩,⟨(R Z2028 u104 104),(R (R Z5309 u20 20) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6240 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,(R Z4062 u76 76),(R Z7381 u104 104),Z275⟩,⟨(R u22 Z1184 22),Z4858,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u102 Z2382 102),(R Z5565 u90 90),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3254 127),Z6436,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4250 u20 20),(R (R Z7565 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1397,(R Z4999 u76 76),Z1397,Z1397⟩,⟨(R u49 Z2607 49),(R (R Z5859 u107 107) u112 112),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,(R Z6706 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z703 94),Z4522,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2862,Z6080,Z2862,Z2862⟩,⟨Z3649,(R (R Z6956 u88 88) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R (R Z7203 u82 82) u88 88),(R u65 Z116 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4776 u20 20),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2107 u42 42),Z5440,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),Z6302,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4110 u76 76),(R Z7431 u116 116),(R u79 Z331 79)⟩,⟨Z1260,Z4902,Z1260,Z1260⟩,⟨(R Z2475 u44 44),Z5600,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3271 63),(R Z6535 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4360,(R Z7685 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5047 u76 76) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2701 49),(R Z5942 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3531,(R (R Z6754 u82 82) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z735 15),(R Z4634 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),(R Z5210 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6118,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3703,(R Z7038 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3765,(R Z7082 u88 88),(R u1 Z10 1)⟩,⟨(R u15 Z760 15),(R Z4711 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5244 u20 20),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z3994 u90 90),(R (R Z7235 u82 82) u116 116),(R u100 Z186 100)⟩,⟨(R u22 Z1083 22),(R Z4818 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2295,(R Z5496 u107 107),Z2295,Z2295⟩,⟨(R Z3201 u30 30),(R (R Z6362 u88 88) u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z373,(R Z4174 u112 112),(R Z7503 u88 88),Z373⟩,⟨Z1308,(R (R Z4934 u20 20) u76 76),Z1308,Z1308⟩,⟨(R u113 Z2531 113),(R Z5726 u107 107),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,Z6571,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z621 15),(R Z4412 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1536 94),(R Z5088 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u22 Z2771 22),(R Z6019 u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3575,Z6899,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7129 u98 98),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4737 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z5289 u20 20),Z1989,Z1989⟩,⟨(R u106 Z2997 106),(R Z6211 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R Z7293 u88 88),(R u65 Z232 65)⟩,⟨Z1153,Z4841,Z1153,Z1153⟩,⟨Z2348,(R (R Z5519 u90 90) u124 124),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z6393 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4212 u20 20),(R (R Z7532 u88 88) u104 104),(R u1 Z421 1)⟩,⟨Z1375,(R (R Z4968 u76 76) u90 90),Z1375,Z1375⟩,⟨(R u49 Z2548 49),(R Z5828 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z6648 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5116,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2834 127),Z6050,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z6934,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3866,(R Z7187 u82 82),(R (R Z87 u82 82) u98 98)⟩,⟨Z951,Z4757,Z951,Z951⟩,⟨Z2040,(R Z5418 u90 90),Z2040,Z2040⟩,⟨Z3080,(R Z6256 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u102 Z286 102),(R Z4070 u76 76),(R Z7402 u88 88),(R u102 Z286 102)⟩,⟨Z1191,Z4882,Z1191,Z1191⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z5577 u90 90) u112 112),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3258 127),Z6444,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z462,Z4318,(R Z7596 u98 98),Z462⟩,⟨Z1404,(R (R Z5008 u76 76) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R Z5865 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R Z6714 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z711 94),Z4534,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5171,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,Z6094,Z2871,Z2871⟩,⟨Z3666,(R Z6972 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z4781 u20 20),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2119 106),Z5446,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),(R Z6312 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4118 u76 76),(R Z7451 u98 98),(R u79 Z341 79)⟩,⟨Z1277,(R (R Z4907 u76 76) u90 90),Z1277,Z1277⟩,⟨(R Z2479 u44 44),Z5605,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6540 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R (R Z7753 u98 98) u104 104),(R u15 Z519 15)⟩,⟨Z1467,(R (R Z5051 u76 76) u112 112),Z1467,Z1467⟩,⟨(R u49 Z2717 49),Z5968,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3539,(R Z6765 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),(R Z4644 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u107 107),(R Z5217 u20 20),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6132 u98 98),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3719,(R (R Z7043 u82 82) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7087 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4718 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),(R (R Z5254 u20 20) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,(R Z6186 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z199 1),Z4000,(R (R Z7255 u82 82) u98 98),(R u1 Z199 1)⟩,⟨(R u22 Z1092 22),(R (R Z4824 u90 90) u124 124),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2303,(R Z5501 u124 124),Z2303,Z2303⟩,⟨(R u94 Z3212 94),(R Z6368 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z380,(R Z4184 u124 124),(R Z7508 u88 88),Z380⟩,⟨(R Z1314 u30 30),(R Z4953 u76 76),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2535 113),(R Z5730 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z6588,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4416 u90 90) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5094,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u102 Z2787 102),Z6026,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3589,(R Z6904 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,Z7144,(R u1 Z37 1)⟩,⟨(R u22 Z881 22),(R Z4743 u76 76),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z2001,(R (R Z5300 u20 20) u107 107),Z2001,Z2001⟩,⟨(R u63 Z3019 63),(R (R Z6223 u82 82) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4040,(R (R Z7310 u88 88) u98 98),(R u65 Z239 65)⟩,⟨Z1168,(R Z4847 u124 124),Z1168,Z1168⟩,⟨Z2364,(R Z5534 u90 90),Z2364,Z2364⟩,⟨(R u63 Z3244 63),(R Z6399 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4232 u20 20) u107 107),(R Z7545 u88 88),(R u65 Z434 65)⟩,⟨Z1387,(R (R Z4976 u76 76) u90 90),Z1387,Z1387⟩,⟨(R u113 Z2572 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z6664 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z684,(R Z4490 u107 107),Z684,Z684⟩,⟨(R Z1629 u30 30),Z5135,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2846 127),(R Z6062 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,Z6945,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7194 u82 82),(R u1 Z91 1)⟩,⟨Z964,Z4765,Z964,Z964⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5426 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3092 u44 44),Z6272,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,(R Z4080 u76 76),(R Z7410 u88 88),Z300⟩,⟨(R u22 Z1198 22),(R Z4894 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5581 u90 90) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6460,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z473,Z4328,(R Z7630 u116 116),Z473⟩,⟨Z1413,(R (R Z5030 u76 76) u107 107),Z1413,Z1413⟩,⟨(R u113 Z2636 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z6735,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z717 94),Z4542,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5185 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2878,(R Z6102 u82 82),Z2878,Z2878⟩,⟨Z3686,Z6980,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R Z3959 u112 112),(R (R Z7213 u82 82) u88 88),Z141⟩,⟨Z1039,Z4800,Z1039,Z1039⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5456,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3163 127),Z6335,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4130,Z7478,Z349⟩,⟨(R Z1285 u90 90),(R Z4916 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2515 49),(R Z5645 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z6548 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4376 u90 90),(R Z7828 u104 104),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5055 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2732 113),(R Z5976 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3545,(R Z6793 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z746 79),(R Z4682 u107 107),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1886,(R Z5221 u20 20),Z1886,Z1886⟩,⟨(R u49 Z2921 49),Z6148,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3737,(R (R Z7050 u82 82) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R Z7094 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4723 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z5262 u20 20) u107 107),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2978,(R (R Z6196 u82 82) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z207 1),Z4006,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u1 Z207 1)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4830,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2318,(R Z5505 u112 112),Z2318,Z2318⟩,⟨(R u94 Z3218 94),(R (R Z6376 u88 88) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4194 u20 20),(R (R Z7522 u88 88) u98 98),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R (R Z4960 u76 76) u107 107),Z1356,Z1356⟩,⟨(R u113 Z2540 113),Z5744,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z6600,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z4438,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,Z5099,Z1553,Z1553⟩,⟨(R u102 Z2796 102),(R Z6034 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3595,(R Z6913 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R Z7170 u116 116),(R u1 Z41 1)⟩,⟨Z935,(R Z4748 u76 76),Z935,Z935⟩,⟨Z2022,(R (R Z5305 u20 20) u124 124),Z2022,Z2022⟩,⟨(R u63 Z3035 63),(R Z6230 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4048,(R Z7318 u88 88),(R u22 Z259 22)⟩,⟨(R Z1177 u88 88),Z4854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5560 u90 90) u107 107),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z6412 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u20 20),(R (R Z7551 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1392,(R Z4986 u76 76),Z1392,Z1392⟩,⟨(R u49 Z2596 49),(R (R Z5853 u107 107) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z6696,Z3456,Z3456⟩⟩,⟨⟨(R Z694 u30 30),(R Z4506 u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5144 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u127 Z2852 127),Z6068,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R Z6950 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R Z7199 u82 82) u116 116),(R u1 Z102 1)⟩,⟨Z969,(R (R Z4770 u20 20) u90 90),Z969,Z969⟩,⟨Z2095,(R Z5430 u90 90),Z2095,Z2095⟩,⟨(R Z3097 u44 44),Z6292,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4100 u76 76) u107 107),Z7419,(R u15 Z315 15)⟩,⟨Z1236,(R Z4898 u112 112),Z1236,Z1236⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5585 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6484 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4352,(R (R Z7670 u104 104) u116 116),(R Z484 u42 42)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5034 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5879,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3506,(R Z6749 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),Z4550,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,(R Z5190 u124 124),Z1782,Z1782⟩,⟨Z2883,Z6111,Z2883,Z2883⟩,⟨Z3691,(R Z7020 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3980,(R (R Z7220 u82 82) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z4808,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5461,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3182,(R Z6340 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z357,Z4140,(R Z7489 u88 88),Z357⟩,⟨Z1291,(R Z4920 u76 76),Z1291,Z1291⟩,⟨(R u49 Z2520 49),Z5651,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3321,(R (R Z6559 u98 98) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z586,(R Z4392 u90 90),Z586,Z586⟩,⟨(R u94 Z1481 94),(R Z5062 u20 20),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2743 113),(R Z5991 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R (R Z6799 u88 88) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R (R Z5227 u20 20) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2930 49),Z6163,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3756,Z7055,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7070,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4708,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5233 u20 20) u90 90) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2947 113),(R Z6176 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z179,Z3990,(R Z7229 u82 82),Z179⟩,⟨(R u22 Z1079 22),(R Z4813 u90 90),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2204,(R Z5486 u124 124),Z2204,Z2204⟩,⟨Z3194,(R Z6354 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z366,Z4160,(R Z7499 u88 88),Z366⟩,⟨Z1302,(R (R Z4929 u20 20) u76 76),Z1302,Z1302⟩,⟨(R u113 Z2528 113),(R Z5702 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z6566 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z591 u44 44),(R Z4409 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,(R Z5070 u20 20),Z1499,Z1499⟩,⟨(R u22 Z2757 22),Z5999,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3566,(R Z6884 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7104 u116 116),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z5267 u20 20),Z1978,Z1978⟩,⟨(R Z2989 u42 42),(R Z6204 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4026 u107 107),(R (R Z7290 u82 82) u116 116),(R u65 Z225 65)⟩,⟨Z1141,(R Z4836 u124 124),Z1141,Z1141⟩,⟨Z2344,(R Z5516 u90 90),Z2344,Z2344⟩,⟨Z3224,(R (R Z6390 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u1 Z411 1),(R Z4206 u20 20),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z411 1)⟩,⟨Z1369,(R Z4965 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2545 49),Z5751,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z6628,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5111 u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),(R Z6046 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z6923,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7176 u82 82),(R u65 Z62 65)⟩,⟨Z948,(R Z4754 u90 90),Z948,Z948⟩,⟨Z2029,(R (R Z5310 u20 20) u124 124),Z2029,Z2029⟩,⟨(R (R Z3068 u107 107) u124 124),Z6244,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4064 u76 76),(R Z7398 u88 88),(R u102 Z277 102)⟩,⟨(R u22 Z1185 22),(R Z4877 u107 107),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u102 Z2383 102),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3255 127),(R Z6439 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,(R Z4252 u20 20),(R Z7566 u88 88),Z455⟩,⟨Z1398,(R (R Z5000 u76 76) u124 124),Z1398,Z1398⟩,⟨(R u49 Z2608 49),(R (R Z5860 u107 107) u124 124),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z6708 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z705 94),Z4524,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5168 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2865,Z6088,Z2865,Z2865⟩,⟨Z3651,(R Z6957 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R (R (R Z7205 u82 82) u88 88) u98 98),(R u65 Z117 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4778 u20 20) u107 107),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2108 u42 42),(R Z5441 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),Z6304,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4112 u76 76),Z7432,(R u79 Z334 79)⟩,⟨Z1261,(R Z4903 u124 124),Z1261,Z1261⟩,⟨(R Z2476 u44 44),(R Z5602 u107 107),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3272 63),(R Z6536 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z4362 u124 124),Z7687,Z512⟩,⟨Z1464,(R Z5048 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2706 49),Z5956,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3534,(R (R Z6757 u82 82) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z738 15),(R Z4636 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1789 u36 36),(R Z5211 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6120,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3704,(R (R Z7039 u82 82) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R Z7083 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4712 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5245 u20 20) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3995 u90 90),(R Z7236 u82 82),(R Z188 u76 76)⟩,⟨(R u22 Z1086 22),(R Z4821 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2300,(R (R Z5497 u107 107) u124 124),Z2300,Z2300⟩,⟨(R Z3203 u30 30),(R (R Z6363 u88 88) u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z374,(R Z4176 u112 112),(R Z7504 u88 88),Z374⟩,⟨(R Z1309 u30 30),(R (R (R Z4935 u20 20) u76 76) u124 124),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u113 Z2532 113),Z5727,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4413 u90 90) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1542 94),Z5089,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2774 u38 38),(R Z6020 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3577,(R Z6901 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7133 u98 98),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R (R Z5290 u20 20) u124 124),Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R Z6212 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u112 112),Z7305,(R u65 Z233 65)⟩,⟨Z1154,Z4844,Z1154,Z1154⟩,⟨Z2351,(R Z5520 u90 90),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6394 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4222 u20 20),(R Z7537 u88 88),(R u1 Z423 1)⟩,⟨Z1376,(R (R Z4971 u76 76) u90 90),Z1376,Z1376⟩,⟨(R u49 Z2549 49),Z5829,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,(R Z6652 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z676,Z4470,Z676,Z676⟩,⟨Z1606,Z5124,Z1606,Z1606⟩,⟨(R u127 Z2837 127),Z6052,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R Z6939 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7188 u82 82) u88 88),Z88⟩,⟨Z952,Z4760,Z952,Z952⟩,⟨Z2050,(R Z5419 u90 90),Z2050,Z2050⟩,⟨Z3082,Z6260,Z3082,Z3082⟩⟩,⟨⟨(R u102 Z288 102),(R Z4072 u76 76),(R (R Z7404 u88 88) u104 104),(R u102 Z288 102)⟩,⟨Z1192,(R (R Z4890 u107 107) u112 112),Z1192,Z1192⟩,⟨(R u106 Z2393 106),(R Z5578 u90 90),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3260 127),Z6446,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z465,Z4320,Z7604,Z465⟩,⟨Z1406,(R Z5009 u76 76),Z1406,Z1406⟩,⟨(R u113 Z2633 113),(R Z5866 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z6717 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z713 94),Z4536,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5180 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2872,Z6096,Z2872,Z2872⟩,⟨Z3680,Z6973,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3907 u20 20),(R (R Z7209 u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R u22 Z1026 22),(R (R Z4782 u20 20) u124 124),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2135 u107 107),(R Z5450 u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3153 127),Z6314,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4120 u76 76),Z7459,(R u79 Z343 79)⟩,⟨Z1280,(R Z4908 u76 76),Z1280,Z1280⟩,⟨(R u49 Z2509 49),(R Z5606 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4370 u90 90),(R (R Z7766 u98 98) u116 116),(R u15 Z531 15)⟩,⟨(R Z1468 u30 30),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2719 49),Z5970,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z6777,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5218 u20 20) u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2912,Z6136,Z2912,Z2912⟩,⟨Z3722,(R Z7044 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R Z7088 u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4720 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1970 102),(R Z5255 u20 20),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2969,(R Z6188 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R (R Z7256 u82 82) u98 98),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),(R Z4825 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2312,Z5502,Z2312,Z2312⟩,⟨(R u94 Z3213 94),(R Z6371 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z390,Z4185,(R (R Z7509 u88 88) u116 116),Z390⟩,⟨Z1341,(R Z4954 u76 76),Z1341,Z1341⟩,⟨(R u113 Z2536 113),(R (R Z5739 u107 107) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,(R Z6592 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z643,(R Z4418 u90 90),Z643,Z643⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5096 u107 107),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2790,Z6028,Z2790,Z2790⟩,⟨Z3591,(R Z6905 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R (R Z7155 u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),(R (R Z4745 u76 76) u107 107),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z2002,(R (R (R Z5301 u20 20) u107 107) u124 124),Z2002,Z2002⟩,⟨(R u63 Z3023 63),(R (R Z6224 u82 82) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z244,(R Z4042 u124 124),(R Z7311 u88 88),Z244⟩,⟨Z1171,Z4848,Z1171,Z1171⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5538 u90 90) u112 112),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R Z6400 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4236 u20 20),(R (R Z7548 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1388,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1388,Z1388⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z5834 u112 112),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3452,Z6667,Z3452,Z3452⟩⟩,⟨⟨Z686,Z4494,Z686,Z686⟩,⟨(R Z1630 u30 30),(R Z5136 u124 124),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u127 Z2847 127),(R Z6063 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R Z6946 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R (R Z7195 u82 82) u104 104),(R u1 Z92 1)⟩,⟨Z965,(R Z4766 u124 124),Z965,Z965⟩,⟨(R Z2055 u36 36),(R (R Z5427 u90 90) u112 112),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3094 u44 44),Z6280,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4090 u76 76),Z7415,(R u15 Z302 15)⟩,⟨Z1202,Z4895,Z1202,Z1202⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z6464,Z3264,Z3264⟩⟩,⟨⟨Z476,Z4338,(R Z7631 u116 116),Z476⟩,⟨Z1425,(R Z5031 u76 76),Z1425,Z1425⟩,⟨(R Z2645 u116 116),(R Z5870 u112 112),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,(R Z6738 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z719,Z4544,Z719,Z719⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5187 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2880,(R Z6104 u82 82),Z2880,Z2880⟩,⟨Z3688,Z6981,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,(R Z3974 u76 76),(R (R Z7214 u82 82) u88 88),Z146⟩,⟨Z1063,Z4801,Z1063,Z1063⟩,⟨(R u106 Z2168 106),(R Z5458 u107 107),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3164 127),Z6336,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4132,Z7485,Z353⟩,⟨(R Z1286 u90 90),(R (R Z4917 u76 76) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2516 49),(R Z5647 u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,(R Z6555 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z567,(R Z4378 u90 90),Z567,Z567⟩,⟨(R u94 Z1478 94),(R (R Z5056 u76 76) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2733 113),Z5980,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3550,(R Z6794 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z747 79),(R Z4684 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1891,(R (R Z5222 u20 20) u90 90),Z1891,Z1891⟩,⟨(R u49 Z2926 49),(R Z6159 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3739,(R Z7051 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,Z7095,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4724 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5263 u20 20),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2980,(R Z6198 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z211 1),Z4007,(R (R Z7276 u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4832 u107 107),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2319,(R Z5506 u124 124),Z2319,Z2319⟩,⟨(R u94 Z3219 94),(R Z6377 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4196 u20 20),(R (R Z7523 u88 88) u98 98),(R (R Z403 u88 88) u104 104)⟩,⟨Z1362,(R Z4961 u76 76),Z1362,Z1362⟩,⟨Z2541,(R Z5745 u124 124),Z2541,Z2541⟩,⟨Z3399,Z6607,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5100 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2801 u86 86),(R Z6035 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3596,(R (R Z6914 u82 82) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7171 u116 116),(R u1 Z42 1)⟩,⟨Z937,(R (R Z4749 u76 76) u124 124),Z937,Z937⟩,⟨(R Z2024 u104 104),(R Z5306 u20 20),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6231 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4052 u76 76),(R Z7319 u88 88),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),(R Z4855 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z5562 u90 90) u112 112),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3251 127),Z6416,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4244 u20 20),(R Z7562 u88 88),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z4987 u76 76) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R Z5854 u107 107),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z6700,Z3458,Z3458⟩⟩,⟨⟨(R Z695 u30 30),(R Z4508 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),Z5145,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2855,Z6072,Z2855,Z2855⟩,⟨Z3644,(R Z6951 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R Z7200 u82 82),(R u1 Z103 1)⟩,⟨Z1004,(R Z4771 u20 20),Z1004,Z1004⟩,⟨Z2096,Z5435,Z2096,Z2096⟩,⟨Z3124,(R Z6294 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),(R Z4104 u76 76),Z7421,(R u15 Z318 15)⟩,⟨Z1239,(R (R Z4899 u112 112) u124 124),Z1239,Z1239⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5586 u90 90) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6488,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4354 u112 112),(R Z7671 u104 104),(R Z485 u42 42)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5043 u76 76) u107 107) u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5886 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3527,(R (R Z6750 u82 82) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z730 15),Z4552,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,Z5191,Z1783,Z1783⟩,⟨Z2884,(R Z6113 u88 88),Z2884,Z2884⟩,⟨Z3692,(R Z7034 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z3981 u20 20),(R Z7223 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R Z4809 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5462 u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3185,Z6346,Z3185,Z3185⟩⟩,⟨⟨Z359,Z4142,(R (R Z7491 u88 88) u98 98),Z359⟩,⟨Z1292,(R (R Z4922 u20 20) u76 76),Z1292,Z1292⟩,⟨(R u49 Z2524 49),(R Z5661 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z6560 u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z587 u44 44),(R Z4402 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1482 94),(R Z5065 u20 20),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2744 113),(R Z5992 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R (R Z6803 u88 88) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R Z4701 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5229 u20 20) u90 90) u107 107),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6166,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,Z7066,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35657 ok35657)
